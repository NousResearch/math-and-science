"""Run one exact macOS release checker while guarding its RSS and physical footprint."""
import ctypes
import datetime
import hashlib
import json
import os
from pathlib import Path
import platform
import resource
import signal
import subprocess
import sys
import time

PINS = {
    "nanoda_bin": "b5a75a50d07b06a25b3ddb9519144ebdeed8e0f3489222c88ba4049dfe8ce627",
    "leanchecker": "d70e645ea2b0e597d0ff4cf67aa0c268483fac0b5b2b991ca2d4cd7fb78ab73c",
    "leanchecker-paranoid": "85be1ed043c3eb92e5260126eeb6c1b7129757dde1280a390e2c39a538cc85b5",
}
TARGET = "7331cff1cbc04eeb7f1c70fd9deace33058bd860a6c4b2e41cfad9028573ab42"
LIMIT = 5 * 1024**3
BIN = Path.home()/".elan/toolchains/leanprover--lean4---v4.35.0/bin"
MEMBERS = ("user_time","system_time","pkg_idle_wkups","interrupt_wkups","pageins",
           "wired_size","resident_size","phys_footprint","proc_start","proc_exit")


class RusageInfoV0(ctypes.Structure):
    _fields_ = [("uuid",ctypes.c_uint8*16)] + [(name,ctypes.c_uint64) for name in MEMBERS]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main(tool):
    if tool not in PINS:
        raise ValueError("unexpected kernel")
    binary = BIN/tool
    file = Path("candidate.ndjson")
    if digest(binary) != PINS[tool] or digest(file) != TARGET:
        raise ValueError("binary or candidate hash mismatch")
    if not (platform.system()=="Darwin" and platform.machine()=="arm64"):
        raise ValueError("expected macOS arm64")
    toolchain = subprocess.check_output([BIN/"lean","--version"],text=True).strip()
    if "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" not in toolchain:
        raise ValueError("toolchain commit differs")
    libproc = ctypes.CDLL("/usr/lib/libproc.dylib",use_errno=True)
    usage = libproc.proc_pid_rusage
    usage.argtypes=[ctypes.c_int,ctypes.c_int,ctypes.POINTER(RusageInfoV0)]
    usage.restype=ctypes.c_int
    # Confirm this monitor works on the host before launching the checker.
    info = RusageInfoV0()
    if usage(os.getpid(),0,ctypes.byref(info)) or not info.phys_footprint:
        raise RuntimeError("physical footprint query unavailable")
    config = None
    if tool == "nanoda_bin":
        config = {"use_stdin":False,"export_file_path":file.name,
                  "permitted_axioms":["Classical.choice","Quot.sound","propext"],
                  "unpermitted_axiom_hard_error":False,"num_threads":1,
                  "nat_extension":True,"string_extension":True}
        config_file=Path("nanoda-config.json")
        config_file.write_text(json.dumps(config,indent=2)+"\n")
        args=[str(binary),str(config_file)]
    else:
        args=[str(binary),"--silent","--from-export",str(file)]
    out,err = Path(tool+".stdout"),Path(tool+".stderr")
    start=time.monotonic()
    started=datetime.datetime.now(datetime.timezone.utc).isoformat()
    kill_reason=None
    high_rss=high_foot=0
    checked=0
    with out.open("wb") as f, err.open("wb") as g:
        process=subprocess.Popen(args,stdout=f,stderr=g,start_new_session=True,
            env={**os.environ, "PATH":str(BIN)+os.pathsep+os.environ["PATH"],
                 "LEAN_ABORT_ON_PANIC":"1","LEAN_NUM_THREADS":"1"})
        while True:
            pid,status,ru=os.wait4(process.pid,os.WNOHANG)
            if pid:
                process.returncode=os.waitstatus_to_exitcode(status)
                break
            if usage(process.pid,0,ctypes.byref(info))==0:
                checked+=1
                high_rss=max(high_rss,info.resident_size)
                high_foot=max(high_foot,info.phys_footprint)
                if max(info.resident_size,info.phys_footprint)>LIMIT and kill_reason is None:
                    kill_reason="5 GiB sampled process-memory guard"
                    os.killpg(process.pid,signal.SIGKILL)
            if time.monotonic()-start>360 and kill_reason is None:
                kill_reason="6 minute time guard"
                os.killpg(process.pid,signal.SIGKILL)
            time.sleep(.05)
    result=dict(checker=tool,arguments=args[1:],input_image=file.name,
        nanoda_config=config,environment={"LEAN_ABORT_ON_PANIC":"1","LEAN_NUM_THREADS":"1"},
        process_stack_limit_bytes=resource.getrlimit(resource.RLIMIT_STACK),input_bytes=file.stat().st_size,
        input_sha256=TARGET,binary_sha256=PINS[tool],toolchain=toolchain,
        export_archive_sha256="33e1bc1dff8e797a86c9a76b8f948a10b2564006770349467d6894f4ec5946f9",
        theorem="F4Sp3Sp1InstantonComplex.FourSyz.part1",
        frozen_source_commit="0cd09ee741e400dbb8fa2f08b53485259d3eca32",
        compiled_module_sha256="ec1c78b12396a33eb172af33b25a211bb587fa3694e70c68adfb52824fbc9542",
        runner_sha256=digest(Path(__file__)),
        platform=platform.mac_ver()[0]+" macOS arm64",start_utc=started,
        end_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),elapsed_seconds=round(time.monotonic()-start,3),
        exit_code=process.returncode,killed_by_guard=kill_reason,guard_bytes=LIMIT,time_limit_seconds=360,
        memory_poll_seconds=.05,successful_samples=checked,
        peak_sampled_rss_bytes=high_rss,peak_sampled_footprint_bytes=high_foot,
        process_max_rss_bytes=ru.ru_maxrss,user_cpu_seconds=ru.ru_utime,system_cpu_seconds=ru.ru_stime,
        stdout_sha256=digest(out),stderr_sha256=digest(err),stdout=out.read_text(),
        last_stderr_line=(err.read_text().splitlines() or [""])[-1])
    Path(tool+".json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))
    return process.returncode


if __name__=="__main__":
    sys.exit(main(sys.argv[1]))
