"""Compare the frozen full F I target to the combined export under native Lean 4.35.0."""
import argparse
import ctypes
import datetime
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import signal
import subprocess
import tempfile
import time


TARGET="F4Sp3Sp1InstantonComplex.main_theorem"
COMMIT="eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
PINS={
    "lean":"d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf",
    "helper":"856d07dab9f704f36a7366e5d82620702912d16f5e752873d9a3e0e2892c63bd",
    "challenge_archive":"310812248907eec56ee8570be933585e6a4cfbad74a8ee6a5baa0e207fcc8cdc",
    "solution_archive":"e24aa0489eaafae846bcf95a36cfea67c6b0a2b892abc80e83d49d470c3ede59",
    "original.ndjson":"cb924bb6b5ac40e0d3ff9ebd11dab9d2ad4f0edc86964e198fbe19b7d8921367",
    "candidate.ndjson":"4c8445c46d5fe08c7befd540ab5f8df3b2abdacac17e87f747660d9f6d41a4cd",
}
LIMIT=3*1024**3
MEMBERS=("user_time","system_time","pkg_idle_wkups","interrupt_wkups","pageins",
         "wired_size","resident_size","phys_footprint","proc_start","proc_exit")
class Usage(ctypes.Structure):
    _fields_=[("uuid",ctypes.c_uint8*16)]+[(x,ctypes.c_uint64) for x in MEMBERS]


def digest(path):
    with path.open("rb") as f:
        h=hashlib.sha256()
        while chunk:=f.read(1<<20):
            h.update(chunk)
    return h.hexdigest()


def verified(label,path):
    if digest(path)!=PINS[label]:
        raise ValueError(f"input digest mismatch: {label}")
    return {"bytes":path.stat().st_size,"sha256":PINS[label]}


def run(original_archive,solution_archive,helper,lean,output):
    output.mkdir(exist_ok=True,parents=True)
    pins={k:verified(k,p) for k,p in [("lean",lean),("helper",helper),
        ("challenge_archive",original_archive),("solution_archive",solution_archive)]}
    version=subprocess.check_output([lean,"--version"],text=True).strip()
    if COMMIT not in version or platform.system()!="Darwin" or platform.machine()!="arm64":
        raise ValueError("expected the pinned macOS arm64 Lean release")
    monitor=ctypes.CDLL("/usr/lib/libproc.dylib").proc_pid_rusage
    monitor.argtypes=[ctypes.c_int,ctypes.c_int,ctypes.POINTER(Usage)]
    monitor.restype=ctypes.c_int
    info=Usage()
    if monitor(os.getpid(),0,ctypes.byref(info))!=0 or not info.phys_footprint:
        raise RuntimeError("macOS physical footprint monitoring unavailable")
    member="original-main/challenge.ndjson"
    with tempfile.TemporaryDirectory(dir=output,prefix=".inputs-") as tmp:
        work=Path(tmp)
        shutil.copyfile(helper,work/"CompareFocused.lean")
        for label,cmd in [
            ("original.ndjson",["gtar","--zstd","-xOf",original_archive,member]),
            ("candidate.ndjson",["zstd","-qdc","--",solution_archive]),
        ]:
            with (work/label).open("wb") as f: subprocess.run(cmd,stdout=f,check=True)
            pins[label]=verified(label,work/label)
        args=["-j1","--run","CompareFocused.lean","original.ndjson","candidate.ndjson",TARGET]
        out,err=output/"compare.stdout",output/"compare.stderr"
        started=datetime.datetime.now(datetime.timezone.utc).isoformat()
        start=time.monotonic()
        kill_reason=None
        highrss=highfoot=samples=0
        with out.open("wb") as f, err.open("wb") as g:
            process=subprocess.Popen([lean,*args],cwd=work,stdout=f,stderr=g,start_new_session=True,
                env={**os.environ,"PATH":str(lean.parent)+os.pathsep+os.environ["PATH"],
                     "LEAN_NUM_THREADS":"1","LEAN_ABORT_ON_PANIC":"1"})
            while True:
                pid,status,ru=os.wait4(process.pid,os.WNOHANG)
                if pid:
                    process.returncode=os.waitstatus_to_exitcode(status)
                    break
                if monitor(process.pid,0,ctypes.byref(info))==0:
                    samples+=1
                    highrss=max(highrss,info.resident_size)
                    highfoot=max(highfoot,info.phys_footprint)
                    if max(highrss,highfoot)>LIMIT and kill_reason is None:
                        kill_reason="3 GiB sampled process-memory guard"
                        os.killpg(process.pid,signal.SIGKILL)
                time.sleep(.05)
        result={"target":TARGET,"permitted_axioms":["Classical.choice","Quot.sound","propext"],
            "frozen_source_commit":"0cd09ee741e400dbb8fa2f08b53485259d3eca32","toolchain":version,
            "native_platform":"macOS "+platform.mac_ver()[0]+" "+platform.machine(),
            "pins":pins,"challenge_archive_member":member,"command":["lean",*args],
            "start_utc":started,"elapsed_seconds":round(time.monotonic()-start,3),"exit_code":process.returncode,
            "guard_bytes":LIMIT,"guard_stop":kill_reason,"memory_poll_seconds":.05,"successful_samples":samples,
            "peak_process_rss_bytes":ru.ru_maxrss,"peak_sampled_rss_bytes":highrss,
            "peak_sampled_footprint_bytes":highfoot,"user_cpu_seconds":ru.ru_utime,"system_cpu_seconds":ru.ru_stime,
            "stdout_sha256":digest(out),"stderr_sha256":digest(err),"runner_sha256":digest(Path(__file__))}
    result["private_extracted_inputs_retired"]=not work.exists()
    (output/"result.json").write_text(json.dumps(result,indent=2)+"\n")
    expected=f"Matched the original type of {TARGET} and verified the candidate's permitted axioms.\n".encode()
    if process.returncode!=0 or out.read_bytes()!=expected or err.read_bytes() or work.exists():
        raise RuntimeError("comparison or retirement did not complete as expected")
    print(out.read_text(),end="")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for k in ["original_archive","solution_archive","helper","lean","output"]:
        parser.add_argument(k,type=Path)
    a=parser.parse_args()
    run(*(getattr(a,k).resolve() for k in ["original_archive","solution_archive","helper","lean","output"]))
