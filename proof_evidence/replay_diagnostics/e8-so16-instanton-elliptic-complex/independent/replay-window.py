"""Summarize elapsed CPU time and process footprint within the measured checker windows."""
import argparse
from datetime import datetime
import json
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("samples", type=Path)
parser.add_argument("--minutes", type=int, nargs="+", default=[5, 10, 20, 30])
args = parser.parse_args()
rows = [json.loads(line) for line in args.samples.read_text().splitlines()]
rows = [row for row in rows if row.get("checker", {}).get("VmRSS", 0)]
stamp = lambda row: datetime.fromisoformat(row["utc"]).timestamp()
end = rows[-1]
for window in args.minutes:
    start = min(rows, key=lambda row: abs(stamp(row) - (stamp(end) - window * 60)))
    elapsed = stamp(end) - stamp(start)
    series = [r for r in rows if stamp(r) >= stamp(start)]
    footprints = [(r["checker"]["VmRSS"] + r["checker"]["VmSwap"]) / 2**20 for r in series]
    usage = {mode: round((int(end["cpu.stat"][mode + "_usec"]) - int(start["cpu.stat"][mode + "_usec"]))/1e6, 3) for mode in ("user", "system")}
    print(json.dumps({"start":start["utc"],"end":end["utc"],"elapsed_s":round(elapsed,3),"cpu_seconds":usage,"one_core_user_percent":round(usage["user"]/elapsed*100,2),"minimum_process_rss_plus_swap_gib":round(min(footprints),3),"maximum_process_rss_plus_swap_gib":round(max(footprints),3),"end_guest_swap_free_kib":end["SwapFree"]}))
