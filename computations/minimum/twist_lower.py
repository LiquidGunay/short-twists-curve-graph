"""Reproduce the exclusion of low-cost single twists at distance eight."""
import argparse
from collections import Counter
import csv
from pathlib import Path
import subprocess

from upper_bounds import crossing_key
from seven import elementary_path
from verify_witnesses import census, chart_word, curves


def enumerate_row(n, direct, seam):
    output = subprocess.check_output([str(direct),"5",str(n),str(n),"all"],text=True)
    lines = output.splitlines()
    fields = lines[-1].split()
    assert fields[:3]==["ROW","5",str(n)]
    totals = dict(zip(fields[3::2],map(int,fields[4::2])))
    assert totals["complete"]==1 and totals["survivors"]==len(lines)-1
    assert totals["connected"]==totals["rejected"]+totals["survivors"]
    representatives = {}
    for line in lines[:-1]:
        assert line.startswith(f"SURVIVOR 5 {n} ")
        word = tuple(map(int,line.split(" word ")[1].split()))
        assert sorted(map(abs,word))==list(range(1,n+1))
        representatives.setdefault(crossing_key(word),word)
    # Stream a single word at a time. A positive answer constructs a path
    # of length at most seven in one of the two endpoint orders.
    counts = Counter()
    with subprocess.Popen([str(seam),"short-seven"],stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE,text=True) as check:
        for seed in representatives.values():
            twisted = curves.twist_diagram(seed,1)
            check.stdin.write(" ".join(map(str,twisted))+"\n")
            check.stdin.flush()
            answer = check.stdout.readline().strip()
            if answer not in ("0","1"):
                raise RuntimeError("missing a positive-path test result")
            counts[answer] += 1
        check.stdin.close()
        if check.wait():
            raise RuntimeError("positive-path checker failed")
    return dict(seed_crossings=n,connected=totals["connected"],retained=totals["survivors"],
                ordered_classes=len(representatives),short_paths=counts["1"],unresolved=counts["0"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--direct",type=Path,help="compiled certify_lower.cpp")
    parser.add_argument("--seam",type=Path,help="compiled seam_sieve.cpp")
    parser.add_argument("--inspect-48",action="store_true",help="check the distance-five axis of the 2304-crossing candidate")
    args = parser.parse_args()
    if args.inspect_48:
        widths,shift = (5,10,9,9,5,10),27
        seed = chart_word(*census.triangulations()[2],widths,shift)
        assert elementary_path(seed,5) is not None and not curves.reachable(seed,4,audit=True)
        print("Chart 2, widths",widths,"shift",shift,"axis distance 5")
        print("After one twist:",len(curves.twist_diagram(seed,1)),"crossings, distance at most 8")
        return
    if bool(args.direct)!=bool(args.seam):
        parser.error("give both C++ executables to rerun the census")
    with Path(__file__).with_name("twist-eight-seeds.csv").open(encoding="ascii") as stream:
        rows = [{k:int(v) for k,v in row.items()} for row in csv.DictReader(stream)]
    assert rows
    for n,row in enumerate(rows,40):
        assert row["seed_crossings"]==n and row["unresolved"]==0
        assert row["ordered_classes"]==row["short_paths"]<=row["retained"]<=row["connected"]
        if args.direct:
            assert row == enumerate_row(n,args.direct.resolve(),args.seam.resolve()), n
        print(n,row["connected"],row["retained"],row["ordered_classes"],row["short_paths"],flush=True)
    next_width = rows[-1]["seed_crossings"]+1
    print("Distance-eight minimum among twist powers is at least",min(next_width**2,2*40**2))


if __name__ == "__main__":
    main()
