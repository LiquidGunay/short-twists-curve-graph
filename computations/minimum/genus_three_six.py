"""Rebuild the sharp 400-crossing genus-three twist and its first-move ledger."""
import argparse
from collections import Counter
import csv
import hashlib
from pathlib import Path
import subprocess

from genus_three_witness import curves, elementary

SEED = (1,14,9,-18,-11,-16,5,20,-7,-2,-17,4,19,-8,-13,-6,15,10,3,-12)
LEDGER = Path(__file__).with_name("genus-three-six-branches.csv")


def signed_line(word):
    return " ".join(map(str,word))+"\n"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check",type=Path,help="run compiled surface_distance on the entire twisted diagram")
    p.add_argument("--replay",type=Path,help="recompute each ledger row using compiled surface_distance")
    args = p.parse_args()
    assert Counter(curves.ribbon_face_lengths(SEED))=={4:8,6:8}
    visits = Counter()
    assert not curves.reachable(SEED,3,genus=3,stats=visits,audit=True)
    assert visits=={3:1,2:29} and elementary(SEED,4)==[6,1]
    twisted = curves.twist_diagram(SEED,1)
    assert len(twisted)==400 and Counter(curves.ribbon_face_lengths(twisted))=={4:388,6:8}
    print("Seed distance four: 29 exclusions, with a path leaving 6 and 1 crossings.",flush=True)
    mate,strips = curves.triangulate(curves.cut_faces(twisted))
    assert all(strips)
    roots = curves.normal_curves(mate,3)
    with LEDGER.open(encoding="ascii",newline="") as f:
        rows = list(csv.DictReader(f))
    assert len(rows)==len(roots)==6338
    lines = []
    for i,(route,row) in enumerate(zip(roots,rows)):
        child = curves.neighbour_pair(route,strips)
        line = signed_line(child)
        assert int(row["index"])==i and int(row["crossings"])==len(child)
        assert row["sha256"]==hashlib.sha256(line.encode("ascii")).hexdigest()
        assert int(row["within_four"])==0 and int(row["budget4_calls"])==1
        if args.replay:
            lines.append(line)
    totals = [sum(int(row[f"budget{b}_calls"]) for row in rows) for b in (4,3,2)]
    assert totals==[6338,2783106,58357014]
    print("All 6,338 signed first moves match the ledger. Per-budget totals:",*totals,flush=True)
    if args.replay:
        answers = subprocess.check_output([str(args.replay.resolve()),"3","4","bands"],
                                           input="".join(lines),text=True).splitlines()
        assert len(answers)==len(rows)
        for raw,row in zip(answers,rows):
            assert raw.split()==["crossings",row["crossings"],"within","4","0","calls",
                row["budget4_calls"],row["budget3_calls"],row["budget2_calls"]]
        print("Every four-edge child exclusion reproduced.",flush=True)
    if args.check:
        raw = subprocess.check_output([str(args.check.resolve()),"3","5","bands"],
                                      input=signed_line(twisted),text=True)
        fields = raw.split()
        assert fields==["crossings","400","within","5","0","calls","1","6338","2783106","58357014"]
        print(raw,end="",flush=True)


if __name__=="__main__":
    main()
