"""Classify the complete 454-crossing boundary and replay its two endpoint tests."""
import argparse
from collections import Counter
from pathlib import Path
import subprocess

from atlas import edge_permutations
from boundary_orbits import unordered
from progress import chart_counts, orbit_count
from seven import elementary_path
from upper_bounds import census, chart_word, crossing_key


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seam",type=Path,help="rerun the full 454 row with seam_sieve")
    parser.add_argument("--checker",type=Path,help="compiled discovery.cpp for the endpoint tests")
    parser.add_argument("--atlas",type=Path,help="text atlas produced by atlas.py")
    args = parser.parse_args()
    if bool(args.checker)!=bool(args.atlas):
        parser.error("give both --checker and --atlas for the six-edge tests")
    lines = Path(__file__).with_name("seven-boundary.txt").read_text(encoding="ascii").splitlines()
    if args.seam:
        actual = subprocess.check_output([str(args.seam.resolve()),"454","454"],text=True).splitlines()
        assert actual==lines
    chart = census.triangulations()
    mate = chart[1][0]
    group = edge_permutations(mate,[d for d,e in enumerate(mate) if d<e])
    fields = lines[-1].split()
    assert fields[:2]==["ROW","454"]
    row = dict(zip(fields[2::2],map(int,fields[3::2])))
    counts = chart_counts(454,132)
    assert row["widths"]==sum(counts.values())
    assert row["representatives"]==orbit_count(454,132,counts,group)
    assert sum(row[k] for k in ("one","rays","disconnected","paths","survivors"))==454*row["representatives"]
    assert row["survivors"]==len(lines)-1==4
    words = []
    for line in lines[:-1]:
        fields = line.split()
        assert fields[:5]==["SURVIVOR","454","chart","2","widths"] and fields[11]=="shift"
        words.append(chart_word(*chart[2],tuple(map(int,fields[5:11])),int(fields[12])))
    classes = {}
    for word in words:
        classes.setdefault(unordered(word),word)
    assert len(Counter(map(crossing_key,words)))==4 and len(classes)==2
    examples = {abs(sum(1 if v>0 else -1 for v in word)):word for word in classes.values()}
    assert set(examples)=={0,226}
    for algebraic,word in sorted(examples.items()):
        path = elementary_path(word,7)
        assert path is not None and len(path[0])==5 and path[1]==(1,1)
        print(f"Absolute algebraic intersection {algebraic}, positive path {path}",flush=True)
        if args.checker:
            result = subprocess.check_output([str(args.checker.resolve()),str(args.atlas.resolve()),"audit","6"],
                                             input=" ".join(map(str,word)),text=True)
            assert "within 6 0" in result.splitlines()
            print(result,end="",flush=True)
    print("Four ordered and two unordered homeomorphism classes at 454 crossings.")


if __name__ == "__main__":
    main()
