"""Check single twists of the 40-crossing distance-five minimizer, for either axis."""
import argparse
import json
from pathlib import Path
import subprocess

from seven import elementary_path
from upper_bounds import transposed
from verify_witnesses import curves


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checker", type=Path, help="compiled discovery.cpp")
    parser.add_argument("--atlas", type=Path, help="text atlas produced by atlas.py")
    args = parser.parse_args()
    if bool(args.checker) != bool(args.atlas):
        parser.error("supply both --checker and --atlas for the lower-distance test")
    samples = json.loads(Path(__file__).with_name("witnesses.json").read_text(encoding="utf-8"))
    word = next(s["word"] for s in samples if s["distance"]==5)
    for axis,seed in (("as published",word),("exchanged",transposed(word))):
        twisted = curves.twist_diagram(seed,1)
        assert len(twisted)==1600
        path = elementary_path(twisted,7)
        assert path is not None and len(path[0])==5
        print(f"Axis {axis}, 1600 intersections, positive moves and terminal ribbon: {path}",flush=True)
        if args.checker:
            result = subprocess.check_output(
                [str(args.checker.resolve()),str(args.atlas.resolve()),"audit","6"],
                input=" ".join(map(str,twisted)),text=True)
            assert "within 6 0" in result.splitlines()
            print(result,end="",flush=True)


if __name__ == "__main__":
    main()
