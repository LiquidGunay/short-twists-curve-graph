"""Certify a genus-four distance-five pair used in Mahanta's square bound."""
import argparse
from collections import Counter
from pathlib import Path
import subprocess

from twist_eight import ordered_key
from verify_witnesses import chart_word, curves

WORD = Path(__file__).with_name("genus-four-five.word")
WIDTHS = (17,23,38,14,40,23,23,52,24,21,43,20,41,22,17,45,49,48)
RIMS = ((1,11,-17,-15,-2,3,-6,4,18,-11,12,17,-18,-9,7,14,-10,-3),
        (2,-13,-7,8,-5,6,10,16,-8,9,-4,5,-16,-14,13,15,-12,-1))
STEPS = [
    ((1,1,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0),77),
    ((0,1,1,0,0,0,0,0,0,0,0,0,1,1,1,0,1,0),11),
    ((0,0,0,0,1,1,1,0,1,0,0,0,0,0,0,0,0,0),1),
]


def check_path(word):
    for weights, expected in STEPS:
        mate,strip = curves.triangulate(curves.cut_faces(word))
        edges = [d for d,q in enumerate(mate) if d<q]
        for route in curves.normal_curves(mate,1):
            hits = Counter(min(d,mate[d]) for d,_,_ in route)
            if tuple(hits[d] for d in edges)==weights:
                word = curves.neighbour_pair(route,strip)
                break
        else:
            raise ValueError("invalid positive-path coordinates")
        assert len(word)==expected
    assert len(curves.ribbon_face_lengths(word))>len(word)-6


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--distance-checker",type=Path,help="compiled surface_distance.cpp")
    p.add_argument("--polygon-checker",type=Path,help="compiled polygon_three.cpp")
    args = p.parse_args()
    raw = WORD.read_text(encoding="ascii")
    word = tuple(map(int,raw.split()))
    assert sorted(map(abs,word))==list(range(1,561))
    mate = tuple(d^1 for d in range(36))
    circles = [[2*(abs(v)-1)+int(v<0) for v in rim] for rim in RIMS]
    assert ordered_key(chart_word(mate,circles,WIDTHS,356))==ordered_key(word)
    assert Counter(curves.ribbon_face_lengths(word))=={4:542,6:12}
    check_path(word)
    print("Four handles, 560 crossings. A five-edge path leaves 77, 11 and 1.",flush=True)
    mate,strip = curves.triangulate(curves.cut_faces(word))
    assert len(strip)==36 and all(strip)
    roots = curves.normal_curves(mate,2)
    assert len(roots)==9215
    if args.distance_checker:
        row = subprocess.check_output([str(args.distance_checker.resolve()),"4","4","bands"],input=raw,text=True)
        assert row.strip()=="crossings 560 within 4 0 calls 1 9215 712752"
        print(row,end="",flush=True)
    if args.polygon_checker:
        # The second program receives actual Python-constructed child words.
        # It does not use the first program's triangulated child search.
        with subprocess.Popen([str(args.polygon_checker.resolve()),"4"],stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE,text=True) as process:
            for route in roots:
                child = curves.neighbour_pair(route,strip)
                process.stdin.write(" ".join(map(str,child))+"\n")
            process.stdin.close()
            answer = process.stdout.read().strip()
            if process.wait():
                raise RuntimeError(answer)
        assert answer=="first_moves 9215 filling_terminals 712752",answer
        print("Independent polygon enumeration:",answer,flush=True)


if __name__=="__main__":
    main()
