"""Construct genus-two examples at exact displacement n under one fixed unit twist.

The signed seed lists intersections with the fixed axis. Relabeling its points
in a new word only changes coordinates. Each extension is taken in the actual
cut surface of the current moving curve, with the same embedded axis.
"""
import argparse
from collections import Counter
from itertools import count

from verify_witnesses import curves


def nonseparating_first(word):
    """For a filling pair the cut surface is connected iff an arc joins its two sides."""
    return any((v > 0) == (word[j-1] > 0) for j,v in enumerate(word))


def extend(seed, displacement):
    mate, strips = curves.triangulate(curves.cut_faces(seed))
    for bound in count(1):
        for route in curves.normal_curves(mate, bound):
            # The two ranks on either side of any hit sum to the edge weight minus one.
            if max(rank+reverse+1 for _,rank,reverse in route) != bound:
                continue
            child = curves.neighbour_pair(route, strips)
            if not child or not nonseparating_first(child) or curves.reachable(child, 2):
                continue
            folded = curves.twist_diagram(child, 1)
            if not curves.reachable(folded, displacement+1):
                edges = Counter(min(side,mate[side]) for side,_,_ in route)
                coordinates = [edges[d] for d,e in enumerate(mate) if d<e]
                return child, coordinates


def witness(distance, use_catalog=True):
    if distance < 4:
        raise ValueError("the generator takes a target at least four")
    if use_catalog:
        if distance >= 8 and distance%2 == 0:
            from verify_witnesses import census, chart_word
            seed = chart_word(*census.triangulations()[2], (5,10,9,9,5,10), 27)
            start = 8
        elif distance >= 7 and distance%2:
            import json
            from pathlib import Path
            samples = json.loads(Path(__file__).with_name("witnesses.json").read_text(encoding="utf-8"))
            seed = tuple(next(s["word"] for s in samples if s["distance"] == 5))
            start = 7
        elif distance >= 6 and distance%2 == 0:
            seed, start = curves.FOURTEEN_CROSSINGS, 6
        else:
            seed, start = ((1,2,4,3),4) if distance%2 == 0 else (curves.FIGURE_18,5)
    else:
        seed, start = ((1,2,4,3),4) if distance%2 == 0 else (curves.FIGURE_18,5)
    assert nonseparating_first(seed)
    print(f"Starting displacement {start}, axis intersections {len(seed)}", flush=True)
    while start < distance:
        seed, coordinates = extend(seed, start)
        start += 2
        print(f"Displacement {start}, neighbor coordinates {coordinates}, "
              f"axis intersections {len(seed)}", flush=True)
    return seed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("distance",type=int)
    parser.add_argument("--from-base",action="store_true",
                        help="start at four or five even when a certified larger seed is available")
    parser.add_argument("--endpoint-word",action="store_true",help="print the entire squared-size endpoint word")
    args = parser.parse_args()
    if args.distance < 4:
        parser.error("choose a distance at least four (zero and two occur, one and three do not)")
    seed = witness(args.distance, not args.from_base)
    print("Signed seed word:", *seed)
    print("Endpoint intersections:", len(seed)**2)
    if args.endpoint_word:
        print("Signed endpoint word:", *curves.twist_diagram(seed,1))


if __name__ == "__main__":
    main()
