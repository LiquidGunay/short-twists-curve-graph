"""Exact distance and minimum-intersection searches on closed orientable S_g, g >= 2.

For a positive input the user supplies a signed diagram of essential curves
already in minimal position. For zero intersections specify whether the
vertices are equal. The minimum command constructs its own filling diagrams.
The general minimum search is finite at each crossing count but grows quickly.
"""
import argparse
from itertools import count, permutations, product

import census_small_seeds as census
import verify_distance_six as curves


def parse_word(text):
    try:
        word = tuple(int(s) for s in text.replace(",", " ").split())
    except ValueError as exc:
        raise argparse.ArgumentTypeError("expected comma- or space-separated integers") from exc
    if not word or sorted(map(abs, word)) != list(range(1, len(word)+1)):
        raise argparse.ArgumentTypeError("use each absolute label from 1 to N exactly once")
    return word


def distance(word, genus):
    faces = curves.cut_faces(word)
    twice_h = 2+len(word)-len(faces)
    if twice_h > 2*genus:
        raise ValueError("the ribbon neighborhood has higher genus than the supplied surface")
    if twice_h < 2*genus:
        return 2
    if any(len(face) == 1 for face in faces):
        raise ValueError("the filling diagram contains a disk bigon; first put the curves in minimal position")
    for budget in count(3):
        if curves.reachable(word, budget, genus):
            return budget


def signed_diagrams(n):
    # Put crossing 1 first on the second curve. We may also orient the
    # ambient surface so that its sign is positive.
    for remaining in permutations(range(2, n+1)):
        for signs in product((1, -1), repeat=n-1):
            yield (1,) + tuple(j*s for j, s in zip(remaining, signs))


def minimum(genus, target, through=None):
    if target <= 2:
        value = (0, 0, 1)[target]
        return (value, None) if through is None or value <= through else None
    charts = census.triangulations() if genus == 2 else None
    for n in count(2*genus-1):
        if through is not None and n > through:
            return None
        if charts:
            words = (word for mate, circles in charts for word in census.diagrams(n, mate, circles))
        else:
            words = signed_diagrams(n)
        for word in words:
            faces = curves.cut_faces(word)
            if len(faces) != 2+n-2*genus or any(len(f) < 2 for f in faces):
                continue
            # At the smallest N with d >= target the strict descent lemma
            # guarantees equality. For target=3, filling already suffices.
            if target == 3 or not curves.reachable(word, target-1, genus):
                return n, word


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    d = commands.add_parser("distance", help="distance of a marked minimal pair")
    m = commands.add_parser("minimum", help="least crossings at a given distance")
    for command in (d, m):
        command.add_argument("--genus", type=int, default=2)
    input_group = d.add_mutually_exclusive_group(required=True)
    input_group.add_argument("--word", type=parse_word)
    input_group.add_argument("--zero", choices=("equal", "distinct"),
                             help="two essential curves with zero geometric intersections")
    m.add_argument("n", type=int)
    m.add_argument("--through", type=int, metavar="N", help="stop after excluding N crossings")
    args = parser.parse_args()
    if args.genus < 2:
        parser.error("use a closed orientable surface of genus at least two")
    if args.command == "distance":
        try:
            result = (int(args.zero == "distinct") if args.zero
                      else distance(args.word, args.genus))
        except ValueError as exc:
            parser.error(str(exc))
        print(f"Distance = {result}")
        return
    if args.n < 0 or (args.through is not None and args.through < 0):
        parser.error("distance and crossing bounds must be nonnegative")
    result = minimum(args.genus, args.n, args.through)
    if result is None:
        print(f"m_{args.n}(S_{args.genus}) >= {args.through+1}")
    else:
        size, word = result
        print(f"m_{args.n}(S_{args.genus}) = {size}")
        if word is not None:
            print("Witness signed word:", *word)


if __name__ == "__main__":
    main()
