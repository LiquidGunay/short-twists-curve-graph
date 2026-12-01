"""Verify the genus-three distance-four minimum and identify its unordered classes."""
import argparse
from collections import Counter
from pathlib import Path
import subprocess

from genus_charts import count_by_vertices
from twist_eight import ordered_key
from upper_bounds import transposed
from verify_witnesses import curves


HERE = Path(__file__).resolve().parent
WITNESS = (1,12,8,15,5,11,7,3,9,16,6,2,13,14,4,10,17)


def read_ledger(text):
    rows, survivors, complete = {}, [], False
    for line in text.splitlines():
        fields = line.split()
        if fields[0] == "SURVIVOR":
            word = tuple(map(int, fields[3:]))
            assert fields[2] == "word" and sorted(map(abs, word)) == list(range(1, int(fields[1])+1))
            survivors.append(word)
        elif fields[0] == "ROW":
            n = int(fields[1])
            assert n not in rows and fields[2::2] == ["widths","shifts","connected","paths","survivors"]
            rows[n] = tuple(map(int, fields[3::2]))
        elif fields[0] == "CHARTS":
            assert not complete
            assert fields[1:3] == ["21819","rooted"] and fields[4:] == ["complete","1"]
            assert int(fields[3]) == sum(count_by_vertices(3).values()) == 384168
            complete = True
        else:
            raise ValueError(line)
    counts = Counter(map(len, survivors))
    assert complete and set(counts) <= set(rows)
    for n, (widths, shifts, connected, paths, kept) in rows.items():
        assert widths*n == shifts and paths+kept == connected <= shifts and counts[n] == kept
    return rows, survivors


def elementary(word, budget):
    profile = curves.ribbon_face_lengths(word) if word else []
    if not word or len(profile) > len(word)-4:
        return []
    if budget == 2:
        return None
    mate, strips = curves.triangulate(curves.cut_faces(word))
    children = [curves.neighbour_pair(route, strips) for route in curves.normal_curves(mate, 1)]
    for child in sorted(children, key=len):
        rest = elementary(child, budget-1)
        if rest is not None:
            return [len(child), *rest]
    return None


def unordered_key(word):
    return min(ordered_key(word), ordered_key(transposed(word)))


def verify_five(path):
    # A loop of weight below 17 finishes a four-edge path on either cut.
    # For the remaining whole signed diagrams, build the actual path with
    # the Python normal-curve constructor and four-valent face permutation.
    data = path.read_bytes()
    encoding = "utf-16" if data[:2] in (b"\xff\xfe", b"\xfe\xff") else "utf-8-sig"
    rows, words = read_ledger(data.decode(encoding))
    original, empty = read_ledger((HERE/"genus-three-five.txt").read_text(encoding="ascii"))
    assert set(rows) == set(original) == set(range(46, 50)) and not empty
    assert all(rows[n][:3] == original[n][:3] for n in rows)
    assert [rows[n][-1] for n in sorted(rows)] == [0,26,148,598]
    classes = {unordered_key(w):w for w in words}
    by_size = Counter()
    for w in classes.values():
        path = elementary(w, 4)
        if path is None:
            path = elementary(transposed(w), 4)
        assert path is not None, w
        by_size[len(w)] += 1
    print("Explicit four-edge paths for the remaining unordered classes:", dict(sorted(by_size.items())))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--checker", type=Path, help="rerun genus_three.cpp with both width enumeration methods")
    p.add_argument("--all-classes", action="store_true", help="test every extremal representative")
    p.add_argument("--five-girth", type=Path, help="independently finish the five-girth transcript for 46..49")
    args = p.parse_args()
    text = (HERE/"genus-three-four.txt").read_text(encoding="ascii")
    rows, words = read_ledger(text)
    assert set(rows) == {14,15,16,17}
    assert [rows[n][-1] for n in range(14,18)] == [0,0,0,128]
    classes = {unordered_key(w):w for w in words}
    assert len(classes) == 18 and unordered_key(WITNESS) in classes
    if args.checker:
        for flags in ([], ["four-dual"]):
            raw = subprocess.check_output([str(args.checker.resolve()), "3","14","17",*flags], text=True)
            replay, diagrams = read_ledger(raw)
            assert replay == rows and Counter(diagrams) == Counter(words)
    assert not curves.reachable(WITNESS, 3, genus=3, audit=True)
    # Also use the uniform BMM bound two on every triangulation edge.
    mate, strips = curves.triangulate(curves.cut_faces(WITNESS))
    routes = curves.normal_curves(mate, 2)
    for route in routes:
        child = curves.neighbour_pair(route, strips)
        assert child and len(curves.ribbon_face_lengths(child)) == len(child)-4
    path = elementary(WITNESS, 4)
    assert path is not None
    print(f"17 crossings, {len(routes)} first moves under the uniform bound, positive path {path}.")
    if args.all_classes:
        for w in classes.values():
            assert not curves.reachable(w, 3, genus=3, audit=True)
            assert elementary(w, 4) is not None
        print("All 18 unordered minimizing classes have distance four.")
    if args.five_girth:
        verify_five(args.five_girth)


if __name__ == "__main__":
    main()
