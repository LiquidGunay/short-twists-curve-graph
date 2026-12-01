"""Rebuild the 48-crossing seed and audit the 402 initial moves of its unit twist."""
import argparse
from collections import Counter
import csv
import hashlib
from pathlib import Path
import re
import struct
import subprocess
from tempfile import TemporaryDirectory

from seven import elementary_path
from verify_witnesses import census, chart_word, curves


def least_rotation(data):
    """Return the least rotation of an integer sequence in linear time."""
    n = len(data)
    doubled = data + data
    i, j, matched = 0, 1, 0
    while i < n and j < n and matched < n:
        a, b = doubled[i+matched], doubled[j+matched]
        if a == b:
            matched += 1
            continue
        if a > b:
            i += matched + 1
            if i == j:
                i += 1
        else:
            j += matched + 1
            if j == i:
                j += 1
        matched = 0
    start = min(i,j)
    return doubled[start:start+n]


def ordered_key(word):
    """Complete based-label-free signed ribbon key, invariant under both reversals."""
    n = len(word)
    if n == 0:
        return b""
    best = None
    for ordering in (word, word[::-1]):
        absolute = [abs(v) for v in ordering]
        steps = [b-a for a,b in zip(absolute, absolute[1:]+absolute[:1])]
        for direction in (1,-1):
            doubled = [2*((direction*d)%n) for d in steps]
            for sign in (1,-1):
                sequence = [d+int(sign*v>0) for d,v in zip(doubled,ordering)]
                least = struct.pack(f">{n}I", *least_rotation(sequence))
                if best is None or least < best:
                    best = least
    return best


def candidate():
    from fixed_twist import nonseparating_first
    from upper_bounds import transposed
    chart = census.triangulations()[2]
    seed = chart_word(*chart, (5,10,9,9,5,10), 27)
    assert nonseparating_first(seed) and nonseparating_first(transposed(seed))
    path = elementary_path(seed,5)
    assert path and [count for _, count in path[0]] == [15,5,1]
    assert not curves.reachable(seed,4,audit=True)
    word = curves.twist_diagram(seed,1)
    raw = (" ".join(map(str,word))+"\n").encode("ascii")
    assert len(word)==2304
    assert hashlib.sha256(raw).hexdigest()=="0252b70accd0760fc992c15070f022a0d83f9920f6ac751f698021f3dcbd77e8"
    direct = chart_word(*chart,(240,480,432,432,240,480),1295)
    assert ordered_key(direct)==ordered_key(word)
    endpoint_path = elementary_path(word,8)
    assert endpoint_path and [n for _,n in endpoint_path[0]] == [720,237,52,17,4,1]
    print("Seed distance five, 48 axis crossings, 2304 endpoint crossings.", flush=True)
    print("An eight-edge path leaves 720, 237, 52, 17, 4 and 1 intersections after six moves.",flush=True)
    return word, raw


def verify_roots(checker, atlas, word_file, children, rows):
    # The Python triangulation uses its own edge labels and order. Compare
    # actual signed child diagrams including multiplicities, up to homeomorphism.
    expected = Counter(ordered_key(w) for w in children)
    keys = []
    with subprocess.Popen([str(checker),str(atlas),str(word_file),"7","words"],
                          stdout=subprocess.PIPE,text=True) as process:
        for j,line in enumerate(process.stdout):
            index, size, *word = map(int,line.split())
            assert index==j and len(word)==size
            if rows:
                assert size == int(rows[j]["intersections"])
            key = ordered_key(word)
            assert expected[key]>0
            expected[key]-=1
            keys.append(key)
        if process.wait():
            raise RuntimeError("C++ root export failed")
    assert not any(expected.values())
    print("Python and C++ produce identical multisets of all 402 signed root diagrams.",flush=True)
    if rows:
        assert all(keys[i]==keys[int(r["representative"])] for i,r in enumerate(rows))
        print("All root equivalences in the branch ledger reconstruct the same signed ribbon.",flush=True)


def verify_ledger(path, sizes):
    with path.open(encoding="ascii") as f:
        rows=list(csv.DictReader(f))
    assert [int(r["branch"]) for r in rows]==list(range(len(sizes)))
    assert sorted(int(r["intersections"]) for r in rows)==sorted(sizes)
    assert all(r["within_six"]=="0" for r in rows)
    for i,row in enumerate(rows):
        representative=int(row["representative"])
        assert 0 <= representative <= i
        assert rows[representative]["intersections"]==row["intersections"]
        assert int(rows[representative]["representative"]) == representative
    print("All 402 initial moves exclude a further six edges.",flush=True)
    return rows


def assemble_ledger(logs, output):
    """Combine completed root answers, tolerating interrupted or overlapping runs."""
    answers = {}
    for path in logs:
        raw = path.read_bytes()
        encoding = "utf-16" if raw[:2] in (b"\xff\xfe",b"\xfe\xff") else "utf-8-sig"
        lines = raw.decode(encoding).splitlines()
        header = re.fullmatch(r"root 7 routes 402 range (\d+) (\d+)", lines[0])
        if not header:
            raise ValueError(f"unexpected root header in {path}")
        left, right = map(int, header.groups())
        if not 0 <= left < right <= 402:
            raise ValueError(f"out-of-range root interval in {path}")
        for line in lines[1:]:
            if not line.startswith("branch "):
                continue
            m = re.fullmatch(r"branch (\d+) child (\d+) within ([01])"
                             r"(?: representative (\d+)| seconds [\d.eE+-]+)?",line)
            if not m:
                raise ValueError(f"unexpected branch line in {path}: {line}")
            index, size, short = map(int,m.groups()[:3])
            rep = index if m[4] is None else int(m[4])
            if short or not left <= rep <= index < right:
                raise ValueError(f"short path or invalid branch in {path}: {line}")
            if index in answers and answers[index][0] != size:
                raise ValueError(f"runs disagree at branch {index}")
            # Prefer an independently searched representative when available.
            if index not in answers or rep == index:
                answers[index] = (size, rep)
    if set(answers) != set(range(402)):
        raise ValueError(f"covered {len(answers)} of 402 initial moves")
    # A chain of equal ribbons may arise when two shards use different cutoffs.
    result = []
    for i in range(402):
        size, rep = answers[i]
        while answers[rep][1] < rep:
            rep = answers[rep][1]
        if answers[rep][0] != size:
            raise ValueError(f"representative has the wrong crossing count for {i}")
        result.append((i,size,0,rep))
    with output.open("w",encoding="ascii",newline="") as stream:
        writer = csv.writer(stream,lineterminator="\n")
        writer.writerow(("branch","intersections","within_six","representative"))
        writer.writerows(result)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--word",type=Path,help="write the signed endpoint word for branch_audit")
    parser.add_argument("--ledger",type=Path,help="check a complete per-branch CSV")
    parser.add_argument("--audit-log",type=Path,nargs="+",metavar="LOG",
                        help="rebuild --ledger from one or more branch_audit transcripts")
    parser.add_argument("--compare-roots",type=Path,metavar="CHECKER",help="compiled branch_audit.cpp")
    parser.add_argument("--atlas",type=Path,help="atlas.txt from atlas.py")
    args=parser.parse_args()
    if bool(args.compare_roots)!=bool(args.atlas):
        parser.error("give both --compare-roots and --atlas")
    if args.audit_log and not args.ledger:
        parser.error("--audit-log needs a destination in --ledger")
    if args.audit_log:
        assemble_ledger(args.audit_log,args.ledger)
    word,raw=candidate()
    if args.word:
        args.word.write_bytes(raw)
    mate,strips=curves.triangulate(curves.cut_faces(word))
    assert all(strips)
    routes=curves.normal_curves(mate,5)
    assert len(routes)==402
    sizes=[sum(len(strips[side]) for side,_,_ in route) for route in routes]
    print(f"Full-support atlas, {len(routes)} initial moves, {min(sizes)} to {max(sizes)} crossings.",flush=True)
    rows = verify_ledger(args.ledger,sizes) if args.ledger else []
    if args.compare_roots:
        children=(curves.neighbour_pair(route,strips) for route in routes)
        with TemporaryDirectory() as directory:
            file=Path(directory)/"twisted.word"
            file.write_bytes(raw)
            verify_roots(args.compare_roots.resolve(),args.atlas.resolve(),file,children,rows)


if __name__=="__main__":
    main()
