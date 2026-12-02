"""Count near-extremal Möbius-ladder widths by the excesses of twelve cycles."""
from argparse import ArgumentParser
from itertools import permutations
from pathlib import Path

HERE = Path(__file__).resolve().parent
EDGES = [(i,(i+1)%8) for i in range(8)] + [(i,i+4) for i in range(4)]


def balances(source):
    raw = source.read_bytes()
    encoding = "utf-16" if raw[:2] in (b"\xff\xfe",b"\xfe\xff") else "utf-8-sig"
    lines = raw.decode(encoding).splitlines()
    assert lines.pop() == "CHARTS 21819 rooted 384168 complete 1" and len(lines) == 4
    result = []
    for line in lines:
        head, data = line.split(" balance ")
        label, idx, kind, *endpoints = head.split()
        assert label=="SPINE" and kind=="edges"
        ends = list(map(int,endpoints))
        edges = [tuple(sorted(pair)) for pair in zip(ends[::2],ends[1::2])]
        b = list(map(int,data.split()))
        assert len(edges)==len(set(edges))==len(b)==12
        for tail in permutations(range(1,8)):
            order = (0,*tail)
            numbered = [tuple(sorted((order[i],order[j]))) for i,j in EDGES]
            if set(numbered)==set(edges):
                result.append(tuple(b[edges.index(e)] for e in numbered))
                print(f"Chart {idx}, rim order",*order)
                break
        else:
            raise ValueError(f"chart {idx} is not the four-rung Möbius ladder")
    return result


def compositions(total, parts):
    if parts==1:
        yield (total,)
        return
    for first in range(total+1):
        for rest in compositions(total-first,parts-1):
            yield (first,*rest)


def other_cycles():
    adj = [[] for _ in range(8)]
    for i,(a,b) in enumerate(EDGES):
        adj[a].append((b,i))
        adj[b].append((a,i))
    cycles = set()
    def visit(start, vertex, seen, path):
        for nxt,edge in adj[vertex]:
            if nxt==start and len(path)>=2:
                cycles.add(tuple(sorted((*path,edge))))
            elif nxt>start and nxt not in seen:
                visit(start,nxt,seen|{nxt},(*path,edge))
    for v in range(8):
        visit(v,v,{v},())
    specified = {tuple(sorted((i,i+4,8+i,8+(i+1)%4))) for i in range(4)}
    specified.update(tuple(sorted((8+i%4,*[(i+j)%8 for j in range(4)]))) for i in range(8))
    assert len(cycles)==29 and len(specified)==12 and specified<=cycles
    return sorted(cycles-specified,key=len)


def count_widths(n, minimum, charts, remaining):
    excess = 6*n-16*minimum
    counts = [0]*len(charts)
    # u and v are the excesses over minimum of the square and pentagon
    # lengths. The twelve lengths recover every individual edge weight.
    for square_sum in range(excess//2+1):
        pentagon_sum = excess-2*square_sum
        rim_sum = 4*minimum+pentagon_sum//2-n
        for u in compositions(square_sum,4):
            for first_bit in (0,1):
                parity = [first_bit]
                for i in range(7):
                    parity.append((minimum+u[i%4]+parity[-1])%2)
                free = pentagon_sum-sum(parity)
                if free<0 or free%2: continue
                if any((parity[i]+parity[i+4]-rim_sum)%2 for i in range(4)): continue
                for h in compositions(free//2,8):
                    v = [p+2*x for p,x in zip(parity,h)]
                    rungs = [(2*minimum+v[i]+v[i+4]-rim_sum)//2 for i in range(4)]
                    sides = [(minimum+u[i%4]+v[i]-v[(i+1)%8])//2-rungs[i%4] for i in range(8)]
                    w = sides+rungs
                    if min(w)<1 or any(sum(w[e] for e in c)<minimum for c in remaining):
                        continue
                    for j,b in enumerate(charts):
                        if sum(x*y for x,y in zip(b,w))==0: counts[j]+=1
    return counts


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("spines",type=Path,nargs="?",default=HERE/"genus-three-six-spines.txt")
    parser.add_argument("--ledger",type=Path,default=HERE/"genus-three-six-lower.txt")
    args=parser.parse_args()
    charts=balances(args.spines)
    extra=other_cycles()
    with args.ledger.open(encoding="ascii") as source:
        expected={int(f[1]):int(f[3]) for line in source if (f:=line.split())[0]=="ROW"}
    for n in range(136,141):
        counts=count_widths(n,51,charts,extra)
        assert sum(counts)==expected[n]
        print(n,"widths",sum(counts),"by chart",*counts,flush=True)


if __name__=="__main__":
    main()
