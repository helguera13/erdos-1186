"""Referee replay. Portable edition. Input defaults to the archived direct-colour transcript."""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as Q
import json
from math import gcd
from pathlib import Path
import tempfile
import sys

HERE = Path(__file__).resolve().parent
TREE = Path(sys.argv[1]) if len(sys.argv)>1 else HERE / "tree.txt"
scratch = tempfile.TemporaryDirectory()
WORK = Path(scratch.name)

if not __debug__:
    raise RuntimeError("Run without -O")
REV = "596b43997f4ed4999430037315ea92c223c1b34b"
N, D, P = 6000, 10**7, 30030
bonus = {(15, 5): 2, (16, 5): 2, (9, 7): 1, (9, 11): 1}
J = list(range(35, 44)) + list(range(47, 51))
widths = (36, 39, 42, 43, 47, 50)
rho = Q(sum(gcd(i, P) == 1 for i in range(P)), P)
assert rho == Q(5760, 30030)


def original(name):
    return (HERE.parent / name).read_text()


def smooth(i):
    assert i > 0
    while gcd(i, P) > 1:
        i //= gcd(i, P)
    return i == 1


def aps(n):
    return [(i, (j-i)//3) for i in range(n) for j in range(i+3, n, 3)]


def hits(n, x):
    s = format(x, '0%db' % n)[::-1]
    return {e for e in aps(n) if len(set(s[e[0]:e[0]+4*e[1]:e[1]])) == 1}


def words():
    data = Counter()
    levels = {}
    for row in TREE.read_text().splitlines():
        if row.startswith('tree '):
            n, cut, *counts = map(int, row.split()[1:])
            assert n == len(levels)+1 and len(counts) == 13 and min(counts) >= 0
            assert cut >= 0 and sum(counts)+cut == (2*sum(levels[n-1]) if n > 1 else 1)
            if n in J:
                assert not any(counts[:J.index(n)+1])
            levels[n] = counts
        else:
            n, cost, x = map(int, row.split())
            assert 47 <= n <= 50 and 0 <= x < 2**n and x % 2 == 0
            assert len(hits(n, x)) == cost <= 12
            data[n, cost, x] += 1
    assert len(levels) == 50 and set(data.values()) == {1}
    for n in range(47, 51):
        assert levels[n] == [sum(i == n and c == j for i, c, _ in data) for j in range(13)]
    for n in range(1, 17):
        brute = Counter(len(hits(n, x)) for x in range(2**n))
        assert [brute[j] for j in range(13)] == [2*c for c in levels[n]]
    stored = Counter()
    for line in original('results/cells12.txt').splitlines():
        if line.startswith('P '):
            n, c, x = map(int, line.split()[1:])
            stored[n, c, x ^ ((2**n-1) if x & 1 else 0)] += 1
    assert stored == data
    print("live nodes", sum(map(sum, levels.values())), "classes", Counter((n,c) for n,c,x in data))
    prices = {e: 13 for e in aps(47)}
    payouts = Counter()
    controls = {}
    for n, c, x in data:
        if n != 47:
            continue
        h = hits(n, x)
        total = c + sum(bonus.get(e, 0) for e in h)
        assert total >= 13
        payouts[c, total] += 1
        for e in h:
            prices[e] = min(prices[e], c)
            if total == 13 and e in bonus:
                controls[e] = min(x, controls.get(e, x))
    assert set(controls) == set(bonus)
    print("cost, payout", sorted(payouts.items()), "unit reduction witnesses", sorted(controls.items()))
    return prices


def ownership():
    for n in [1, 3, 4, 35, 47, 50, 52, 103, 868, 980]:
        owners = Counter()
        for q in range(1, n//3+1):
            if gcd(q, P) == 1:
                for b in range(q):
                    for y, v in aps(len(range(b, n, q))):
                        if smooth(v):
                            owners[b+q*y, q*v] += 1
        assert owners == Counter(aps(n))
    # A four-point intersection can contain a repeated AP.
    assert set(aps(35)) & {(i+31,r) for i,r in aps(35)} == {(31,1)}
    assert not set(aps(35)) & {(i+32,r) for i,r in aps(35)}


def prefix(n):
    return sum(j <= n for j in J)


def blocks():
    # Unbounded knapsack by type, not recursion by first placement.
    result = {}
    table = [0]*(N+1)
    for k in range(11,17):
        for j in J:
            if (j-1)//3 != k:
                continue
            for m in range(j, N+1):
                table[m] = max(table[m], table[m-(j-3)] + prefix(j))
        result[k] = table.copy()
    assert result[16][83] == 18
    return result


def cap(L,t,r):
    if t < 35 or 3*r >= min(t,L):
        return 0
    extra = {5:4, 7:1, 11:1}.get(r,0) if L == 47 and t >= 47 else 0
    return min(t+L-69,L-3*r) + extra


def geometry():
    scores = {}
    for L in widths:
        values = []
        for t in range(102):
            receipt = Counter()
            value = 0
            for s in range(-L, t+1):
                lo, hi = max(0,s), min(s+L,t)
                j = hi-lo
                if j < 35:
                    continue
                full = L == j == 47
                value += 13 if full else prefix(j)
                for r in range(1, (j-1)//3+1):
                    for y in range(lo, hi-3*r):
                        receipt[y,r] += 1 + (bonus.get((y-s,r),0) if full else 0)
            assert all(v <= cap(L,t,r) for (y,r),v in receipt.items())
            for r in range(1,17):
                assert cap(L,t,r) >= cap(L,t-1,r)
                if t >= 70:
                    assert cap(L,t,r) == cap(L,70,r)
            values.append(value)
        # One more full shift per added point beyond width L.
        slope = 13 if L == 47 else prefix(L)
        values.extend(values[-1]+slope for _ in range(N+2-len(values)))
        for t, val in enumerate(values):
            a,b,c = (max(0,t-h) for h in (34,43,46))
            assert val == ({47:13*a-4*b+4*c,50:16*a-7*b+4*c}.get(L,(L-34)*a))
        scores[L] = values
    return scores


def loads(columns):
    by_product = Counter()
    for u,a,vector in columns:
        assert type(a) is int and a > 0 and smooth(u)
        for r,v in enumerate(vector,1):
            if v:
                assert smooth(r) and v > 0
                by_product[u*r] += a*v
    return by_product


def old(prices):
    A = {int(i):a for i,a in json.loads(original("results/k12.json"))["weights"].items()}
    unit = [sum(Q(1,c) for (i,d),c in prices.items() if d == r) for r in range(1,16)]
    load = loads((u,a,unit) for u,a in A.items())
    print('old support, products, peak/D',len(A),len(load),max(load.values())/D)
    assert max(load.values()) == Q(85799999999,8580) < D
    assert len(A)==759 and len(load)==2616
    return A


def tail():
    # Generate support by closure under prime multiplication.
    us = {1}
    for p in (13,11,7,5,3,2):
        for i in tuple(us):
            while i*p <= 10**6:
                i *= p
                us.add(i)
    vec = [cap(47,100,r) for r in range(1,16)]
    assert vec == [44,41,38,35,36,29,27,23,20,17,15,11,8,5,2]
    A = {}
    for u in sorted(us):
        # Reconstruct prior load from smaller divisors only.
        room = []
        for r,v in enumerate(vec,1):
            seen = sum(vec[j-1]*A.get(u*r//j,0) for j in range(r+1,16) if u*r%j==0)
            room.append((D-seen)//v)
        a = min(room)
        assert a >= 0
        if a:
            A[u] = {1:3*a//4,2:7*a//10}.get(u,a)
    load = loads((u,a,vec) for u,a in A.items())
    print('tail support, products, peak',len(A),len(load),max(load.values()))
    assert (len(A),len(load),max(load.values())) == (3166,9028,D)
    return A


def plans(values):
    rows = [json.loads(x) for x in original("overlapping_blocks/plans.jsonl").splitlines()]
    assert len(rows)==350 and rows[338][0]==1600 and rows[-1][0]==N
    totals = [0]*(N+1)
    count = triples = tight = peak = 0
    prev = 34
    diagnostics = []
    for line,(endpoint,plan) in enumerate(rows,1):
        assert type(endpoint) is int and prev < endpoint and plan
        columns = []
        first,last = (prev+1,endpoint) if endpoint<=1600 else (1601,N)
        prev = endpoint
        points = list(range(first, N+1 if endpoint==1600 else last+1))
        raw = [0]*len(points)
        for u,k,a in plan:
            assert all(type(z) is int for z in (u,k,a)) and k in values and u>0
            t = (endpoint+u-1)//u
            frozen = endpoint==1600 and k in widths and t<70
            if frozen:
                print("frozen",u,k,a,t)
            if k in widths:
                bound = 70 if endpoint>1600 else t
                vec = [cap(k,bound,r) for r in range(1,17)]
            else:
                vec = [1]*k
            columns.append((u,a,vec))
            f = values[k]
            for i,m in enumerate(points):
                q,b = divmod(min(1600,m) if frozen else m,u)
                raw[i] += a*(u*f[q]+b*(f[q+1]-f[q]))
        costs = loads(columns)
        assert max(costs.values()) <= D
        peak = max(peak,max(costs.values()))
        count += len(costs)
        triples += len(plan)
        tight += sum(v == D for v in costs.values())
        diagnostics.append([line,endpoint,len(plan),len(costs),max(costs.values())])
        if endpoint==1600:
            bad = loads((u,a,[cap(k,70,r) for r in range(1,17)] if k in widths else [1]*k)
                        for u,k,a in plan)
            overload = [(v,c) for v,c in bad.items() if c>D]
            assert overload == [(25,10073913)] and costs[25]==9999931
            # Invalid variant on the constant word of length 1750.
            # The AP starts at 775 with step 25, in residue zero.
            # Explicitly sum all window receipts and the optimal length-50 block.
            actual = 0
            for u,k,a in plan:
                if 25%u:
                    continue
                t,y,r = 1750//u,775//u,25//u
                if k in widths:
                    for s in range(-k,t):
                        l,h = max(0,s),min(t,s+k)
                        if h-l >= 35 and l <= y and y+3*r < h:
                            actual += a*(1+(bonus.get((y-s,r),0) if h-l==k==47 else 0))
                elif r <= k:
                    assert (t,y,r,k)==(70,31,1,16) and values[k][70]==prefix(50)
                    actual += a*(0<=y and y+3*r<50)
            assert actual == bad[25]
            print("invalid extension",overload)
        for m,num in zip(points,raw):
            totals[m] = max(totals[m],num)
    assert totals[77]==130454146 and triples==4039
    print("plan rows, triples, products by row, tight, peak", len(rows), triples,count,tight,peak)
    (WORK / 'loads.tsv').write_text('line\tendpoint\tcolumns\tproducts\tpeak\n'+
        ''.join('\t'.join(map(str,row))+'\n' for row in diagnostics))
    return totals


def profile(ramps):
    # Compute values only at required lengths. Check domination globally below.
    small = [(h,a) for h,a in ramps if h<=N]
    return [sum((m-h)*a for h,a in small if h<m) for m in range(N+2)]


def area(values, ramps):
    # Integrate the normalized residue total as a function of x=q/n.
    # Up through x=1/(N+1) only the unmodified tail occurs.
    result = Q(0)
    for h,a in ramps:
        d = max(h,N+1)
        result += Q(a*(2*d-h), 2*d*d)
    # Adjacent breakpoints x=1/(j+1) and x=1/j. Exact trapezoids.
    for j in range(1,N+1):
        result += Q(values[j]*(j+1)+values[j+1]*j,2*j*j*(j+1)*(j+1))
    return result*rho/D


def calculate(old_weights, new_weights, values, Y):
    B = [(46*u,a) for u,a in old_weights.items()]
    Z = [(h*u,a*c) for u,a in new_weights.items() for h,c in [(34,13),(43,-4),(46,4)]]
    changes = Counter()
    for h,a in Z:
        changes[h] += a
    for h,a in B:
        changes[h] -= a
    last = value = slope = 0
    for h in sorted(changes):
        value += (h-last)*slope
        assert value>=0
        slope += changes[h]
        last = h
    assert slope>=0
    b,z = profile(B),profile(Z)
    assert b[93:95]==[129450660,132530948] and b[242]==661257096
    assert sum(a for h,a in B if h<=242)==4551356
    f = [x*D for x in values[16]]
    O = [max(prefix(i)*D,x) for i,x in enumerate(b)]
    assert [i for i in range(N+1) if f[i]>O[i]]==list(range(79,208))+[237,238,239]
    W = [max(x,y) for x,y in zip(O,f)]+[b[-1]]
    T = [max(x,y) for x,y in zip(W,z)]
    R = [max(x,y) for x,y in zip(T,Y)]+[z[-1]]
    assert R[:-1] == [max(x,y,t) for x,y,t in zip(f,z,Y)]
    E = [(x+D-1)//D*D for x in R[:-1]]+[z[-1]]
    K = E.copy()
    for j in range(1,N+1):
        K[j] = max(K[j],K[j-1])
    # Test every ordered join against the simpler monotone profile.
    for i in range(35,N-31):
        for j in range(35,N+4-i):
            assert K[i]+K[j] <= K[i+j-3]
    improved = [i for i in range(N+1) if K[i]>E[i]]
    print("prefix improvements",improved)
    calc = {'Prior 1/609':area(O,B),'Overlap 79-138':area(W[:139]+O[139:],B),
            'All overlaps F':area(W,B),'Truncated tail alone':area(z,Z),
            'Truncated tail and F':area(T,Z),'With local plans':area(R,Z),
            'With ceiling before joins':area(E,Z),'Final':area(K,Z)}
    C = calc['Final']
    assert Q(1,434)<Q(23077386096,10**13)<C<Q(1,433)
    (WORK / 'fraction.txt').write_text(str(C)+'\n')
    (WORK / 'profile.tsv').write_text('m\tB_D\tF_D\tZ_D\tY_D\tE\tK\n'+''.join(
        f'{m}\t{b[m]}\t{f[m]}\t{z[m]}\t{Y[m]}\t{E[m]//D}\t{K[m]//D}\n' for m in range(N+1)))
    with localcontext() as ctx:
        ctx.prec=32
        print("C", Decimal(C.numerator)/Decimal(C.denominator))
        print("margin",Decimal(C.numerator)/Decimal(C.denominator)-Decimal(1)/434)
    reported = json.loads(original('overlapping_blocks/results.json'))
    assert improved == reported['joins_improved']
    for label,q in calc.items():
        expected = reported['coefficients'][label]['exact']
        print(label, "equal" if str(q)==expected else "DIFFERENT")
        assert str(q)==expected, label
    assert calc['Overlap 79-138']-calc['Prior 1/609']==Q(reported['gain_79_138'])
    assert calc['All overlaps F']-calc['Prior 1/609']==Q(reported['gain_all_F'])


if __name__ == '__main__':
    prices = words()
    ownership()
    values = {**blocks(), **geometry()}
    calculate(old(prices), tail(), values, plans(values))
    for name in ("fraction.txt", "loads.tsv"):
        assert (WORK / name).read_bytes() == (HERE / name).read_bytes(), name
    print("PASS")
