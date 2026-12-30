"""Standalone audit via transition words, explicit starts and slope jumps."""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from itertools import accumulate
import json
from math import gcd, lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE.parent
N = 6000
D = 10000000
LENGTHS = [35,36,37,38,39,40,41,42,43,47,48,49,50]
RESULTS = json.loads((HERE/'results.json').read_text())
TARGETS = RESULTS['coefficients']


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def smooth(v):
    if v < 1:
        return False
    while gcd(30030,v) > 1:
        v //= gcd(30030,v)
    return v == 1


def word_check():
    prices = {(a,d):13 for a in range(47) for d in range(1,16) if a+3*d < 47}
    words = set()
    counts = {}
    lines = (DATA/'peer_review/transitions50.txt').read_text().splitlines()
    check(lines[-1].startswith('finished '), 'transition run incomplete')
    for line in lines:
        if line.startswith('histogram '):
            _, n, *row = line.split()
            counts[int(n)] = list(map(int,row))
        if not line.startswith('changes 47 '):
            continue
        _, _, cost, changes = line.split()
        bits = [0]
        for c in reversed(f'{int(changes):046b}'):
            bits.append(bits[-1] ^ int(c))
        hits = {(a,d) for a,d in prices if len(set(bits[a:a+4*d:d])) == 1}
        check(len(hits) == int(cost), 'transition cost')
        words.add(tuple(bits))
        credit = len(hits) + 2*len(hits & {(15,5),(16,5)}) + len(hits & {(9,7),(9,11)})
        check(credit >= 13, 'underpriced low word')
        for h in hits:
            prices[h] = min(prices[h],len(hits))
    for j,n in enumerate(LENGTHS,1):
        check(sum(counts[n][:j]) == 0, 'stored exclusion')
    check(len(words) == sum(counts[47]) == 186, 'missing low word')
    a = {int(u):x for u,x in json.loads((DATA/'results/k12.json').read_text())['weights'].items()}
    check(len(a) == 759 and all(smooth(u) and x>0 for u,x in a.items()), 'original support')
    cost = Counter()
    for (_,r),g in prices.items():
        cost[r] += 8580//g
    products = {r*u for r in cost for u in a}
    peak = max(sum(cost[r]*a.get(v//r,0) for r in cost if v%r == 0) for v in products)
    check((len(products),peak) == (2616,85799999999), 'original convolution')
    return a


def blocks_by_target(r):
    # Minimum required number of points to force at least j hits.
    widths = [l-3 for l in LENGTHS if l-1 <= 3*r+2]
    need = [3]
    while need[-1] <= N+1:
        need.append(min(w+need[max(0,len(need)-i)] for i,w in enumerate(widths,1)))
    return [max(0,bisect_right(need,t)-1) for t in range(N+2)]


def explicit_windows(l):
    values = []
    caps = []
    for t in range(101):
        starts = []
        total = 0
        for s in range(1-l,t):
            k = min(t,s+l) - max(0,s)
            if k >= 35:
                total += 13 if k == l == 47 else bisect_right(LENGTHS,k)
                starts.append(s)
        values.append(total)
        # Search the possible hit starts directly, including both boundaries.
        row = {}
        for r in range(1,17):
            if 3*r >= min(l,t):
                continue
            row[r] = max((bisect_right(starts,y) - bisect_right(starts,y+3*r-l)
                          for y in range(t-3*r)),default=0)
            if t >= 47 and l == 47:
                row[r] += {5:4,7:1,11:1}.get(r,0)
        caps.append(row)
    for i in range(1,101):
        check(all(caps[i].get(r,0) >= x for r,x in caps[i-1].items()), 'cap order')
    return values + [values[-1]+j*(values[-1]-values[-2]) for j in range(1,N-98)], caps


def tail(cost):
    # Construct by a prime-power grid and read the earlier loads by divisors.
    nums = {1}
    for p in (13,11,7,5,3,2):
        nums = {a*p**e for a in nums for e in range(20) if a*p**e <= 10**6}
    w = {}
    def load(v):
        return sum(cost[r]*w.get(v//r,0) for r in cost if v%r == 0)
    for u in sorted(nums):
        a = min((D-load(u*r))//c for r,c in cost.items())
        if u == 1:
            a = a*3//4
        if u == 2:
            a = a*7//10
        if a:
            w[u] = a
    check(len(w) == 3166 and min(w.values()) > 0, 'tail support')
    check(max(load(v) for v in {u*r for u in w for r in cost}) <= D, 'tail capacity')
    return w


def plans(values, caps):
    out = [0]*(N+1)
    prev = 34
    for line in (HERE/'plans.jsonl').read_text().splitlines():
        anchor, cols = json.loads(line)
        check(prev < anchor <= N, 'anchors')
        start = min(prev,1600)+1
        stop = anchor if anchor < 1600 else N
        score = [0]*(stop+1)
        load = Counter()
        for u,k,a in cols:
            check(all(type(x) is int and x>0 for x in (u,k,a)) and smooth(u), 'support')
            cut = stop
            if anchor == 1600 and k > 16 and u*69 >= 1600:
                cut = 1600
            c = caps[k][min(100, (cut+u-1)//u)] if k > 16 else dict.fromkeys(range(1,k+1),1)
            for r,x in c.items():
                load[r*u] += a*x
            table = values[k]
            # One point added at a time grows exactly one residue.
            h = sum(table[len(range(b,start-1,u))] for b in range(u))
            for m in range(start,stop+1):
                if m <= cut:
                    q = (m-1)//u
                    h += table[q+1]-table[q]
                score[m] += a*h
        check(max(load.values()) <= D, 'overload')
        for m in range(start,stop+1):
            out[m] = max(out[m],score[m])
        prev = anchor
    check(prev == N, 'plans incomplete')
    return out


def evaluate(jumps, profiles):
    # Rebuild the entire profile by second differences. No mass formula.
    h = len(profiles)-1
    slopes = list(accumulate(jumps[i] for i in range(h+3)))
    raw = [0]+list(accumulate(slopes))
    p = profiles+raw[h+1:h+3]
    big = lcm(*range(1,h+2))*30030**24*34*43*46
    total = sum((p[i+1]+p[i-1]-2*p[i])*(big//i) for i in range(1,h+2))
    for i,v in jumps.items():
        if i > h+1:
            check(big%i == 0, 'denominator')
            total += v*(big//i)
    rho = sum(gcd(i,30030)==1 for i in range(30030))
    return Fraction(total*rho,2*30030*D*big)


def equal(x, name):
    check(str(x) == TARGETS[name]['exact'], name)
    print(name, 'OK')


def main():
    a = word_check()
    values = {r:blocks_by_target(r) for r in range(11,17)}
    caps = {}
    for k in [36,39,42,43,47,50]:
        values[k], caps[k] = explicit_windows(k)
    b = Counter({46*u:x for u,x in a.items()})
    f = values[16]
    old = [bisect_right(LENGTHS,m)*D for m in range(94)]
    equal(evaluate(b,old), 'Prior 1/609')
    raw = [0]+list(accumulate(accumulate(b[i] for i in range(N))))
    merged = [max(f[m]*D,x) for m,x in enumerate(raw)]
    equal(evaluate(b,merged[:139]), 'Overlap 79-138')
    equal(evaluate(b,merged), 'All overlaps F')
    check(47*raw[242] >= 239*13*D and 47*(raw[243]-raw[242]) > 13*D, 'cutoff')
    w = tail(caps[47][100])
    jumps = Counter()
    for t in range(1,100):
        v = values[47][t+1]+values[47][t-1]-2*values[47][t]
        if v:
            for u,x in w.items():
                jumps[t*u] += v*x
    equal(evaluate(jumps,[0]),'Truncated tail alone')
    z = [0]+list(accumulate(accumulate(jumps[i] for i in range(N))))
    local = plans(values,caps)
    best = list(map(max,z,merged,local))
    equal(evaluate(jumps,best),'With local plans')
    rounded = [D*(-(-x//D)) for x in best]
    equal(evaluate(jumps,rounded),'With ceiling before joins')
    # A running maximum suffices here. This independent bound matches the DP.
    final = evaluate(jumps,list(accumulate(rounded,max)))
    equal(final,'Final')
    check(434*final > 1 and 433*final < 1, 'reciprocal')
    print('Independent audit passed')


if __name__ == '__main__':
    main()
