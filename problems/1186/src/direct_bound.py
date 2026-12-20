"""Standalone arithmetic check for the new bound. Uses no masks or overnight data."""
from collections import Counter
from fractions import Fraction as Q
import json
from math import gcd
from pathlib import Path

EXPECTED = Q(11434918717625005790575088299334707553,6958087159889679035785683120000000000000)


def need(test):
    if not test:
        raise ValueError('invalid finite evidence or arithmetic')


def verify():
    e = Path('results/cells8.txt').read_text().splitlines()
    need(e == [f'E {n} 0' for n in range(35,44)] + ['N 0 32768 97702281'])
    # Enumeration completeness is a separate obligation of cell_replay.cpp.
    lengths = Counter()
    seen = set()
    least = {(i,r):13 for r in range(1,16) for i in range(47-3*r)}
    words = []
    lines = Path('results/cells12.txt').read_text().splitlines()
    need(lines.pop() == 'N 0 32768 1742113289')
    for line in lines:
        label,n,t,x = line.split()
        n,t,x = map(int,(n,t,x))
        need(label=='P' and n in (47,48,49) and 0<=x<2**n and (n,x) not in seen)
        seen.add((n,x))
        events = []
        for i in range(n):
            for j in range(i+1,n):
                r = j-i
                if i+3*r >= n:
                    break
                subset = sum((x >> (i+z*r)) & 1 for z in range(4))
                if subset in (0,4):
                    events.append((i,r))
        need(n-37 <= len(events) == t <= 12)
        lengths[n,t] += 1
        if n==47:
            words.append(events)
            for event in events:
                least[event] = min(least[event],t)
    need(lengths == {(47,10):4,(47,11):20,(47,12):162,(48,11):4,(48,12):20,(49,12):4})
    # 8580 = lcm(10,11,12,13). Words outside the list have >=13 hits.
    mass = Counter()
    for (i,r),cost in least.items():
        mass[r] += 8580//cost
    need(all(sum(8580//least[e] for e in events)>=8580 for events in words))
    data = json.loads(Path('results/k12.json').read_text())
    weights = {int(u):a for u,a in data['weights'].items()}
    need(len(weights)==759 and all(u>0 and 30030**16 % u == 0 and
                                  type(a)==int and a>0 for u,a in weights.items()))
    products = {r*u for r in range(1,16) for u in weights}
    loads = [sum(mass[r]*weights.get(v//r,0) for r in range(1,16) if v%r==0) for v in products]
    need(len(products)==2616 and max(loads)<=8580*10**7)

    # Sum short chains by thresholds, long chains by retained windows.
    # At length >=94, for h<94, (m-h)=(94-h)+(m-94).
    short = sum(Q(1,(l-1)*l)-Q(1,93*94) for l in [*range(35,44),47,48,49,50])
    long = Q(0)
    for u,a in weights.items():
        h = 46*u
        part = Q(94-h,93*94)+Q(1,94) if h < 94 else Q(1,h)
        long += part*a/10**7
    value = Q(sum(gcd(i,30030)==1 for i in range(30030)),2*30030)*(short+long)
    need(value==EXPECTED and value>Q(1,609))
    print('Step masses / 8580', [mass[r] for r in range(1,16)])
    print('First costs', sorted(Counter(least.values()).items()))
    print('Products',len(products),'maximum',max(loads),'capacity',8580*10**7)
    print('Direct coefficient',value,'>',Q(1,609))


if __name__ == '__main__':
    verify()
