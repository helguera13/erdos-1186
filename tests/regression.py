"""Small deterministic tests. Neither enumerator is invoked."""
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[1]


def rows(name):
    return (ROOT / name).read_text().splitlines()


class Evidence(unittest.TestCase):
    def test_two_encodings(self):
        tree, changes, hist = Counter(), Counter(), {}
        for line in rows('audit/tree.txt'):
            if line.startswith('tree '):
                n, cut, *values = map(int, line.split()[1:])
                hist[n] = values
            else:
                tree[tuple(map(int, line.split()))] += 1
        for line in rows('peer_review/transitions50.txt'):
            key, *data = line.split()
            if key == 'histogram':
                self.assertEqual(hist[int(data[0])], list(map(int, data[1:])))
            if key == 'changes':
                n, c, z = map(int, data)
                x = 0
                for j in range(1, n):
                    x |= (((x ^ z) >> (j-1)) & 1) << j
                changes[n, c, x] += 1
        self.assertEqual(tree, changes)
        self.assertEqual(Counter(n for n, c, x in tree), {47:186, 48:24, 49:4})
        for i, n in enumerate([*range(35,44), *range(47,51)], 1):
            self.assertEqual(sum(hist[n][:i]), 0)

    def test_plan339(self):
        endpoint, plan = json.loads(rows('overlapping_blocks/plans.jsonl')[338])
        self.assertEqual(endpoint, 1600)
        # Direct receipts for (775,25) on the constant 1750-word.
        # A first 50-block covers indices 31,32,33,34 at stride 25.
        def total(freeze):
            value = 0
            for u, k, weight in plan:
                if 25 % u:
                    continue
                y, r = 775//u, 25//u
                if k <= 16:
                    self.assertEqual((u,k,y,r), (25,16,31,1))
                    value += weight
                    continue
                self.assertEqual(k, 47)
                size = (1600 if freeze and u == 25 else 1750)//u
                for start in range(1-k, size):
                    lo, hi = max(start,0), min(start+k,size)
                    if hi-lo >= 35 and lo <= y and y+3*r < hi:
                        bonus = 2 if hi-lo == 47 and r == 5 and y-start in (15,16) else 0
                        value += weight*(1+bonus)
            return value
        self.assertEqual(total(True), 9999931)
        self.assertEqual(total(False), 10073913)
        self.assertLess(total(True), 10**7)
        self.assertGreater(total(False), 10**7)

    def test_claims(self):
        num = json.loads((ROOT/'overlapping_blocks/results.json').read_text())
        s = num['coefficients']['Final']['exact']
        self.assertEqual(s, (ROOT/'audit/fraction.txt').read_text().strip())
        self.assertEqual(list(map(len, s.split('/'))), [1726,1729])
        full, reduced = Fraction(s), Fraction(2304327448998145, 10**18)
        self.assertTrue(Fraction(1,434) < reduced < Fraction(23077386096,10**13) < full < Fraction(1,433))
        self.assertEqual(full*10**23//1, 230773860960988351305)
        self.assertEqual(547*227272+9*681818, 130454146)


if __name__ == '__main__':
    unittest.main()
