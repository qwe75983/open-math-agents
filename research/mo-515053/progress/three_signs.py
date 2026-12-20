"""Search the three-against-one sign pattern for signed fifth powers.
The finite bounds follow from ThreeTerms.signed_bound (its last two inequalities).
This is a reproducibility check, not part of the Lean proof.
"""
import argparse
from bisect import bisect_left
from math import isqrt


def search(limit):
    checked = 0
    hits = []
    for residue in (29, 31):
        for t in range(residue, limit+1, 30):
            # A^5-B^5-C^5-D^5 = s and A-B-C-D = -t are congruent modulo 30.
            s = 1 if residue == 29 else -1
            for u in range(1, (t-1)//5+1):
                cd = t+u
                maximum = isqrt(isqrt((cd**5-1)//(5*u)))
                # Strictly increasing for b>=1, indexed from zero.
                jumps = [(b+u)**5-b**5 for b in range(maximum+1)]
                for d in range(1, cd//2+1):
                    c = cd-d
                    checked += 1
                    target = c**5+d**5+s
                    b = bisect_left(jumps, target)
                    if c <= b <= maximum and jumps[b] == target:
                        row = (s*(b+u), -s*b, -s*c, -s*d)
                        assert sum(x**5 for x in row) == 1
                        assert abs(sum(row)) == t
                        hits.append(row)
    return checked, hits


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=118)
    args = parser.parse_args()
    if args.limit < 1:
        parser.error("expected a positive limit")
    count, rows = search(args.limit)
    print("Upper bound on absolute linear sum:", args.limit)
    print("Triples (t, u, d) tested:", count)
    print("Exact solutions:", len(rows))
    for row in rows:
        print(row)
