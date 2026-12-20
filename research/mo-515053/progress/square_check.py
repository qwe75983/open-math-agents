"""Exhaustive square-gap check. Python 3.10+ and sympy for factor proposals."""
from functools import cache
from itertools import product
from math import gcd, isqrt, prod
from sympy import factorint
from sys import argv


@cache
def prime(p):
    if p < 10000:
        return p >= 2 and all(p % i for i in range(2, isqrt(p)+1))
    # Lucas certificate using a recursively verified factorization.
    fs = factors(p-1)
    return any(pow(a, p-1, p) == 1 and
               all(pow(a, (p-1)//q, p) != 1 for q, _ in fs)
               for a in range(2, 10000))


@cache
def factors(k):
    fs = tuple((int(p), int(n)) for p, n in factorint(k).items())
    if prod(p**n for p, n in fs) != k or not all(n > 0 and prime(p) for p,n in fs):
        raise ValueError(f"missing certificate for {k}")
    return fs


def small_divisors(k):
    for powers in product(*[[p**u for u in range(n+1)] for p,n in factors(k)]):
        i = prod(powers)
        if i*i < k:
            yield i


def recover(root, twice):
    # twice = root*((2*b+root^2)^2 + root^4)
    if twice % root:
        return []
    v = twice//root - root**4
    if v < 0 or isqrt(v)**2 != v:
        return []
    return [(w-root**2)//2 for w in {isqrt(v), -isqrt(v)} if (w-root**2)%2 == 0]


def run(limit):
    pairs = candidates = splits = integral = recovered = 0
    matches = set()
    for s in range(2, limit+1):
        for r in range(1,s):
            pairs += 1
            if gcd(r,s) != 1:
                continue
            for e in (-1,1):
                if (r*r-s*s-e) % 30:
                    continue
                candidates += 1
                k = (s**10-r**10-4*e)//5
                for i in small_divisors(k):
                    splits += 1
                    j = k//i
                    if (j-i)%r or (j+i)%s:
                        continue
                    integral += 1
                    for b,d in product(recover(r,j-i),recover(s,j+i)):
                        recovered += 1
                        if (b+r*r)**5 + d**5 - b**5 - (d+s*s)**5 != e:
                            raise ArithmeticError((r,s,b,d,e))
                        matches.add((r,s,b,d,e))
    print(f"root limit {limit}, ordered r<s pairs {pairs}, admissible (r,s,e) {candidates}")
    print(f"factor pairs {splits}, divisible pairs {integral}, reconstructed {recovered}")
    print("matches", sorted(matches))


if __name__ == '__main__':
    run(int(argv[1]) if len(argv)>1 else 100)

