"""Exact pair-level Jacobi filter for the signed fifth-power sum equation."""
from math import gcd
from square_check import factors
from check_table import jacobi


def reject(u, v):
    if (u+v-1) % 30:
        return "sum"
    if gcd(u, v) != 1:
        return "gcd"
    N, r = divmod(u**5 + v**5 + 4, 5)
    if r or N % 2 != 1:
        raise ArithmeticError("parity")
    if jacobi(-u*v, abs(N)) == -1:
        return "whole"
    for p, k in factors(abs(N)):
        if jacobi(-u*v,p) == -1 and (k % 2 or p % 4 == 3):
            return "prime"
    return "undecided"


def local(u,v,m):
    A = {(a**5+(u-a)**5)%m for a in range(m)}
    return any((1-b**5-(v-b)**5)%m in A for b in range(m))


if __name__ == "__main__":
    from collections import Counter
    from sympy import primerange
    for u,v in [(8,-37),(-5,36)]:
        mods = [8,9,25,49,121,169,*primerange(7,101)]
        if not all(local(u,v,m) for m in mods) or reject(u,v) != 'prime':
            raise ArithmeticError((u,v))
        print((u,v), 'passed',len(mods),'local tests, rejected by prime test')
    for S in [-29,31,-59,61]:
        A = Counter()
        for i in range(1,1001):
            u = i if S < 0 else -i
            A[reject(u,S-u)] += 1
        print(S,dict(A))
