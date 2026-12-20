"""Second finite-height computation. Python integers and CRT only.
This implementation scans A²=1 (mod u(u+1)) rather than looping over Y.
"""
from functools import lru_cache
from math import isqrt
from sys import argv


@lru_cache(maxsize=2)
def roots(n):
    """All roots of a² = 1 mod n by prime powers and the Chinese remainder theorem."""
    left, p, m, R = n, 2, 1, [0]
    while left > 1:
        if p*p > left:
            p = left
        q = 1
        while left%p == 0:
            q *= p
            left //= p
        if q > 1:
            B = {1, q-1}
            if p == 2 and q >= 8:
                B.update([q//2-1,q//2+1])
            inv = pow(m,-1,q)
            R = [a+m*((b-a)*inv%q) for a in R for b in B]
            m *= q
        p = 3 if p == 2 else p+2
    if m != n or len(set(R)) != len(R) or not all((a*a-1)%n == 0 for a in R):
        raise ArithmeticError(('bad CRT',n))
    return R


def seeds(u,stats):
    v = u+1
    D = u*v
    K = D*D+D+1
    stop = isqrt(v*K)
    for a in roots(u):
        for b in roots(v):
            # u = -1 modulo v, so A = a + u*(a-b) modulo D.
            residue = a+u*((a-b)%v)
            start = residue + D if residue <= D else residue
            for A in range(start,stop+1,D):
                stats[0] += 1
                r2,rem = divmod(A*A-K,D)
                if rem:
                    raise ArithmeticError('nonintegral residue')
                r = isqrt(r2)
                if r*r == r2:
                    for gap in {r,-r}:
                        x,y = A+v*gap,A+u*gap
                        if x > 0 and y > 0:
                            if v*y*y-u*x*x != K or (u+v)*x > 2*v*y:
                                raise ArithmeticError(('seed',u,x,y))
                            stats[1] += 1
                            yield x,y


def main(limit):
    bound = (2*limit+3)**4
    ceiling = 2*bound**2
    stats = [0,0,0]
    for u in range(4,limit+1):
        v = u+1
        for x,y in seeds(u,stats):
            while max(x,y) <= ceiling:
                stats[2] += 1
                s,t = 2*x-u*u,2*y-v*v
                if (s>=0 and t>=0 and isqrt(s)**2==s and isqrt(t)**2==t
                        and x != u*u and y != v*v):
                    raise ArithmeticError(('check candidate',u,x,y))
                x,y = (2*u+1)*x+2*v*y,2*u*x+(2*u+1)*y
    print('gaps 4 through',limit,'height at most',bound)
    print('CRT candidates',stats[0],'seeds',stats[1],'Pell points',stats[2])
    print('no nonzero solution in this range')


if __name__ == '__main__':
    main(int(argv[1]) if len(argv)>1 else 10000)
