"""Independent finite check. No Jacobi symbols or external dependencies.
For gaps 4..limit enumerate inverse-reduced positive Pell seeds using the
necessary residue y² = 1 mod u, then iterate to a certified height bound.
"""
from math import isqrt
from sys import argv


def check(limit=100):
    bound = (2*limit+3)**4
    points = residues = tested = 0
    for u in range(4,limit+1):
        v = u+1
        k = (u*v)**2 + u*v + 1
        last = isqrt((u+v)**2*k//v)
        for r in range(u):
            if (r*r-1)%u:
                continue
            for Y in range(r,last+1,u):
                residues += 1
                raw = v*Y*Y-k
                if raw <= 0:
                    continue
                x = isqrt(raw//u)
                if u*x*x != raw:
                    continue
                points += 1
                y = Y
                while max(x,y) <= 2*bound**2:
                    tested += 1
                    if v*y*y-u*x*x != k:
                        raise ArithmeticError('norm')
                    s,t = 2*x-u*u,2*y-v*v
                    if s >= 0 and t >= 0 and isqrt(s)**2 == s and isqrt(t)**2 == t:
                        a = -u+isqrt(s)
                        c = v+isqrt(t)
                        if a%2 == c%2 == 0:
                            a,c = a//2,c//2
                            b,d = -u-a,v-c
                            if a*b*c*d:
                                raise ArithmeticError(('check candidate', u,a,b,c,d))
                    x,y = (u+v)*x + 2*v*y, 2*u*x+(u+v)*y
    print('gaps 4 through',limit,'height at most',bound)
    print('residue candidates',residues,'seeds',points,'Pell points',tested)
    print('no nonzero solution in this range')


if __name__ == '__main__':
    check(int(argv[1]) if len(argv)>1 else 100)
