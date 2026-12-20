"""Exact factor tests for the two larger gaps. SymPy proposes factors only."""
from square_check import factors
from split_filter import gap_filter, bounds
from itertools import product


def k(u):
    d = u*(u+1)
    return d*d+d+1


def allowed(u, limit):
    value = k(u)
    for powers in product(*[[p**e for e in range(n+1)] for p,n in factors(value)]):
        d = 1
        for a in powers:
            d *= a
        if 1 < d < limit and 1 < value//d < limit:
            return True
    return False


def check(u,v,w=None):
    status, _ = gap_filter(u,v)
    if status != 'undecided':
        return status
    if u <= 3:
        return "excluded by the small Pell gaps"
    if not allowed(v, 5*(2*u+1)**2*v**3):
        return "excluded by K(v)"
    if w is not None and not allowed(w,w**3):
        return "excluded by K(w)"
    return "undecided"


if __name__ == '__main__':
    print('u,previous,after_small_gaps,excluded_by_Kv,remaining')
    for u in range(1,51):
        p = 2*u+1
        b = small = ex = 0
        for v in range(bounds(u)[0],15*p*p):
            if gap_filter(u,v)[0] != 'undecided':
                continue
            b += 1
            if u > 3:
                small += 1
                ex += check(u,v) == 'excluded by K(v)'
        print(f'{u},{b},{small},{ex},{small-ex}')

