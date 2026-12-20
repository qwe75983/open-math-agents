"""Independent check of the six residue states, using Python integers only."""
from math import lcm

def jacobi(x, n):
    assert n > 0 and n % 2 == 1
    x %= n
    sign = 1
    while x:
        while x % 2 == 0:
            x //= 2
            if n % 8 in (3, 5):
                sign *= -1
        if x % 4 == n % 4 == 3:
            sign *= -1
        x, n = n % x, x
    return sign if n == 1 else 0

def check():
    mod = lcm(4092, 2244)
    p, t = 17, 6
    seen = {}
    while (p, t) not in seen:
        seen[p,t] = len(seen) + 1
        row = [(k*t+e*p) % (4*m) for k,m in [(16,1023),(5,561)] for e in (1,-1)]
        vals = [jacobi(m,l) for m,l in zip((1023,1023,561,561),row)]
        print(seen[p,t], p, t, row, vals)
        if vals != [-1]*4:
            raise ArithmeticError(vals)
        p, t = (2*p*p-1)%mod, (2*p*t)%mod
    print("next row", seen[p,t])
    if len(seen) != 6 or seen[p,t] != 3:
        raise ArithmeticError("unexpected cycle")

if __name__ == "__main__":
    check()

