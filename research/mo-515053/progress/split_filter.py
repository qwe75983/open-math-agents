"""Necessary conditions only. Python 3.10+, standard library. No network."""
import argparse
from math import isqrt, prod


def prime_powers(n):
    """Return (prime, full prime power) pairs. Intended for modest gaps."""
    if n < 1:
        raise ValueError("n must be positive")
    p = 2
    while p*p <= n:
        if n % p == 0:
            power = 1
            while n % p == 0:
                n //= p
                power *= p
            yield p, power
        p = 3 if p == 2 else p + 2
    if n > 1:
        yield n, n


def splits(u, v):
    """List every split compatible with the size, coprimality and prime tests.

    The unknown cubic C is NOT used. Its divisibility constraints
    x | C and y | C+1 could exclude more pairs.
    """
    if not 1 <= u <= v:
        raise ValueError("expected 1 <= u <= v")
    threshold = (2*u+1)**2
    V = v*(v+1)
    ys = [1]
    for k in (v, v+1):
        for p, power in prime_powers(k):
            if p % 3 == 1:
                ys += [y*power for y in ys if y*power*threshold < V]
    return [(V//y, y) for y in ys if y > threshold and V//y > threshold]


def bounds(u):
    """Lower bounds on v and A. Applicable only if the linear sum equals 1."""
    if u < 1:
        raise ValueError("expected a positive gap")
    p = 2*u+1
    v_min = max(5*p*p, (p**3+1)//2)
    return v_min, p*(2*v_min+1)+1


def gap_filter(u, v, *, use_cubic=True):
    if not 1 <= u <= v:
        raise ValueError("expected 1 <= u <= v")
    if 10*(2*u+1)**2 >= 2*v+1:
        return "excluded by the quadratic gap", []
    if use_cubic and v < bounds(u)[0]:
        return "excluded by the cubic gap", []
    n = u*(u+1)*v*(v+1)
    if isqrt(n)**2 == n:
        return "excluded by the square test", []
    pairs = splits(u, v)
    if not pairs:
        return "excluded by the factor split", []
    return "undecided", pairs


def offset_filter(u, v, d):
    """Use the simultaneous identities. The fourth magnitude d must be positive."""
    if d < 1:
        raise ValueError("expected d >= 1")
    status, choices = gap_filter(u, v)
    if not choices:
        return status, []
    if d+u+v+1 <= (2*u+1)*(2*v+1):
        return "excluded by the height bound", []
    t = d-u*v
    matches = [(x, y) for x, y in choices if t*(t+1)%x == 0 and (t*t+t+1)%y == 0]
    if not matches:
        return "excluded by the offset split", []
    w = 2*d+u+v+1
    for j in (u, v):
        t = d+j*(w+1)
        c = t*(t+1)
        if (c*(c+1)) % (j*(j+1)*w*(w+1)):
            return "excluded by the other pairings", []
    return "undecided", matches


def benchmark():
    print("u,total,after_square,after_split,removed_by_split,after_cubic,removed_by_cubic")
    for u in range(1, 51):
        n = (2*u+1)**2
        a = b = c = 0
        for v in range(5*n, 15*n):
            status, _ = gap_filter(u, v, use_cubic=False)
            a += status in ("excluded by the factor split", "undecided")
            b += status == "undecided"
            if status == "undecided" and v >= bounds(u)[0]:
                c += 1
        print(f"{u},{10*n},{a},{b},{a-b},{c},{b-c}")


def test():
    from math import gcd
    assert gap_filter(1, 49)[0] == "excluded by the square test"
    assert gap_filter(1, 63)[0] == "excluded by the factor split"
    assert bounds(100) == (4060301, 1632241204)
    assert gap_filter(10, 4630)[0] == "excluded by the cubic gap"
    assert gap_filter(10, 4631)[0] != "excluded by the cubic gap"
    assert offset_filter(1, 48, 125)[0] == "excluded by the height bound"
    for u in range(1, 501):
        p = 2*u+1
        v, a = bounds(u)
        assert 2*v-1 <= max(p**3, 10*p*p) < 2*v+1
        assert a-1 == p*(2*v+1) and a > p**4
    # Independent exhaustive comparison on a small range, including prime powers.
    for u in range(1, 6):
        for v in range(u, 201):
            n = v*(v+1)
            b = (2*u+1)**2
            ref = set()
            for y in range(b+1, n//(b+1)+1):
                if n%y or gcd(y, n//y) != 1:
                    continue
                if all(p%3 == 1 for p, _ in prime_powers(y)):
                    ref.add((n//y, y))
            assert ref == set(splits(u, v)), (u, v)
            assert prod(k for _, k in prime_powers(n)) == n
    for u, v, d in ((1, 46, 125), (3, 300, 1001), (10, 2550, 4200)):
        a, b, c = d+1+u+v, d+1+v, d+1+u
        w = a+d
        cubic = (-a**3+b**3+c**3-d**3-1)//3
        for j, k, t in ((u, v, d-u*v), (u, w, d+u*(w+1)), (v, w, d+v*(w+1))):
            assert t*(t+1) == cubic+j*(j+1)*k*(k+1)
        offset_filter(u, v, d)
    print("Self-test passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_mutually_exclusive_group(required=True)
    actions.add_argument("--bounds", type=int, metavar="U")
    actions.add_argument("--gaps", type=int, nargs=2, metavar=("U", "V"))
    actions.add_argument("--offset", type=int, nargs=3, metavar=("U", "V", "D"))
    actions.add_argument("--benchmark", action="store_true")
    actions.add_argument("--test", action="store_true")
    args = parser.parse_args()
    if args.test:
        test()
    elif args.bounds is not None:
        vmin, amin = bounds(args.bounds)
        print("v_min =", vmin, "A_min =", amin)
    elif args.offset:
        print(offset_filter(*args.offset))
    elif args.benchmark:
        benchmark()
    else:
        print(gap_filter(*args.gaps))
