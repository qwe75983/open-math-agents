"""Cross-check Jacobi tables at modest indices using the full matrix entries."""
from sympy import jacobi_symbol
from verify_gaps import filter_period, rows, require
from pathlib import Path
import json


def power(u, e):
    if e == 0:
        return 1,0
    if e % 2:
        p,q = power(u, e-1)
        return (2*u+1)*p + 2*u*(u+1)*q, 2*p+(2*u+1)*q
    p,q = power(u, e//2)
    return 2*p*p-1, 2*p*q


def main():
    cert = json.loads(Path(__file__).with_name('certificates.json').read_text())
    count = 0
    bymode = [0]*4
    for u,x,y,mods,proof in cert['certificates']:
        if proof == 'local':
            continue
        M = 1
        for m in mods:
            M = filter_period(u,x,y,m,M)
        h = (M & -M).bit_length()-1
        mode,checks = proof
        for l,t in checks:
            if l << (h-1) > 1024:
                continue
            (off,per,table),_ = rows(u,x,y,mode,l,h,t)
            for j in range(4):
                exponent = l << (h-1+j)
                if exponent>1024:
                    break
                p,q = power(u,exponent)
                a,b = power(u,2*exponent)
                expected = table[j if j < off else off+(j-off)%per]
                for index, sign in enumerate([1,-1]):
                    e = sign if l%4 == 1 else -sign
                    num = [-2*x-u*u, -2*y-(u+1)**2,
                           e*2*(u+1)*b*y-u*u, e*2*u*b*x-(u+1)**2][mode]
                    den = p if mode<2 else a
                    raw = jacobi_symbol(num,den)
                    require(expected[index] == (raw == -1), 'mismatch',u,x,l,j,sign)
                    count += 1
                    bymode[mode] += 1
    print('Compared',count,'symbols with direct evaluation. Counts by mode',bymode)


if __name__ == '__main__':
    main()
