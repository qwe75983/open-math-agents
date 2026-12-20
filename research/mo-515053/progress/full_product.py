"""Check the symbol of the full product, without the constant-factor shortcut."""
from math import gcd
from pathlib import Path
import json
from verify_gaps import require, symbol, filter_period, rows


def alt_power(u, k, M):
    if not k:
        return 1,0
    x,y = alt_power(u,k//2,M)
    p,q = (2*x*x-1)%M, 2*x*y%M
    if k%2:
        p,q = ((2*u+1)*p+2*u*(u+1)*q)%M, (2*p+(2*u+1)*q)%M
    return p,q


def check(u,x,y,l,h,mode,table):
    D = u*(u+1)
    if mode < 2:
        val = (-2*x-u*u, -2*y-(u+1)**2)[mode]
        M = 4*abs(val)
    else:
        c,d = ((2*(u+1)*y,u*u),(2*u*x,(u+1)**2))[mode-2]
        g = gcd(c,d)
        c,d = c//g,d//g
        f = d & -d
        val = c**4-D**2*d**4
        M = 4*abs(val)*f
    p,q = alt_power(u,l<<(h-1),M)
    for j, entry in enumerate(table):
        for i,sgn in enumerate((1,-1)):
            e = sgn if l%4 == 1 else -sgn
            if mode < 2:
                den = p
            else:
                diff = c*q-e*d*p
                if val<0 and e==1:
                    diff = -diff
                den = diff%M//f
            require((symbol(val,den)==-1)==entry[i], 'full product',u,x,l,j,i)
        p,q = (2*p*p-1)%M, 2*p*q%M


def main():
    cert = json.loads(Path(__file__).with_name('certificates.json').read_text())
    total = 0
    for u,x,y,mods,proof in cert['certificates']:
        if proof == 'local':
            continue
        M = 1
        for m in mods:
            M = filter_period(u,x,y,m,M)
        h = (M & -M).bit_length()-1
        mode,checks = proof
        for l,t in checks:
            (_,_,table),n = rows(u,x,y,mode,l,h,t)
            check(u,x,y,l,h,mode,table)
            total += n
    print('Full-product cross-check passed for',total,'states, both signs')


if __name__ == '__main__':
    main()
