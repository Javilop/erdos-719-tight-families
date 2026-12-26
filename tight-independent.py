#!/usr/bin/env python3
"""Independent arithmetic checks for 4zz7qr (08dab95).
Python >=3.9. python3 tight-independent.py /path/to/erdos-719-tight-families/paper.tex
The input is read literally, never executed. Treat the graph prices and external
cut bounds as inputs. No graph enumeration or proof assistants required.
"""
import sys
from pathlib import Path
from fractions import Fraction
from itertools import combinations
from functools import lru_cache

def check(ok, *msg):
    if not ok:
        raise ValueError(msg)

INF=10**9
# §17. Compute the triangle bounds directly, allow arbitrary labelled C4 for h=1.
E=list(combinations(range(5),2))
F=[set(combinations(t,2)) for t in combinations(range(5),3)]
for m in range(1,11):
    save=27*(2-2*Fraction(2,3)**m-Fraction(m,3)*Fraction(2,3)**(m-1))
    pay=0
    for d in range(m,min(3*m,10)+1):
        for edges in combinations(E,d):
            slots=set(edges)
            f=min(10-m,sum(t<=slots for t in F))
            pay=max(pay,6*min(m,5)+f)
            if (m>=2 and {(0,1),(2,3)}<=slots and not slots&{(0,2),(1,3)}):
                pay=max(pay,6*min(m,2)+3+f)
    check(pay<save,m,pay,save)
    print("M =",m,"cost <=",pay,"savings >=",save,"(1/27 units)")

# §§23–27. The price function is affine in n. Sweep all the integer parameters first.
def support(ranks,strict):
    prices=set()
    for r in ranks:
        cap=r-int(strict)
        for b in range(1+cap//3):
            for l in range(1+b):
                for s in range(min(r-b,cap-3*b)+1):
                    for a in range(r-b-s+1):
                        if 3*b+s+bool(a)>cap:
                            continue
                        for k in range(bool(a),a+1):
                            j=k if k<2 else 1+(k+1)//2
                            if j+3*l>cap:continue
                            c=(a+k)//2
                            if k<=(9 if strict else 2):c=min(c,2*k)
                            prices.add((12*r+4*b-10*l+2*s+c,l))
    return lambda n:max(x+y*n for x,y in prices)
lo=support(range(1,24),False)
hi=support(range(24,30),True)
check(lo(15)<=348)
caps={n:(hi(n)-26*n-4)//2 for n in range(13,19)}
check([hi(n) for n in caps]==[423,430,438,446,454,462])
print("Support cap at 15 (equality)",lo(15),"excess caps",caps)

# §§38–39. Compute E by minimum active degree. The six cut conditions
# (five for twelve points, one for thirteen) are mathematical inputs.
def K(h):return (h-1)**2//4
@lru_cache(None)
def bound(h,t,a):
    if a>=h or t>K(h):return INF
    if t<=0:return (h*a+1)//2
    best=INF
    for d in range(a,h):
        if t>K(h-1)+max(0,d-h//2):continue
        need=max((h*d+1)//2,(t*(h*(h-1)//2)+K(h)-1)//K(h),
                 d+bound(h-1,t-d//2,max(0,d-1)))
        if t>={11:23,12:27,13:32}.get(h,INF):
            need=max(need,h*(h-1)//2-K(h)+t)
        if h==12:
            for a0,t0,e in [(4,20,50),(4,21,51),(4,22,54),(4,23,56),(5,25,60)]:
                if d>=a0 and t>=t0:need=max(need,e)
        if h==13 and d>=5 and t>=30:need=max(need,70)
        best=min(best,need)
    return best

lines=Path(sys.argv[1]).read_text().splitlines()
def table(start):
    return [[int(v) if v!='--' else INF for v in x.rstrip('\\').split('&')[1:]]
            for x in lines[start-1:start+4]]
shadow=[[bound(h,26+2*i,5) for i in range(5)] for h in range(12,17)]
check(shadow==table(1463),shadow)
# §§40–41. Compute the per-vertex relaxation by filling remaining demand and
# budget from the input prices. Independently combine the *integral* local
# costs across n vertices, omitting the paper's affine minorants altogether.
for n,D,first in [(13,11,1277),(14,11,1277),(15,13,1293),(16,13,1293),(17,17,1319)]:
    P=table(first)
    def score(i,h):
        options=[(a,q,max(P[i][q-5],P[a][q-5])) for a in range(5) for q in range(5,h)]
        options=[t for t in options if t[-1]<INF]
        @lru_cache(None)
        def low(left,budget,need,parity):
            if budget<0 or need>left*(h-1):return INF
            if left==0:return INF if parity else 0
            return min([INF]+[c+low(left-1,budget-a,max(0,need-q),parity^(q%2))
                              for a,q,c in options if a<=budget])
        return low(h,caps[n]-i,2*shadow[h-12][i],0)
    local=[min(score(i,h) for h in range(12,n)) for i in range(5)]
    check(local==table(1493)[n-13],n,local)
    vals=[0]*(caps[n]+1)
    for _ in range(n):
        vals=[min(vals[b-i]+local[i] for i in range(min(4,b)+1))
              for b in range(caps[n]+1)]
    floor=vals[-1]
    ceiling=12*29*D*100
    check(floor>ceiling,n,local,floor,ceiling)
    print(n,"local",local,"100*sum S >=",floor,">",ceiling)
print("PASS")
