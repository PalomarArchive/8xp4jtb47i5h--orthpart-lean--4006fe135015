"""Exact check (integers only) that a planar point set P (N = 2m points) has no orthogonal k-partition:
no two perpendicular lines cut P into four cyclically consecutive sectors with k, k, m-k, m-k points,
where points ON a cutting line may be assigned to either adjacent sector.
Input: file with lines 'x y' (integers). Usage: verify.py FILE k [--sym]  (--sym: add -p for each p).
Independent of sa.cpp: every direction class of the circle is examined, critical ones included."""
import sys
from functools import cmp_to_key
from itertools import combinations
pts=[tuple(map(int,l.split())) for l in open(sys.argv[1]) if l.strip()]
k=int(sys.argv[2])
if '--sym' in sys.argv: pts=pts+[(-x,-y) for x,y in pts]
N=len(pts); assert N%2==0 and len(set(pts))==N; m=N//2; assert 0<=k<=N//4
def half(d): return 0 if (d[1]>0 or (d[1]==0 and d[0]>0)) else 1
def cmp(a,b):
    ha,hb=half(a),half(b)
    if ha!=hb: return ha-hb
    cr=a[0]*b[1]-a[1]*b[0]
    return -1 if cr>0 else (1 if cr<0 else 0)
D=set()
def addd(x,y):
    from math import gcd
    g=gcd(abs(x),abs(y)); D.add((x//g,y//g))
for (x1,y1),(x2,y2) in combinations(pts,2):
    dx,dy=x2-x1,y2-y1; addd(-dy,dx); addd(dy,-dx)        # a perpendicular to x-y
for x,y in pts: addd(x,y); addd(-x,-y)                    # a parallel to x  (then Ja.x = 0)
dirs=sorted(D,key=cmp_to_key(cmp))
def achievable(a):
    """set of q = |A ∩ B| over all valid choices: A = top 2k in direction a (ties free), B = a side of size m
    of a line perpendicular to b = Ja (ties free), b pointing to B."""
    b=(-a[1],a[0])
    pa=[a[0]*x+a[1]*y for x,y in pts]; pb=[b[0]*x+b[1]*y for x,y in pts]
    sa=sorted(pa,reverse=True); ta=sa[2*k-1] if k>0 else None
    sb=sorted(pb,reverse=True); tb=sb[m-1]
    Afix={i for i in range(N) if k>0 and pa[i]>ta}; Atie=[i for i in range(N) if k>0 and pa[i]==ta]
    Bfix={i for i in range(N) if pb[i]>tb}; Btie=[i for i in range(N) if pb[i]==tb]
    ra=2*k-len(Afix); rb=m-len(Bfix)
    # A's line may sit strictly between values too; choosing 'ties' covers all valid placements
    out=set()
    assert len(Atie)<=12 and len(Btie)<=12
    for ca in combinations(Atie,ra):
        A=Afix|set(ca)
        for cb in combinations(Btie,rb):
            out.add(len(A&(Bfix|set(cb))))
    return out
bad=[]; vals=[]
for i in range(len(dirs)):
    d1=dirs[i]; d2=dirs[(i+1)%len(dirs)]
    mid=(d1[0]+d2[0],d1[1]+d2[1])                     # strictly inside the open arc (arcs < pi)
    assert cmp(d1,d2)!=0
    for a in (d1,mid):
        s=achievable(a); vals.append(min(s))
        if k in s: bad.append(a)
col=any((b[0]-a[0])*(c[1]-a[1])==(b[1]-a[1])*(c[0]-a[0]) for a,b,c in combinations(pts,3)) if N<=200 else None
print(f"N={N} k={k} directions={len(dirs)} q_range=[{min(vals)},{max(vals)}] three_collinear={col} "
      + ("=> NO orthogonal k-partition (counterexample)" if not bad else f"=> partition exists at {len(bad)} directions, e.g. {bad[0]}"))
