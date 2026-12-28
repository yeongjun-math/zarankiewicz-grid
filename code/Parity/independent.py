"""Direct independent check of the nineteen upper-gap eliminations."""
from fractions import Fraction as F
from pathlib import Path
from itertools import product
from functools import cache
def solve(mtx,b):
    rows=[list(map(F,r))+[x] for r,x in zip(mtx,b)]
    for i,z in enumerate(rows):
        t=z[i]
        rows[i]=[x/t for x in z]
        for j,row in enumerate(rows):
            if j!=i:
                rows[j]=[x-row[i]*y for x,y in zip(row,rows[i])]
    return [row[-1] for row in rows]
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def run(b,m):
    ext=[[23,b-1],[b-1,23]]
    R=[[F(2,22+b)+(6 if i==j==m else int(i==j or i==m or j==m))
        for j in range(m+1)] for i in range(m+1)]
    # Build each two-stage Schur complement directly, using rational solves.
    full={}
    data={}
    for x,y,p in product(range(6),range(6),range(m+1)):
        if (x==y==0 and p!=1) or x+y+p>m+5:continue
        ell=[1]*p+[0]*(m-p)
        e=[x-1,y-1]
        h=[u-F(x+y-2,22+b) for u in ell+[1]]
        a,c=solve(ext,e),solve(R,h)
        q=1+dot(e,a)-dot(h,c)
        if q<0 or (m==7 and q):continue
        t=x,y,p
        data[t]=e,h,a,c,q
        full[t]={j for j in range(min(x,y,b)+1) if not j or x+y+p>=23+2*b-4*m}
    lower,upper={},{}
    for i,(e,h,a,c,q) in data.items():
        for j,(f,g,d,t,r) in data.items():
            gamma=dot(e,d)-dot(h,t)+min(i[2],j[2])
            valid=[n for n in range(min(i[0]+i[2],j[0]+j[2])) if (gamma-n)**2<=q*r]
            lower[i,j]=min(valid,default=100)
            upper[i,j]=max(valid,default=-1)
    for t in range(12):
        td=sorted([(x,y,p) for (x,y,p),vals in full.items() if any(k<x for k in vals)])
        jmin={a:min(k for k in full[a] if k<a[0]) for a in td}
        jmax={a:max(k for k in full[a] if k<a[0]) for a in td}
        # Enumerate unordered multisets by memoized sums, allowing repeats.
        @cache
        def ways(size,x,y,p,minidx):
            if size==0:return ((),) if x==y==p==0 else ()
            if x>size*5 or y>size*5 or p>size*m:return ()
            opts=[]
            for idx in range(minidx,len(td)):
                i,j,k=td[idx]
                if size*i>x:break
                if j>y or k>p:continue
                for u in ways(size-1,x-i,y-j,p-k,idx):
                    opts.append((td[idx],)+u)
            return opts
        seen=set()
        test=ok=0
        for items in ways(7,29,5+b,2*m,0):
            low=sum(jmin[i] for i in items)
            high=sum(jmax[i] for i in items)
            if not low<=2*b<=high:continue
            test+=1
            for i in items:
                target=i[0]+i[2]-1
                if sum(lower[i,j] for j in items)-lower[i,i]>target:break
                if sum(upper[i,j] for j in items)-upper[i,i]<target:break
            else:
                ok+=1
                seen.update((i,k) for i in items for k in full[i]
                    if k<i[0] and low-jmin[i]+k<=2*b<=high-jmax[i]+k)
        # Complete four-component sums at a point on neither forced transversal.
        reached={(0,0,0,0)}
        for _ in range(5):
            reached={(x+i,y+j,p+k,c+l) for x,y,p,c in reached for (i,j,k),labels in full.items()
                  for l in labels if x+i<=5 and y+j<=5 and p+k<=m and c+l<=b}
        new={}
        for u,labels in full.items():
            x,y,p=u
            vs={j for j in labels if (x==j or (u,j) in seen) and
                (y==j or ((y,x,p),j) in seen) and
                any((5-x,5-y,m-p,l) in reached for l in range(b-j+1))}
            if vs:new[u]=vs
        peak=max((p for x,y,p in new),default=-1)
        if not ok or peak<=1:
            return b,m,len(data),t+1,sum(map(len,new.values())),test,ok,peak
        if full==new: raise RuntimeError("deletion stalled")
        full=new
        ways.cache_clear()
    raise ValueError
if __name__ == "__main__":
    found = [run(b,m) for b,m in product(range(6),range(3,8)) if b == 0 or 18+2*b <= 5*m]
    record = Path(__file__).resolve().parents[2] / "certificates" / "Parity" / "counts.txt"
    expected = [tuple(map(int, row.split())) for row in record.read_text().splitlines()]
    if expected != found or any(t[6] and t[7] > 1 for t in found):
        raise ValueError("incorrect count or unresolved profile")
    print("All 19 local exhaustion records agree.")
