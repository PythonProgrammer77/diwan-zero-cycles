"""Independent two-hole checker. Python 3.10+, standard library."""
import json
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path

if not __debug__: raise RuntimeError("Run with assertions enabled.")
stats=Counter()
def neg(x): return tuple(-c for c in x)
def add(*args): return tuple(map(sum,zip(*args)))
def diff(x,y): return tuple(a-b for a,b in zip(x,y))
def ma(x,q,y): return tuple(a+q*b for a,b in zip(x,y))
def axis(d,i):return tuple(int(j==i)for j in range(d))
def bits(f):return [i for i in range(f.bit_length()) if f&(1<<i)]
def piv(x):return next(i for i,t in enumerate(x) if t)
def positive(x):return neg(x) if any(x) and x[piv(x)]<0 else x

# Consequences of homogeneous integral equations, with no division in A.
# Each new row is obtained by sign changes, swaps or adding an integer
# multiple of an existing equation. Reduction subtracts integer multiples.
def basis(rows):
    D={}
    for w in rows:
        while any(w):
            j=piv(w)
            w=positive(w)
            if j not in D:
                D[j]=w
                break
            v=D[j]
            if v[j]>w[j]:v,w=w,v
            D[j]=v
            w=ma(w,-(w[j]//v[j]),v)
    for i in sorted(D,reverse=True):
        for j in sorted(D):
            if j>i and D[i][j]:
                D[i]=ma(D[i],-(D[i][j]//D[j][j]),D[j])
    return tuple(D[i] for i in sorted(D))
def reduction(eqs):
    data=[(piv(x),x) for x in eqs]
    @cache
    def reduce(w):
        for j,v in data:
            if w[j]:w=ma(w,-(w[j]//v[j]),v)
        return w
    return reduce

def single(i,j,f=0):return ((tuple(sorted((i,j))),),f)
@cache
def queries(m):
    result=[]
    def visit(left,edges,avoid):
        if not left:
            if edges:result.append((edges,avoid))
            return
        i=min(left);rest=left-{i}
        visit(rest,edges,avoid)
        visit(rest,edges,avoid|(1<<i))
        for j in sorted(rest):visit(rest-{j},edges+((i,j),),avoid)
    visit(set(range(m)),(),0)
    return tuple(result)

from itertools import chain
import time,sys
beg=time.monotonic()
class State:
    def __init__(self,L,B,E,F,P):
        self.L=tuple(L);self.n=len(L)
        self.B=tuple(B);self.d=len(B[0])
        self.E=tuple(E);self.F=frozenset(F)
        self.P=P
    def extract(self,I):
        p={}
        for M,f in queries(len(I)):
            m=tuple(sorted(tuple(sorted((I[x],I[y])))for x,y in M))
            g=sum(1<<I[x]for x in bits(f))
            p[M,f]=self.P[m,g]
        return State([self.L[i]for i in I],[self.B[i]for i in I],self.E,self.F,p)
    def __str__(self):
        return f'{self.L} {self.B}\n{self.E}\n{self.F}\n'+'\n'.join(str((k,u,v))for k,(u,v)in self.P.items())
def start():
    # Unknown labels at original x,y, two omitted weights 0 and t.
    T=(0,0,1)
    return State((4,4),[axis(3,0),axis(3,1)],[],[T],{single(0,1):([((0,0,0),T)],[])})
@cache
def rules(n,S,I,C):
    T={}
    m=len(I)
    for M,f in queries(m):
        answers=[]
        def join(segments,a,b=-1):
            used=block=sum(1<<I[t]for t in bits(f))
            block&=(1<<n)-1
            ask=[];triv=[]
            for x,y in segments:
                occupied=(1<<x)|(1<<y)
                if occupied&used:return
                used|=occupied
                if x==y:
                    block|=occupied
                    triv.append(x)
                else:ask.append(tuple(sorted((x,y))))
            q=(tuple(sorted(ask)),block&~C)if ask else None
            answers.append((q,a,b,tuple(triv)))
        W=tuple((I[a],I[b])for a,b in M)
        if any(b==n for a,b in W):
            (x,)=tuple(a for a,b in W if b==n)
            rest=tuple(pair for pair in W if pair[1]!=n)
            for i in S:join(rest+((x,i),),i)
        else:
            join(W,-1)
            if I[-1]!=n or not f>>(m-1):
                for x,z in W:
                    rest=tuple(pair for pair in W if pair!=(x,z))
                    for i,j in permutations(S,2):
                        join(rest+((x,i),(z,j)),i,j)
        T[M,f]=answers
    return T

def constraints(E,F,conditions):
    E=basis(E)
    todo=[E];seen=set()
    while todo:
        E=todo.pop()
        if E in seen:continue
        seen.add(E)
        r=reduction(E)
        if any(not any(r(f)) for f in F): continue
        for con in conditions:
            v=set(map(r,con))
            if not any(not any(t)for t in v):
                todo.extend(basis(E+(t,))for t in v)
                break
        else:yield E,r
def extend(s,S,C):
    n=s.n
    L=tuple(l-int(x in S)for x,l in enumerate(s.L))
    I=tuple(i for i,l in enumerate(L)if l)+(n,)
    L=L+(max(L),)
    t=len(S)+len(C)
    d=s.d+t;Z=(0,)*d
    def grow(w):return (0,)*t+w
    h=axis(d,0)
    y={S[0]:Z}
    for i,x in enumerate(S[1:],1):y[x]=axis(d,i)
    B=list(map(grow,s.B))
    for i,x in enumerate(C,len(S)):B[x]=axis(d,i)
    B.append(neg(h))
    E=list(map(grow,s.E));F=list(map(grow,s.F));opts=[]
    for i,j in combinations(S,2):
        u,v=s.P[single(i,j)]
        p=add(h,y[i],y[j])
        opts.extend([add(p,grow(a))for a in pair]for pair in u)
        F.extend(add(p,grow(a))for a in v)
    for G,r in constraints(E,F,opts):
        if max(L)==0:
            yield None;continue
        X={}
        for q,ways in rules(n,S,I,sum(1<<i for i in C)).items():
            U=set();V=set()
            for old,a,b,tr in ways:
                val=Z if a<0 else y[a] if b<0 else add(h,y[a],y[b])
                for x in tr:val=add(val,B[x])
                if old is None:V.add(r(val));continue
                u,v=s.P[old]
                for pair in u:U.add(tuple(sorted(r(add(grow(w),val)) for w in pair)))
                for w in v:V.add(r(add(grow(w),val)))
            X[q]=tuple(sorted(U)),tuple(sorted(V))
        yield State([L[i]for i in I],[r(B[i])for i in I],G,tuple(sorted(set(map(r,F)))),X)

def norm(s,E,F):
    r=reduction(E)
    W=frozenset(min(r(f),r(neg(f)))for f in F)
    if (0,)*s.d in W:return
    P={}
    for q,(u,v)in s.P.items():
        vals=frozenset(map(r,v))
        holes={tuple(sorted({r(x)for x in pair}-vals))for pair in u}
        if () in holes:P[q]=(((),),());continue
        P[q]=tuple(sorted(holes)),tuple(sorted(vals))
    return State(s.L,tuple(map(r,s.B)),E,W,P)

# To fail rank k-1, both holes of every big family must coincide as sets,
# and both have to miss all ordinary values.
def two(s,q,strong=False):
    u,v=s.P[q]
    if not u:return [(s.E,s.F)]
    if min(map(len,u))<2:return []
    if len(u)==1 and not strong:return [(s.E,s.F)]
    a,b=u[0]
    r=reduction(s.E)
    F=set(s.F)|{min(r(diff(a,b)),r(diff(b,a)))}|{min(r(diff(x,y)),r(diff(y,x)))for x in (a,b)for y in v}
    todo=[s.E]
    for i,j in u[1:]:
        if (i,j)==(a,b):continue
        todo=list({basis(E+(diff(a,x),diff(b,y))) for x,y in ((i,j),(j,i)) for E in todo})
    return [(E,F)for E in todo]

def survive(s,depth=0):
    stats['branch']+=1
    if depth>40:print(s);raise RuntimeError()
    todo=None
    for i,j in combinations(range(s.n),2):
        q=single(i,j)
        u,v=s.P[q]
        assert u
        if not all(u):return
        if min(s.L[i],s.L[j])>=3:
            need=two(s,q,True)
            if not need:return
            if not any(E==s.E and F<=s.F for E,F in need):
                todo=need;break
        elif len(u)>1:
            # At least one shared missing value
            x=min(u,key=len)
            intersection=set(x).intersection(*u)
            if intersection:continue
            need=set()
            for w in x:
                for E,r in constraints(s.E,s.F,[[diff(w,h)for h in pair] for pair in u]):
                    need.add(E)
            if not need:return
            if s.E not in need:
                todo=[(E,s.F)for E in need];break
    if todo is None:
        for z in range(s.n):
            if s.L[z]<2:continue
            for a,b in combinations([i for i in range(s.n)if i!=z],2):
                if max(s.L[a],s.L[b])<2:continue
                A=single(a,b,1<<z)
                options=two(s,A)+two(s,single(a,z))+two(s,single(b,z))
                if not any(E==s.E and F<=s.F for E,F in options):
                    todo=options;break
            if todo is not None:break
    if todo is None:
        yield s;return
    for E,F in todo:
        x=norm(s,E,F)
        if x is not None:yield from survive(x,depth+1)
def nexts(s):
    stats[s.L]+=1
    for j in range(s.n,1,-1):
        for S in combinations(range(s.n),j):
            slots=tuple(i for i in S if s.L[i]>1)
            for r in range(len(slots)+1):
                for C in combinations(slots,r):
                    for t in extend(s,S,C):
                        if t is None:
                            yield S,C,None;continue
                        p=norm(t,t.E,t.F)
                        if p:
                            for u in survive(p):yield S,C,u

sys.setrecursionlimit(2000)
def branching(s):
    return tuple(len(s.P[single(i,j)][0][0])for i,j in combinations(range(s.n),2))
def value(s):
    data=[]
    for x in range(s.n):
        v=s.L[x]*1000
        for y in range(s.n):
            if x==y:continue
            u,w=s.P[single(x,y)]
            r=min(map(len,u))
            v-=r*(10**(s.L[y]-1))
        data.append(v)
    return data
def traverse(s,depth=0,route=()):
    global count
    if s is None:return False
    if depth>=20:
        return False
    if s.n>3:
        scores=value(s)
        for i in sorted(range(s.n),key=scores.__getitem__):
            if s.L[i]==max(s.L) and s.L.count(s.L[i])<=2:continue
            sub=s.extract([j for j in range(s.n)if i!=j])
            if traverse(sub,depth,route):return True
    if max(s.L)==1 and s.n<=3:return False
    count+=1
    tag=(tuple(sorted(s.L)),branching(s))
    if count%2500==0:print(count,time.monotonic()-beg,stats.most_common(10),route[-5:],tag,flush=True)
    for S,C,t in nexts(s):
        if not traverse(t,depth+1,route+((tag,S,C),)):return False
    return True
count=0

if __name__=="__main__":
    a,b,t=(axis(3,i)for i in range(3))
    P={q:((((0,0,0),t),),())for q in queries(3)}
    P[single(0,2,1<<1)]=((),(a,))
    P[single(1,2,1<<0)]=((),(b,))
    s=State([3,3,3],[a,b,(0,0,0)],(),(t,a,b,add(a,b),diff(a,t),diff(b,t),diff(add(a,b),t)),P)
    seen=0
    for S,C,t in nexts(s):
        assert traverse(t)
        seen+=1
        if seen%10==0:print(seen,count,time.monotonic()-beg,flush=True)
    print("Verified",seen,count,stats)
