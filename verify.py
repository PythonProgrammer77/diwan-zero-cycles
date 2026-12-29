from functools import cache
from itertools import combinations,product,permutations
from collections import deque,Counter
K=3
FULL=(1<<K)-1
Z=range(K)
def edge(x,y):return (x,y) if x<=y else (y,x)
@cache
def table(n):
    D={}
    V=range(n)
    for size in range(n//2+1):
        for points in combinations(V,2*size):
            def rec(P,M):
                if not P:
                    left=set(V)-set(points)
                    for F in range(1<<n):
                        if all(x in left for x in V if F>>x&1):
                            D[tuple(sorted(M)),F]=len(D)
                    return
                for y in P[1:]:
                    rec(tuple(x for x in P[1:] if x!=y),M+[edge(P[0],y)])
            rec(points,[])
    return D
def query(n,M,F):
    used=F
    m=[]
    for x,y in M:
        flag=(1<<x)|(1<<y)
        if used&flag:return -1
        used|=flag
        if x==y:F|=flag
        else:m.append(edge(x,y))
    return table(n)[tuple(sorted(m)),F]
def split(n,S,R,M,F):
    # Retain R in that order and append n.
    V=R+(n,)
    W=[(V[x],V[y]) for x,y in M]
    avoid=sum(1<<x for a,x in enumerate(V) if F>>a&1)
    out=[]
    def add(M,A):
        q=query(n,M,avoid&((1<<n)-1))
        if q>=0:out.append((q,A))
    for x,y in W:
        if y==n:
            rest=[p for p in W if p!=(x,y)]
            for a in S:add(rest+[(x,a)],(a,))
            return out
    add(W,())
    if avoid>>n&1:return out
    for x,y in W:
        rest=[p for p in W if p!=(x,y)]
        for a,b in permutations(S,2):
            add(rest+[(x,a),(y,b)],(a,b))
    return out
@cache
def rules(n,S,R):
    return [split(n,S,R,M,F) for M,F in table(len(R)+1)]
@cache
def pair(n,i,j):return query(n,[(i,j)],0)
@cache
def pairs(n):return [pair(n,i,j) for i,j in combinations(range(n),2)]
@cache
def options(n,S,R):
    allrules=rules(n,S,R)
    O=[]
    for e in product(Z,repeat=len(S)):
        E=dict(zip(S,e))
        ban=[(pair(n,i,j),1<<((-E[i]-E[j])%K)) for i,j in combinations(S,2)]
        trans=[[(q,sum(E[x] for x in A)%K)for q,A in op]for op in allrules]
        O.append((e,ban,trans))
    return O
def shift(x,r):
    return ((x<<r)|(x>>(K-r)))&FULL
shifts=[[shift(x,r)for r in Z] for x in range(FULL+1)]
def change(P,r):
    a=0
    for i,s in r:
        a|=shifts[P[i]][s]
    return a
@cache
def forwards(L):
    n=len(L)
    forwd=[]
    for size in range(n,0,-1):
        for S in combinations(range(n),size):
            # Permit singleton extensions, retaining old score as an upper bound.
            if len(S)==1:
                R=tuple(i for i in range(n)if i not in S)
                L2=tuple(L[i] for i in R)+(L[S[0]],)
            else:
                H=tuple(v+(i in S) for i,v in enumerate(L))
                R=tuple(i for i in range(n) if H[i]<=K)
                L2=tuple(H[i] for i in R)+(min(H),)
            forwd.append((S,R,L2,options(n,S,R)))
    return forwd
@cache
def permute(L):
    n=len(L)
    out=[]
    for V in permutations(range(n)):
        if tuple(L[i] for i in V)!=tuple(sorted(L)):continue
        T=[query(n,[(V[x],V[y])for x,y in M],sum(1<<V[i] for i in range(n) if F>>i&1))
             for M,F in table(n)]
        out.append((V,T))
    return out
def canonical(L,P):
    choices=permute(L)
    def get(V,T):return bytes(P[i] for i in T)
    V,T=min(choices,key=lambda p:get(*p))
    return tuple(sorted(L)),get(V,T),V
def run():
    init=((0,),bytes([1,1]))
    Q=deque([init])
    seen={init:None}
    counts=Counter()
    edges=0
    total=0
    while Q:
        L,P=Q.popleft()
        counts[L]+=1
        assert len(L)<=5
        assert len(L)==1 or L[0]==L[1]
        for S,R,L2,Ops in forwards(L):
            if len(L)==1:
                R=(0,);L2=(1,1);Ops=options(1,S,R)
            for e,ban,T in Ops:
                total+=1
                if any(P[i]&b for i,b in ban):continue
                edges+=1
                if L2[-1]>K:
                    steps=[(S,e,R,L2,())]
                    h=(L,P)
                    while seen[h] is not None:
                        h,step=seen[h]
                        steps.append(step)
                    print('FAIL',len(seen))
                    print(*reversed(steps),sep='\n')
                    raise SystemExit(1)
                if any(change(P,T[i])==FULL for i in pairs(len(L2))):continue
                P2=bytes(change(P,t) for t in T)
                L3,P3,V=canonical(L2,P2)
                if (L3,P3) not in seen:
                    Q.append((L3,P3))
                    seen[L3,P3]=(L,P),(S,e,R,L2,V)
    for levels,count in sorted(counts.items()):
        print(''.join(map(str,levels)),count)
    print('States',len(seen),'moves',total,'without immediate zero',edges)
if __name__=='__main__':run()
