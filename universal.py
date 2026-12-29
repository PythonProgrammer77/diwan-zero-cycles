"""Check the all-orders 2k-2 certificate. Python 3.10+, standard library."""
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

class State:
    def __init__(self,L,B,E,F,P):
        self.L=tuple(L);self.n=len(L)
        self.B=tuple(map(tuple,B))
        self.d=len(self.B[0])
        self.E=tuple(map(tuple,E));self.F=tuple(map(tuple,F))
        self.P={q:frozenset(map(tuple,p))for q,p in P.items()}
        assert len(self.B)==self.n
        assert set(self.P)==set(queries(self.n))
        for v in (*self.B,*self.E,*self.F,*(v for p in self.P.values() for v in p)):
            assert len(v)==self.d and all(type(x)==int for x in v)
    def extract(self,I):
        p={}
        for M,f in queries(len(I)):
            m=tuple(sorted(tuple(sorted((I[x],I[y])))for x,y in M))
            g=sum(1<<I[x]for x in bits(f))
            p[M,f]=self.P[m,g]
        return State([self.L[i]for i in I],[self.B[i]for i in I],self.E,self.F,p)
def read(line):
    L,B,E,F,qs=json.loads(line)
    assert 3<=len(L)<=4 and all(x in (2,3) for x in L)
    assert L.count(min(L))>=2
    P={(tuple(map(tuple,M)),f):p for M,f,p in qs}
    return State(L,B,E,F,P)
models=[read(x)for x in Path(__file__).with_name('models.jsonl').read_text().splitlines()]
def check_first():
    s=models[0]
    assert s.L==(2,2,2) and s.B==tuple(axis(3,i) for i in range(3))
    assert not s.E and s.F==((1,1,1),)
    for i,j in combinations(range(3),2):
        k=3-i-j
        assert s.P[single(i,j)]=={(0,0,0),neg(s.B[k])}
        assert s.P[single(i,j,1<<k)]=={(0,0,0)}

# The next vertex is numbered n. Its label is -h. Write e_i=y_i+h
# on new edges. A switch at the new vertex arranges y_min(S)=0.
def extend(s,S,C):
    n=s.n
    x0=min(S)
    t=len(S)+len(C)
    d=s.d+t
    Z=(0,)*d
    def embed(v):return (0,)*t+v
    h=axis(d,0)
    y={x0:Z}
    for i,x in enumerate(sorted(S-{x0}),1):y[x]=axis(d,i)
    label=list(map(embed,s.B))
    for i,x in enumerate(sorted(C),len(S)):label[x]=axis(d,i)
    L=[l+int(x in S)for x,l in enumerate(s.L)]
    L.append(min(L))
    forbidden=list(map(embed,s.F))
    for i,j in combinations(sorted(S),2):
        for w in s.P[single(i,j)]:forbidden.append(add(embed(w),y[i],y[j],h))
    relax=sum(1<<x for x in C)
    sets={}
    for M,f in queries(n+1):
        answers=set()
        def join(segments,shift):
            used=f;block=f&((1<<n)-1)
            ask=[]
            for a,b in segments:
                occupied=(1<<a)|(1<<b)
                if occupied&used:return
                used|=occupied
                if a==b:
                    block|=occupied
                    shift=add(shift,label[a])
                else:ask.append(tuple(sorted((a,b))))
            if ask:
                q=tuple(sorted(ask)),block&~relax
                for w in s.P[q]:answers.add(add(embed(w),shift))
            else:answers.add(shift)
        if any(b==n for a,b in M):
            (x,)=tuple(a for a,b in M if b==n)
            rest=tuple(pair for pair in M if pair[1]!=n)
            for i in S:join(rest+((x,i),),y[i])
        else:
            join(M,Z)
            if not f>>n:
                for x,z in M:
                    rest=tuple(pair for pair in M if pair!=(x,z))
                    for i,j in permutations(S,2):
                        join(rest+((x,i),(z,j)),add(h,y[i],y[j]))
        sets[M,f]=answers
    return State(L,label+[neg(h)],tuple(map(embed,s.E)),forbidden,sets)

# Use either a pair with enough weights or three translated families.
# If r symbolic values might coincide, every pairwise equality must be
# checked. We may only conclude the certificate on the distinct branch.
def exits(s,red):
    candidates=[]
    for i,j in combinations(range(s.n),2):
        r=3 if max(s.L[i],s.L[j])<=3 else 4
        p=s.P[single(i,j)]
        if len(p)>=r:candidates.append((r,len(p),i,j))
    for r,_,i,j in sorted(candidates):
        u=sorted(set(map(red,s.P[single(i,j)])))
        if len(u)>=r:return u[:r],'pair'
    for z in range(s.n):
        for i,j in combinations([u for u in range(s.n)if u!=z],2):
            # All levels at most four, hence valid for the rank-three rule.
            A=sorted(set(map(red,s.P[single(i,j,1<<z)])))
            if len(A)<3:continue
            B=set(map(red,s.P[single(i,z)]))
            C=set(map(red,s.P[single(j,z)]))
            for p in combinations(A,3):
                def fits(X):
                    return any(all(red(add(x,diff(w,p[0]))) in X for w in p) for x in X)
                if fits(B) and fits(C):return p,'triple'
    return None,None

# Terminal changes of coordinates. Put the first B-label and one
# chosen path value to each other terminal equal to zero.
def forms(s,red):
    sets=[sorted(s.P[single(0,j)])for j in range(1,s.n)]
    for picks in product(*sets):
        v=(s.B[0],)+picks
        b=[diff(s.B[0],x)for x in v]
        a=neg(s.B[0])
        labels=tuple(red(add(w,a,u,u))for w,u in zip(s.B,b))
        sets={}
        for (M,F),T in s.P.items():
            change=(0,)*s.d
            for i,j in M:change=add(change,a,b[i],b[j])
            sets[M,F]=frozenset(red(add(w,change)) for w in T)
        yield labels,sets

def fits_model(m,s,red):
    if m.n>s.n:return False
    orders=[p for p in permutations(range(s.n),m.n)
            if all(s.L[x]<=m.L[i] for i,x in enumerate(p))]
    if not orders:return False
    nz=set(s.F)|{red(neg(w)) for w in s.F}
    O=(0,)*s.d
    values={O}|nz
    for b,p in forms(s,red):
        values.update(b)
        for W in p.values():values.update(W)
    values.update(red(neg(w))for w in list(values))
    B,P=next(forms(m,lambda x:x))
    candidates=None
    for images in product(sorted(values),repeat=m.d):
        @cache
        def put(v):
            a=O
            for j,u in zip(v,images):
                if j:a=ma(a,j,u)
            return red(a)
        if any(put(e)!=O for e in m.E):continue
        if any(put(f)not in nz for f in m.F):continue
        if candidates is None:
            candidates=[t for order in orders for t in forms(s.extract(order),red)]
        labels=tuple(map(put,B))
        request={q:frozenset(map(put,w)) for q,w in P.items() if w}
        for actual,sets in candidates:
            if any(not w<=sets[q]for q,w in request.items()):continue
            mismatch=sum(1<<i for i in range(m.n)if labels[i]!=actual[i])
            # Treat a mismatching terminal as exceptional only if all
            # requested paths can avoid it when it is not an endpoint.
            for (M,F),W in request.items():
                occ=sum((1<<i)+(1<<j) for i,j in M)
                if not W<=sets[M,F|(mismatch&~occ)]:break
            else:return True
    return False

visited=set()
def return_test(s,E,red):
    keep=tuple(sorted([x for x in range(s.n) if s.L[x]<=3],key=lambda x:-s.L[x]))
    u=s.extract(keep)
    # Already reduced vectors vanish in the columns removed below.
    # Omit a pivot of 1, since it vanishes after reduction.
    hidden={piv(x) for x in E if x[piv(x)]==1}
    def short(v):
        assert all(v[i]==0 for i in hidden)
        return tuple(x for j,x in enumerate(v) if j not in hidden)
    def small(v):return short(red(v))
    R=tuple(short(x)for x in E if x[piv(x)]!=1)
    T=State(u.L,tuple(map(small,u.B)),R,tuple(sorted(set(map(small,u.F)))),
            {q:tuple(map(small,w))for q,w in u.P.items()})
    tag=T.L,T.B,T.E,T.F,tuple(T.P.items())
    if tag in visited:return
    r=reduction(R)
    for m in models[1:]:
        if fits_model(m,T,r):
            visited.add(tag)
            return
    print('No return',T.L,T.B,T.E,T.F,T.P,flush=True)
    raise AssertionError

def check(s):
    seen=set()
    assert max(s.L)<=4
    def visit(E):
        if E in seen:return
        red=reduction(E)
        if any(not any(red(f))for f in s.F):
            seen.add(E)
            stats['contradiction']+=1
            return
        xs,kind=exits(s,red)
        if not xs:
            stats['return']+=1
            return_test(s,E,red)
            seen.add(E)
            return
        stats[kind]+=1
        # The distinct case is covered by the indicated lemma.
        # Recurse for every possible equality among the chosen weights.
        for a,b in combinations(xs,2):
            child=basis(E+(diff(a,b),))
            assert child!=E
            visit(child)
        seen.add(E)
    visit(basis(s.E))

if __name__=='__main__':
    check_first()
    for i,s in enumerate(models):
        for mask in range(1<<s.n):
            S=set(bits(mask))
            if len(S)<2:continue
            for y in range(1<<s.n):
                if y&~mask:continue
                stats['extensions']+=1
                check(extend(s,S,set(bits(y))))

    print('Verified records',len(models))
    print('Extensions',stats['extensions'])
    print('Pair branches',stats['pair'])
    print('Three-terminal branches',stats['triple'])
    print('Contradictions',stats['contradiction'])
    print('Returns',stats['return'])
    print('Distinct projected records checked',len(visited))
