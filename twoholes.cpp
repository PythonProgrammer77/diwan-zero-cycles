// Symbolic search for the last two missing path weights, with exact
// integer equations. Requires C++20 and assertions.
#include "engine2.hpp"
#ifdef NDEBUG
#error Compile with assertions enabled
#endif
using U64=uint64_t;
constexpr int H=32;
using A=array<int16_t,H>;
using Rows=vector<A>;
const A Z{};
A axis(int i){assert(i>=0&&i<H);A r{};r[i]=1;return r;}
inline A aff(const A& a,int b,const A& c){
    assert(b>=-32768&&b<=32768);
    A r;
    unsigned check=0;
    for(int i=0;i<H;i++){
        int d=int(a[i])+b*int(c[i]);
        check|=unsigned(d+16384);
        r[i]=int16_t(d);
    }
    assert(check<32768);
    return r;
}
inline A operator-(const A&a,const A&b){return aff(a,-1,b);}
inline A operator+(const A&a,const A&b){return aff(a,1,b);}
int lead(const A& a){
    for(int j=0;j<H;j++)if(a[j])return j;
    return H;
}
int quot(int a,int b){assert(b>0);return a/b-(a%b<0);}
template<class T>void dedup(vector<T>&v){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());}
struct Context{
    vector<pair<int,A>> eq;
    Rows ne;
    A reduce(A v)const{
        for(auto&[p,u]:eq)if(v[p])v=aff(v,-quot(v[p],u[p]),u);
        return v;
    }
    // Add a relation using integer row operations.
    bool impose(A v){
        v=reduce(v);
        int j=0;
        while(v!=Z){
            int p=lead(v);if(v[p]<0)v=Z-v;
            while(j<int(eq.size())&&eq[j].first<p)++j;
            if(j==int(eq.size())||p<eq[j].first){
                eq.insert(eq.begin()+j,{p,v});
                break;
            }
            A& w=eq[j].second;
            if(w[p]>v[p])swap(w,v);
            v=aff(v,-(v[p]/w[p]),w);
        }
        for(int i=int(eq.size())-1;i>=0;i--){
            auto&[p,u]=eq[i];
            for(int h=0;h<i;h++){
                A& b=eq[h].second;
                if(b[p])b=aff(b,-quot(b[p],u[p]),u);
            }
        }
        for(auto& b:ne){
            b=reduce(b);
            if(b==Z)return false;
        }
        dedup(ne);
        return true;
    }
    bool require(A v){
        v=reduce(v);if(v==Z)return false;
        if(find(ne.begin(),ne.end(),v)==ne.end())ne.push_back(v);
        return true;
    }
};
struct Palette{
    // Union of complements of small sets, and individual values.
    vector<Rows> omit;
    Rows singles;
    void unite(const Palette& p,const A& delta){
        for(auto&g:p.omit){
            auto& h=omit.emplace_back();
            for(auto&w:g)h.push_back(w+delta);
        }
        for(auto&w:p.singles)singles.push_back(w+delta);
    }
    void normalize(const Context& c){
        for(auto& x:singles)x=c.reduce(x);
        dedup(singles);
        for(auto&g:omit){
            for(auto& w:g)w=c.reduce(w);
            dedup(g);
            erase_if(g,[&](const A&w){return binary_search(singles.begin(),singles.end(),w);});
        }
        dedup(omit);
    }
};
struct State{
    int n,free;
    vector<int> L;
    Rows B;
    vector<Palette> P;
    Context c;
    int top()const{return *max_element(L.begin(),L.end());}
    const Palette& at(int i,int j)const{return P[menu[n].pairId[i][j]];}
    void normalize(){
        for(auto&b:B)b=c.reduce(b);
        for(auto&p:P)p.normalize(c);
    }
    State drop(int omit)const{
        State t;t.n=n-1;t.free=free;t.c=c;
        V I;
        for(int i=0;i<n;i++)if(i!=omit){
            I.push_back(i);t.B.push_back(B[i]);t.L.push_back(L[i]);
        }
        for(auto& q:menu[t.n].tab){
            M l;int f=0;
            for(auto [x,y]:q.m)l.push_back({I[x],I[y]});
            for(int i=0;i<t.n;i++)if(q.F&bit(i))f|=bit(I[i]);
            t.P.push_back(P[menu[n].store(l,f)]);
        }
        return t;
    }
};
U64 nodes,branches,assignments,projections,won,leaves,deep;
int serial=0;
void counts(){
    cout<<nodes<<" nodes "<<branches<<" branches "<<assignments<<" label choices "<<projections<<" projections "<<won<<" projected wins "<<leaves<<" failed terminal tests "<<deep<<" depth"<<endl;
}
bool search(const State&,int);
bool split(const State&,int,int);

// Test all ways for a given palette to have at least two missing
// values. Returning true discards this test. In the weak version
// we sometimes decline to split even when additional inequalities
// could be used, leaving the search to prove a stronger assertion.
bool two(const State& s,const Palette& p,vector<Context>& cases,bool strong=false){
    if(p.omit.empty())return true;
    for(auto&g:p.omit)if(g.size()<2)return false;
    const auto& u=p.omit[0];assert(u.size()==2);
    if(!strong&&p.omit.size()==1)return true;
    Context t=s.c;
    if(!t.require(u[0]-u[1]))return false;
    for(auto &w:p.singles)for(auto&v:u)if(!t.require(v-w))return false;
    if(p.omit.size()==1&&t.ne.size()==s.c.ne.size())return true;
    vector<Context> work{move(t)};
    for(int j=1;j<int(p.omit.size());j++){
        auto &v=p.omit[j];assert(v.size()==2);
        vector<Context> next;
        for(auto& ctx:work)for(int k=0;k<2;k++){
            Context b=ctx;
            if(b.impose(u[0]-v[k])&&b.impose(u[1]-v[1-k]))next.push_back(move(b));
        }
        work=move(next);
        if(work.empty())return false;
    }
    for(auto& ctx:work)cases.push_back(move(ctx));
    return false;
}
bool allCases(const State& s,int depth,int round,const vector<Context>& cases){
    for(auto& c:cases){
        bool dup=false;
        for(auto& x:cases){
            if(&x==&c)break;
            if(c.eq==x.eq&&c.ne==x.ne){dup=true;break;}
        }
        if(dup)continue;
        State t=s;t.c=c;t.normalize();
        if(!split(t,depth,round+1))return false;
    }
    return true;
}
bool split(const State&s,int depth,int round){
    ++branches;
    if(round>60)return false;
    int n=s.n;
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
        auto& p=s.at(i,j);
        assert(!p.omit.empty());
        auto& first=p.omit[0];
        if(first.empty())return true;
        vector<Context> cases;
        if(min(s.L[i],s.L[j])>=3){
            if(!two(s,p,cases,true))return allCases(s,depth,round,cases);
        }else if(p.omit.size()>1){
            bool shared=false;
            for(auto& w:first){
                bool every=true;
                for(auto& v:p.omit)if(find(v.begin(),v.end(),w)==v.end()){every=false;break;}
                if(every){shared=true;break;}
            }
            if(shared)continue;
            // A missing element must be in every hole list.
            for(auto& w:first){
                vector<Context> work{s.c};
                for(int h=1;h<int(p.omit.size());h++){
                    vector<Context> next;
                    for(auto& c:work)for(auto& v:p.omit[h]){
                        Context b=c;
                        if(b.impose(w-v))next.push_back(move(b));
                    }
                    work=move(next);
                    if(work.empty())break;
                }
                for(auto& c:work)cases.push_back(move(c));
            }
            return allCases(s,depth,round,cases);
        }
    }
    for(int z=0;z<n;z++)if(s.L[z]>=2){
        for(int i=0;i<n;i++)if(i!=z)for(int j=i+1;j<n;j++)if(j!=z&&max(s.L[i],s.L[j])>=2){
            vector<Context> cases;
            auto& p=s.P[menu[n].store({{i,j}},bit(z))];
            if(two(s,p,cases)||two(s,s.at(i,z),cases)||two(s,s.at(j,z),cases))continue;
            return allCases(s,depth,round,cases);
        }
    }
    if(depth==1)++serial;
    return search(s,depth);
}

bool extend(const State& s,int S,int C,int kept,const V& L,int depth){
    ++assignments;
    int n=s.n;int free=s.free;
    if(free<popcount(unsigned(S))+popcount(unsigned(C)))return false;
    A h=axis(--free);
    Rows y(n),Zs=s.B;
    bool first=true;
    V J;
    for(int i=0;i<n;i++)if(S&bit(i)){
        if(!first)y[i]=axis(--free);
        first=false;
        J.push_back(i);
    }
    for(int i=0;i<n;i++)if(C&bit(i))Zs[i]=axis(--free);
    Context initial=s.c;
    vector<Rows> conditions;
    for(int i:J)for(int j:J)if(i<j){
        auto& p=s.at(i,j);
        auto w=h+y[i]+y[j];
        for(auto& v:p.singles)if(!initial.require(v+w))return true;
        for(auto& g:p.omit){
            auto& c=conditions.emplace_back();
            for(auto& v:g)c.push_back(v+w);
        }
    }
    auto build=[&](const Context& c){
        if(!kept){++leaves;return false;} // an unsuccessful search branch
        if(L.size()>N)return false;
        auto& step=get(n,S,kept);
        State t;
        t.n=int(L.size());t.free=free;t.L=L;t.c=c;
        for(int i:step.R)t.B.push_back(Zs[i]);
        t.B.push_back(Z-h);
        for(auto& rules:step.tab){
            auto& p=t.P.emplace_back();
            for(auto [idx,m,v]:rules){
                auto delta=popcount(unsigned(m))==2?h:Z;
                for(int i:J){
                    if(m&bit(i))delta=delta+y[i];
                    if(v&bit(i))delta=delta+Zs[i];
                }
                auto j=menu[n].relax[idx][C];
                p.unite(s.P[j],delta);
            }
        }
        t.normalize();
        return split(t,depth+1,0);
    };
    auto solve=[&](auto&& self,int i,const Context& c)->bool{
        for(;i<int(conditions.size());i++){
            auto& clause=conditions[i];
            if(any_of(clause.begin(),clause.end(),[&](const A& v){return c.reduce(v)==Z;}))continue;
            for(auto& v:clause){
                Context cc=c;
                if(cc.impose(v)&&!self(self,i+1,cc))return false;
            }
            return true;
        }
        return build(c);
    };
    return solve(solve,0,initial);
}
bool search(const State& s,int depth){
    int n=s.n;
    // A cutoff can only make the search fail. There is no memoization.
    if(depth>=18)return false;
    int top=s.top();
    if(top==1&&n<=3)return false;
    deep=max(deep,U64(depth));
    if(n>3){
        vector<pair<int,int>> scores;
        for(int i=0;i<n;i++){
            if(s.L[i]==top&&count(s.L.begin(),s.L.end(),top)==2)continue;
            int v=1000*s.L[i];
            for(int j=0;j<n;j++)if(j!=i){
                int r=2;
                for(auto&g:s.at(i,j).omit)r=min(r,int(g.size()));
                v-=r*(s.L[j]==1?1:s.L[j]==2?10:100);
            }
            scores.push_back({v,i});
        }
        sort(scores.begin(),scores.end());
        for(auto [v,i]:scores){
            ++projections;
            if(search(s.drop(i),depth)){++won;return true;}
        }
    }
    assert(top>=1&&count(s.L.begin(),s.L.end(),top)>=2);
    ++nodes;
    for(int size=n;size>=2;--size)for(int S=1;S<bit(n);S++)if(popcount(unsigned(S))==size){
        int kept=0,h=0;V L;
        for(int j=0;j<n;j++){
            int a=s.L[j]-int(bool(S&bit(j)));
            if(a>0){L.push_back(a);kept|=bit(j);h=max(h,a);}
        }
        L.push_back(h);
        int slots=kept&S;
        for(int C=0;C<=slots;C++)if((C&~slots)==0)
            if(!extend(s,S,C,kept,L,depth))return false;
    }
    return true;
}
int main(){
    setup();
    // Start with a normalized triple. Use t != 0 and
    // alpha, beta, alpha+beta outside {0,t}.
    A a=axis(H-3),b=axis(H-2),t=axis(H-1);
    State s;s.n=3;s.L={3,3,3};s.B={a,b,Z};s.free=H-3;
    s.c.ne={t,a,b,a+b,a-t,b-t,a+b-t};
    for(auto& q:menu[3].tab){
        auto& p=s.P.emplace_back();
        if(q.m.empty())p.singles.push_back(Z);
        else if(q.F==1)p.singles.push_back(b);
        else if(q.F==2)p.singles.push_back(a);
        else p.omit.push_back({Z,t});
    }
    bool ok=search(s,0);
    counts();
    cout<<(ok?"VERIFIED":"INCONCLUSIVE")<<" with "<<serial<<" first-level branches"<<endl;
    return !ok;
}
