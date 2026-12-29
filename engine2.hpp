#include <bits/stdc++.h>
using namespace std;
#ifndef K
#define K 4
#endif
#ifndef D
#define D 5
#endif
#ifndef TWO
#define TWO 0
#endif
constexpr int FULL=(1<<K)-1,N=8;
inline int add(int a,int b){return TWO?(a^b):(a+b)%K;}
inline int neg(int a){return TWO?a:(K-a)%K;}
inline int minusSum(int x,int y,int z){return neg(add(x,add(y,z)));}
using V=vector<int>;
using M=vector<pair<int,int>>;
struct Query{
    M m; int F;
    auto operator<=>(const Query&)const=default;
};
int shiftBy[FULL+1][K];
int sizeP[FULL+1],best[FULL+1],keepers[FULL+1];
int bit(int x){return 1<<x;}
struct Menu{
    map<Query,int> idx;
    vector<Query> tab;
    int pairId[N][N],ep[8000];
    vector<array<int,1<<N>> relax;
    int store(M pairs,int forb){
        if(pairs.empty())return 0;
        sort(pairs.begin(),pairs.end());
        return idx.at({pairs,forb});
    }
    void gen(int n,int i,int taken,Query q){
        if(i==n){tab.push_back(q);return;}
        gen(n,i+1,taken,q);
        if(bit(i)&taken)return;
        Query f=q;f.F|=bit(i);gen(n,i+1,taken,f);
        for(int j=i+1;j<n;j++)if(!(bit(j)&taken)){
            f=q;f.m.push_back({i,j});gen(n,i+1,taken|bit(j),f);
        }
    }
    void init(int n){
        gen(n,0,0,{{},0});
        erase_if(tab,[](auto q){return q.m.empty()&&q.F!=0;});
        sort(tab.begin(),tab.end(),[](auto&a,auto&b){
            return tuple(a.m.size(),__builtin_popcount(a.F),a.m,a.F)<
                   tuple(b.m.size(),__builtin_popcount(b.F),b.m,b.F);});
        assert(tab.size()<8000);
        for(int i=0;i<(int)tab.size();i++){
            auto q=tab[i];idx[q]=i;
            for(auto [x,y]:q.m)ep[i]|=bit(x)|bit(y);
            if(q.m.size()==1&&!q.F){
                auto[x,y]=q.m[0];pairId[x][y]=pairId[y][x]=i;
            }
        }
    }
    void relax_init(){
        relax.resize(tab.size());
        for(int i=0;i<(int)tab.size();i++){
            auto &q=tab[i];
            for(int l=0;l<(1<<N);l++)relax[i][l]=store(q.m,q.F&~l);
        }
    }
} menu[N+1];
struct Term{
    int id,edge,triv;
};
struct Step{
    V S,R,W;
    int n,m,mask;
    vector<vector<Term>> tab;
    void init(int n0,int mask0,int kept){
        n=n0;mask=mask0;
        for(int i=0;i<n;i++){
            if(mask&bit(i))S.push_back(i);
            if(kept&bit(i))R.push_back(i);
            if(mask&kept&bit(i))W.push_back(i);
        }
        R.push_back(n);
        m=R.size();
        for(auto&q:menu[m].tab){
            auto &r=tab.emplace_back();
            M c;
            for(auto [x,y]:q.m)c.push_back({R[x],R[y]});
            int avoid=0;
            for(int i=0;i<m;i++)if(q.F&bit(i))avoid|=bit(R[i]);
            auto put=[&](int skip,int a,int b,int e){
                int use=avoid&((1<<n)-1),f=use,t=0;
                M p;
                auto attempt=[&](int x,int y){
                    if((bit(x)|bit(y))&use)return false;
                    use|=bit(x)|bit(y);
                    if(x==y)t|=bit(x),f|=bit(x);
                    else p.push_back(minmax(x,y));
                    return true;
                };
                for(int j=0;j<int(c.size());j++)if(j!=skip){
                    if(!attempt(c[j].first,c[j].second))return;
                }
                if(skip>=0){
                    if(!attempt(c[skip].first,a))return;
                    if(b>=0&&!attempt(c[skip].second,b))return;
                }
                r.push_back({menu[n].store(p,f),e,t});
            };
            for(int i=0;i<(int)c.size();i++)if(c[i].second==n)swap(c[i],c.back());
            if(!c.empty()&&c.back().second==n){
                for(int a:S)put(c.size()-1,a,-1,bit(a));
                continue;
            }
            put(-1,0,0,0);
            if(!(avoid&bit(n)))for(int j=0;j<int(c.size());j++)
                for(int a:S)for(int b:S)if(a!=b)put(j,a,b,bit(a)|bit(b));
        }
        R.pop_back();
    }
};
map<tuple<int,int,int>,Step> steps;
Step& get(int n,int mask,int kept){
    auto& r=steps[{n,mask,kept}];
    if(r.S.empty())r.init(n,mask,kept);
    return r;
}
void setup(){
    for(int i=1;i<=N;i++)menu[i].init(i),menu[i].relax_init();
    for(int i=0;i<=FULL;i++){
        sizeP[i]=__builtin_popcount(i);
        best[i]=FULL;
        for(int a=0;a<K;a++){
            int r=0;
            for(int j=0;j<K;j++)if(i&bit(j))r|=bit(add(j,a));
            shiftBy[i][a]=r;
            if(r<best[i])best[i]=r,keepers[i]=0;
            if(best[i]==r)keepers[i]|=bit(a);
        }
    }
}
string show(const string&s){
    string t;
    for(unsigned char c:s)t+=c<16?"0123456789abcdef"[c]:'?';
    return t;
}
