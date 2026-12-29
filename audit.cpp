// Standalone certificate checker. Requires C++20 and enabled assertions.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <unordered_set>
#include <unordered_map>
#include <vector>
#ifdef NDEBUG
#error This checker requires assertions
#endif
using namespace std;
using Mask=unsigned;
using U=unsigned long long;
using Vec=vector<int>;
using Matching=vector<pair<int,int>>;
constexpr int cap=7;
constexpr int lim=32;
int k,d,all;
bool xorMode;
int plusG(int a,int b){return xorMode?a^b:(a+b)%k;}
int invG(int a){return xorMode?a:(k-a)%k;}
int trans[lim][5];
int smallest[lim];
constexpr Mask one(int i){return Mask(1)<<i;}
int card(Mask i){return popcount(i);}
int popfirst(Mask&f){int x=countr_zero(f);f&=f-1;return x;}
struct Query{
    Matching paths;
    Mask avoid;
    bool operator<(const Query&r)const{
        if(paths.size()!=r.paths.size())return paths.size()<r.paths.size();
        if(card(avoid)!=card(r.avoid))return card(avoid)<card(r.avoid);
        if(paths!=r.paths)return paths<r.paths;
        return avoid<r.avoid;
    }
};
U code(int i,int j){return (U(j+1)<<(4*i))|(U(i+1)<<(4*j));}
U reserved(Mask f){
    U h=0;
    while(f)h|=U(15)<<(4*popfirst(f));
    return h;
}
struct Index {
    vector<Query> qs;
    unordered_map<U,int> id;
    int singleton[cap][cap];
    void init(int n){
        auto visit=[&](auto &&visit,Mask S,Matching M,Mask F)->void{
            if(!S){
                if(!M.empty()||!F)qs.push_back({M,F});
                return;
            }
            int x=popfirst(S);
            visit(visit,S,M,F);
            visit(visit,S,M,F|one(x));
            Mask H=S;
            while(H){
                int y=popfirst(H);
                M.emplace_back(x,y);
                visit(visit,S^one(y),M,F);
                M.pop_back();
            }
        };
        visit(visit,one(n)-1,{},0);
        sort(qs.begin(),qs.end());
        for(int j=0;j<int(qs.size());j++){
            auto&q=qs[j];
            U z=reserved(q.avoid);
            for(auto [a,b]:q.paths)z|=code(a,b);
            assert(id.emplace(z,j).second);
        }
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j)singleton[i][j]=id.at(code(i,j));
    }
} ix[cap+1];
struct Data{
    int n;
    int L[cap],B[cap];
    Vec R;
    int paths(int i,int j)const{return R[ix[n].singleton[i][j]];}
};
int input(int j,istream&in){
    int u;assert(in>>u);assert(u>=0&&u<=j);return u;
}
Data readRecord(string line){
    istringstream in(line);
    Data s{};
    s.n=input(cap-1,in);
    assert(s.n>=2);
    for(int i=0;i<s.n;i++){
        s.L[i]=input(d-1,in);
        assert(s.L[i]>=1);
    }
    assert(count(s.L,s.L+s.n,*min_element(s.L,s.L+s.n))>=2);
    for(int i=0;i<s.n;i++)s.B[i]=input(k-1,in);
    s.R.resize(ix[s.n].qs.size());
    for(int &mask:s.R)mask=input(all,in);
    string extra;assert(!(in>>extra));
    assert(s.R[0]==1);
    for(int i=0;i<s.n;i++)for(int j=0;j<i;j++){
        int x=s.paths(i,j);
        assert(x&&x!=all);
    }
    return s;
}
// Store all permutations. Fix the first vertex label at zero and
// translate all pair sets incident to that vertex to their least masks.
unordered_set<string> targets[cap+1];
bool transform(const Data&s,const int*p,int m,bool install,bool raise=false){
    auto &T=targets[m];
    if(!install&&T.empty())return false;
    int a=invG(s.B[p[0]]);
    int b[cap]={};
    auto foreach=[&](auto&&self,int r)->bool{
        if(r<m){
            int query=s.paths(p[0],p[r]);
            for(int t=0;t<k;t++)if(trans[query][plusG(a,t)]==smallest[query]){
                b[r]=t;
                if(!install)return self(self,r+1);
                self(self,r+1);
            }
            return false;
        }
        string key;
        for(int j=0;j<m;j++)key+=char(raise?d-3:s.L[p[j]]);
        for(int j=0;j<m;j++)key+=char(plusG(s.B[p[j]],plusG(a,plusG(b[j],b[j]))));
        for(auto&q:ix[m].qs){
            Mask f=q.avoid;
            U ask=0;
            while(f)ask|=reserved(one(p[popfirst(f)]));
            int h=0;
            for(auto [i,j]:q.paths){
                ask|=code(p[i],p[j]);
                h=plusG(h,plusG(a,plusG(b[i],b[j])));
            }
            int v=q.paths.empty()?1:s.R[ix[s.n].id.at(ask)];
            key+=char(trans[v][h]);
        }
        if(install)T.insert(key);
        else return T.contains(key);
        return false;
    };
    return foreach(foreach,1);
}
void install(const Data&s){
    Vec p(s.n);iota(p.begin(),p.end(),0);
    for(int factor=1;factor<(k==5?k:2);factor++){
        Data x=s;
        for(int j=0;j<s.n;j++)x.B[j]=(s.B[j]*factor)%k;
        for(int &v:x.R){
            Mask f=v;v=0;
            while(f)v|=one(popfirst(f)*factor%k);
        }
        do{transform(x,p.data(),s.n,true);}while(next_permutation(p.begin(),p.end()));
    }
}
bool covered(const Data&s){
    int t[cap];
    for(int j=0;j<s.n;j++)for(int i=0;i<j;i++)if(s.L[i]<=d-3&&s.L[j]<=d-3&&card(s.paths(i,j))>=k-1){
        t[0]=i;t[1]=j;
        if(transform(s,t,2,false,true))return true;
    }
    for(int m=2;m<=s.n;m++)if(!targets[m].empty())
      for(Mask H=1;H<one(s.n);H++)if(card(H)==m){
        int l=d,c=0,r=0;
        Mask h=H;
        while(h){
            int j=popfirst(h);t[r++]=j;
            if(s.L[j]<l)l=s.L[j],c=0;
            if(l==s.L[j])++c;
        }
        if(c>=2&&transform(s,t,m,false))return true;
      }
    return false;
}
struct Move {
    const Data &s;
    Data out{};
    int newWeight=0;
    int e[cap]={},z[cap]={},mapOld[cap]={};
    Mask touch=0,changed=0;
    // Expand a query by specifying which path contains the new vertex
    // and its one or two neighbors there. No witness uses it twice.
    int evaluate(const Query&q)const{
        int ans=0,v=out.n-1;
        Mask f=q.avoid&~one(v),avoid=0;
        while(f)avoid|=one(mapOld[popfirst(f)]);
        auto run=[&](int chosen,int left,int right){
            U ask=0;int weight=chosen<0?0:newWeight;
            Mask used=avoid,block=avoid;
            auto segment=[&](int a,int b)->bool{
                assert(0<=a&&a<s.n&&0<=b&&b<s.n);
                Mask req=one(a)|one(b);
                if(req&used)return false;
                used|=req;
                if(a==b){
                    block|=req;
                    weight=plusG(weight,z[a]);
                }else ask|=code(a,b);
                return true;
            };
            for(int i=0;i<int(q.paths.size());i++){
                auto [a,b]=q.paths[i];
                if(i!=chosen){
                    if(b==v||!segment(mapOld[a],mapOld[b]))return;
                }else{
                    assert(0<=left&&left<s.n);
                    weight=plusG(weight,e[left]);
                    if(!segment(mapOld[a],left))return;
                    if(b!=v){
                        assert(0<=right&&right<s.n);
                        weight=plusG(weight,e[right]);
                        if(!segment(mapOld[b],right))return;
                    }
                }
            }
            int mask=ask?s.R[ix[s.n].id.at(ask|reserved(block&~changed))]:1;
            ans|=trans[mask][weight];
        };
        run(-1,-1,-1);
        if(q.avoid&one(v))return ans;
        for(int h=0;h<int(q.paths.size());h++){
            Mask S=touch;
            while(S){
                int i=popfirst(S);
                if(q.paths[h].second==v)run(h,i,-1);
                else{
                    Mask T=touch^one(i);
                    while(T)run(h,i,popfirst(T));
                }
            }
        }
        return ans;
    }
};
U tries=0,survive=0,actual=0,remaining=0;
void check(const Data&s){
    Move h{s};
    Data&r=h.out;
    int top=k;
    for(int i=0;i<s.n;i++)top*=k+1;
    for(int action=0;action<top;action++){
        h.newWeight=action%k;
        int y=action/k;
        h.touch=0;
        for(int i=0;i<s.n;i++){
            h.e[i]=y%(k+1);y/=k+1;
            if(h.e[i]<k)h.touch|=one(i);
        }
        if(card(h.touch)<2)continue;
        ++tries;
        bool zero=false;
        Mask u=h.touch;
        while(u){
            int a=popfirst(u);Mask p=u;
            while(p){
                int b=popfirst(p);
                int c=plusG(h.newWeight,plusG(h.e[a],h.e[b]));
                if(one(invG(c))&s.paths(a,b))zero=true;
            }
        }
        if(zero)continue;
        ++survive;
        int smallestL=d,j=0,ways=1;
        for(int i=0;i<s.n;i++){
            int l=s.L[i]+bool(h.touch&one(i));
            smallestL=min(smallestL,l);
            if(l<d){
                h.mapOld[j]=i;
                r.L[j++]=l;
                if(h.touch&one(i))ways*=k;
            }
        }
        assert(j>=1&&j<cap&&smallestL<d);
        r.n=j+1;
        r.L[j]=smallestL;r.B[j]=h.newWeight;
        r.R.resize(ix[r.n].qs.size());
        for(int k0=0;k0<ways;k0++){
            ++actual;
            int t=k0;
            h.changed=0;
            for(int i=0;i<j;i++){
                int a=h.mapOld[i];
                if(h.touch&one(a)){
                    r.B[i]=h.z[a]=t%k;t/=k;
                    if(h.z[a]!=s.B[a])h.changed|=one(a);
                }else r.B[i]=s.B[a];
            }
            bool done=false;
            for(int i=0;i<int(r.R.size());i++){
                const Query&q=ix[r.n].qs[i];
                r.R[i]=h.evaluate(q);
                if(q.paths.size()==1&&!q.avoid&&r.R[i]==all){done=true;break;}
            }
            if(done)continue;
            ++remaining;
            if(!covered(r)){
                cerr<<"Uncovered successor of arity "<<r.n<<" at move "<<action<<", "<<k0<<endl;
                abort();
            }
        }
    }
}
int main(int argc,char**argv){
    assert(argc==3);
    k=stoi(argv[1]);xorMode=k==22;
    if(xorMode)k=4;
    assert(k==4||k==5);
    d=k+1;all=one(k)-1;
    for(int a=0;a<=all;a++){
        smallest[a]=all;
        for(int t=0;t<k;t++){
            Mask s=a;
            while(s)trans[a][t]|=one(plusG(t,popfirst(s)));
            smallest[a]=min(smallest[a],trans[a][t]);
        }
    }
    for(int j=2;j<=cap;j++)ix[j].init(j);
    ifstream in(argv[2]);assert(in);
    string line;vector<Data> states;
    while(getline(in,line)){
        Data s=readRecord(line);install(s);states.push_back(s);
    }
    assert(in.eof());
    for(int a=0;a<k;a++)for(int b=0;b<k;b++)for(int c=0;c<k;c++){
        Data initial{2,{1,1},{a,b},{1,int(one(plusG(a,plusG(b,c))))}};
        assert(covered(initial));
    }
    cout<<"Records "<<states.size()<<" initial labelings "<<k*k*k<<endl;
    for(const auto&s:states)check(s);
    cout<<"Moves "<<tries<<" surviving "<<survive<<" refinements "<<actual
        <<" requiring coverage "<<remaining<<endl<<"Closure verified"<<endl;
}
