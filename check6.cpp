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
constexpr int cap=8;
constexpr int lim=64;
int k,d,all;
bool xorMode;
int plusG(int a,int b){return xorMode?a^b:(a+b)%k;}
int invG(int a){return xorMode?a:(k-a)%k;}
int trans[lim][6];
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
    s.n=input(cap,in);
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
// For arity three store signatures of all permitted reorderings in 51 bits.
// For arity four and up use an exact string. We can ignore permutations
// incompatible with the recorded order on levels and path set sizes.
unordered_set<string> targets[cap+1];
unordered_set<U> tri;
unordered_set<U> signatures;
bool two[7][7][6][6][64];
int rot[64],refl[64];
int tripleID[cap+1][cap][cap][cap];
U tripleKey(const Data&s,const int*p){
    U z=0;
    int x=p[0],y=p[1],w=p[2];
    int a=invG(s.B[x]);
    int b=plusG(rot[s.paths(x,y)],s.B[x]);
    int c=plusG(rot[s.paths(x,w)],s.B[x]);
    for(int i:{x,y,w})z=(z<<3)|s.L[i];
    z=(z<<3)|plusG(s.B[y],plusG(a,plusG(b,b)));
    z=(z<<3)|plusG(s.B[w],plusG(a,plusG(c,c)));
    int t=plusG(a,plusG(b,c));
    z=(z<<6)|smallest[s.paths(x,y)];
    z=(z<<6)|smallest[s.paths(x,w)];
    z=(z<<6)|trans[s.paths(y,w)][t];
    z=(z<<6)|trans[s.R[tripleID[s.n][x][y][w]]][plusG(a,b)];
    z=(z<<6)|trans[s.R[tripleID[s.n][x][w][y]]][plusG(a,c)];
    return (z<<6)|trans[s.R[tripleID[s.n][y][w][x]]][t];
}
int priorityAt(const Data&s,int x,Mask subset){
    int v=1000000*s.L[x];subset^=one(x);
    while(subset){
        int t=card(s.paths(x,popfirst(subset)));
        assert(1<=t&&t<6);
        v+=1<<(3*(t-1));
    }
    return v;
}
U lmark(const Data&s,const int* p,int n){
    U v=1;for(int i=0;i<n;i++)v=v*8+s.L[p[i]];return v;
}
void install(const Data&s){
    if(s.n==2){
        for(int h:{1,5})for(int a=0;a<6;a++)for(int t=0;t<6;t++)for(int u=0;u<6;u++){
            int x=h*(s.B[0]+a+2*t)%6,y=h*(s.B[1]+a+2*u)%6;
            int r=trans[s.paths(0,1)][(a+t+u)%6];if(h==5)r=refl[r];
            two[s.L[0]][s.L[1]][x][y][r]=two[s.L[1]][s.L[0]][y][x][r]=true;
        }
        return;
    }
    if(s.n==3){
        for(int h:{1,5}){
            Data t=s;
            if(h==5){
                for(int i=0;i<3;i++)t.B[i]=invG(s.B[i]);
                for(int &v:t.R)v=refl[v];
            }
            int p[3]={0,1,2};
            do{
                if(t.L[p[0]]>t.L[p[1]]||t.L[p[1]]>t.L[p[2]])continue;
                int a=invG(t.B[p[0]]);
                for(int r=0;r<6;r++)if(trans[t.paths(p[0],p[1])][r]==smallest[t.paths(p[0],p[1])])
                for(int u=0;u<6;u++)if(trans[t.paths(p[0],p[2])][u]==smallest[t.paths(p[0],p[2])]){
                    int b=plusG(r,invG(a)),c=plusG(u,invG(a));
                    U z=0;
                    for(int i:p)z=(z<<3)|t.L[i];
                    z=(z<<3)|plusG(t.B[p[1]],plusG(a,plusG(b,b)));
                    z=(z<<3)|plusG(t.B[p[2]],plusG(a,plusG(c,c)));
                    for(int y:{0,1})for(int i=0;i<3;i++)for(int j=i+1;j<3;j++){
                        int q=y?t.R[tripleID[3][p[i]][p[j]][p[3-i-j]]]:t.paths(p[i],p[j]);
                        z=(z<<6)|trans[q][(a+(i?b:0)+(j==1?b:c))%6];
                    }
                    tri.insert(z);
                }
            }while(next_permutation(p,p+3));
        }
        return;
    }
    int p[cap];iota(p,p+s.n,0);
    signatures.insert(lmark(s,p,s.n));
    string key;
    for(int i=0;i<s.n;i++)key+=char(s.L[i]);
    for(int i=0;i<s.n;i++)key+=char(s.B[i]);
    for(int x:s.R)key+=char(x);
    targets[s.n].insert(key);
}
bool larger(const Data&s,Mask H){
    int n=card(H);
    int p[cap],weight[cap];
    int a=0;
    for(Mask J=H;J;){
        int x=popfirst(J);
        weight[x]=priorityAt(s,x,H);
        int j=a++;
        while(j&&weight[p[j-1]]>weight[x]){p[j]=p[j-1];--j;}
        p[j]=x;
    }
    if(!signatures.contains(lmark(s,p,n)))return false;
    while(true){
        for(int h:{1,5}){
            int c=invG(s.B[p[0]]);
            int b[cap]={};
            auto setShift=[&](auto&&self,int i)->bool{
                if(i<n){
                    int q=s.paths(p[0],p[i]);
                    if(h==5)q=refl[q];
                    for(int t=0;t<6;t++)if(trans[q][t]==smallest[q]){
                        b[i]=plusG(invG(c),h*t%6);
                        if(self(self,i+1))return true;
                    }
                    return false;
                }
                string key;key.reserve(ix[n].qs.size()+2*n);
                for(int i=0;i<n;i++)key+=char(s.L[p[i]]);
                for(int i=0;i<n;i++)key+=char(h*(s.B[p[i]]+c+2*b[i])%6);
                for(auto &q:ix[n].qs){
                    U request=0;
                    int delta=0;
                    for(auto [x,y]:q.paths){
                        request|=code(p[x],p[y]);delta+=c+b[x]+b[y];
                    }
                    Mask f=q.avoid;
                    while(f)request|=reserved(one(p[popfirst(f)]));
                    int z=trans[s.R[ix[s.n].id.at(request)]][delta%6];
                    key+=char(h==1?z:refl[z]);
                }
                return targets[n].contains(key);
            };
            if(setShift(setShift,1))return true;
        }
        int right=n;
        for(;;){
            if(!right)return false;
            int left=right-1;
            while(left&&weight[p[left-1]]==weight[p[right-1]])left--;
            if(next_permutation(p+left,p+right))break;
            right=left;
        }
    }
}
bool covered(const Data&s){
#ifdef D5
    // D_5. All five-element subsets are translates in a group of order six.
    for(int z=0;z<s.n;z++)if(s.L[z]<=5)
        for(int x=0;x<s.n;x++)if(x!=z&&s.L[x]<=5&&card(s.paths(x,z))>=5)
            for(int y=0;y<s.n;y++)if(y!=x&&y!=z&&s.L[y]<=6&&card(s.paths(y,z))>=5&&
                card(s.R[tripleID[s.n][x][y][z]])>=5)return true;
#endif
    if(s.n==2&&two[s.L[0]][s.L[1]][s.B[0]][s.B[1]][s.paths(0,1)])return true;
    for(int i=0;i<s.n;i++)if(s.L[i]<=4)for(int j=i+1;j<s.n;j++)if(s.L[j]<=4&&two[4][4][s.B[i]][s.B[j]][s.paths(i,j)])return true;
    int p[cap];iota(p,p+s.n,0);
    for(int i=1;i<s.n;i++)for(int j=i;j&&s.L[p[j]]<s.L[p[j-1]];j--)swap(p[j],p[j-1]);
    for(int i=0;i<s.n;i++)for(int j=i+1;j<s.n&&s.L[p[i]]==s.L[p[j]];j++)for(int l=j+1;l<s.n;l++){
        int t[3]={p[i],p[j],p[l]};
        if(tri.contains(tripleKey(s,t)))return true;
    }
    for(int m=4;m<=s.n;m++)if(!targets[m].empty())
        for(Mask H=1;H<one(s.n);H++)if(card(H)==m&&larger(s,H))return true;
    return false;
}
thread_local U tries=0,survive=0,actual=0,remaining=0;
struct Clause{int origin;Mask forbidden,neighbors,single;};
using Expr=vector<Clause>;
struct Batch{
    vector<Expr> rules;
    Vec slots;
    int n=0,m=0;
    int ids[cap]={};
    Mask T=0;
    void init(int old,Mask touch,Mask retain){
        n=old;T=touch;
        while(retain){
            int x=popfirst(retain);ids[m++]=x;
            if(touch&one(x))slots.push_back(x);
        }
        m++;
        for(auto&q:ix[m].qs){
            Expr& rule=rules.emplace_back();
            int v=m-1;
            Mask f=q.avoid&~one(v),avoid=0;
            while(f)avoid|=one(ids[popfirst(f)]);
            auto run=[&](int chosen,int left,int right){
                U ask=0;Mask used=avoid,sg=0,nb=0;
                auto push=[&](int a,int b)->bool{
                    assert(0<=a&&a<n&&0<=b&&b<n);
                    Mask req=one(a)|one(b);
                    if(req&used)return false;
                    used|=req;
                    if(a==b)sg|=req;
                    else ask|=code(a,b);
                    return true;
                };
                for(int i=0;i<int(q.paths.size());i++){
                    auto [a,b]=q.paths[i];
                    if(i!=chosen){
                        if(b==v||!push(ids[a],ids[b]))return;
                    }else{
                        nb|=one(left);
                        if(!push(ids[a],left))return;
                        if(b!=v){
                            nb|=one(right);
                            if(!push(ids[b],right))return;
                        }
                    }
                }
                rule.push_back({ix[n].id.at(ask),avoid|sg,nb,sg});
            };
            run(-1,-1,-1);
            if(q.avoid&one(v))continue;
            for(int h=0;h<int(q.paths.size());h++){
                Mask S=T;
                while(S){
                    int i=popfirst(S);
                    if(q.paths[h].second==v)run(h,i,-1);
                    else{
                        Mask U2=T^one(i);
                        while(U2)run(h,i,popfirst(U2));
                    }
                }
            }
        }
    }
};
thread_local unordered_map<int,Batch> batches;
vector<array<int,1<<cap>> withAvoid[cap+1];
void prepare(){
    for(int n=2;n<=cap;n++){
        auto& ref=withAvoid[n];ref.resize(ix[n].qs.size());
        for(int i=1;i<int(ref.size());i++)if(!ix[n].qs[i].avoid){
            U key=0;Mask can=one(n)-1;
            for(auto [x,y]:ix[n].qs[i].paths){
                key|=code(x,y);can&=~(one(x)|one(y));
            }
            for(Mask f=can;;f=(f-1)&can){
                ref[i][f]=ix[n].id.at(key|reserved(f));
                if(!f)break;
            }
        }
    }
    // Make the return test for strong pairs unconditional.
    for(int v=0;v<6;v++)for(int x=0;x<6;x++)for(int y=0;y<6;y++)
        assert(two[4][4][x][y][63^one(v)]);
}
void check(const Data&s){
    int n=s.n;
    for(Mask S=1;S<one(n);S++)if(card(S)>=2){
        Mask keep=one(n)-1;
        Data r{};
        int minimum=d;
        for(int i=0;i<n;i++){
            int l=s.L[i]+bool(one(i)&S);
            minimum=min(minimum,l);
            if(l==d)keep^=one(i);
            else {r.B[r.n]=s.B[i];r.L[r.n++]=l;}
        }
        if(r.n==cap){
            // A ninth terminal would be outside this verifier. In this
            // case insist every assignment closes a zero cycle immediately.
            U count=2;for(int j=0;j<card(S);j++)count*=6;
            tries+=count;
            int ed[cap]={};
            for(U t=0;t<count;t++){
                U u=t/2; bool found=false;
                for(Mask J=S;J;){
                    int x=popfirst(J);ed[x]=u%6;u/=6;
                    for(int y=0;y<x;y++)if(S&one(y)){
                        int e=(t%2+ed[x]+ed[y])%6;
                        if(s.paths(x,y)&one(invG(e)))found=true;
                    }
                }
                assert(found);
            }
            continue;
        }
        int v=r.n++;r.L[v]=minimum;
        auto& b=batches[n*65536+S*256+keep];
        if(!b.n)b.init(n,S,keep);
        assert(b.m==r.n);
        const int np=r.n*v/2;
        int limit[32];
        for(int i=1;i<=np;i++){
            auto [x,y]=ix[r.n].qs[i].paths.front();
            limit[i]=max(r.L[x],r.L[y])<=4?5:6;
        }
        r.R.resize(b.rules.size());
        int edge[cap]={},z[cap]={};
        int ew[1<<cap]={},zw[1<<cap]={};
        int weight=0;
        auto eval=[&](int id,Mask known,Mask changed)->int{
            int result=0;
            for(auto [q,f,u,h]:b.rules[id]){
                if(h&~known)continue;
                int index=withAvoid[n][q][f&~changed];
                int val=s.R[index];
                result|=trans[val][(ew[u]+zw[h])%6];
                if(result==all)break;
            }
            return result;
        };
        auto refine=[&](auto&&self,int i,Mask known,Mask changed)->void{
            for(int j=1;j<=np;j++){
                r.R[j]=eval(j,known,changed);
                if(card(r.R[j])>=limit[j])return;
            }
            if(i<(int)b.slots.size()){
                int a=b.slots[i];
                for(int u=0;u<6;u++){
                    z[a]=zw[one(a)]=u;
                    for(int j=0;j<i;j++){
                        int y=b.slots[j];
                        zw[one(a)|one(y)]=(u+z[y])%6;
                    }
                    self(self,i+1,known|one(a),u==s.B[a]?changed:(changed|one(a)));
                }
                return;
            }
            ++remaining;
            for(int j=0;j<v;j++)if(S&one(b.ids[j]))r.B[j]=z[b.ids[j]];
            r.R[0]=1;
            for(int j=np+1;j<int(b.rules.size());j++)r.R[j]=eval(j,known,changed);
            if(!covered(r)){
                cerr<<"Uncovered "<<n<<" -> "<<r.n<<" "<<S<<endl;abort();
            }
        };
        auto assign=[&](auto&&self,Mask U0)->void{
            if(U0){
                int x=popfirst(U0);
                for(int p=0;p<6;p++){
                    bool ok=true;
                    for(int j=0;j<x;j++)if(S&one(j)){
                        int need=(18-weight-edge[j]-p)%6;
                        if(s.paths(j,x)&one(need)){ok=false;break;}
                    }
                    if(ok){edge[x]=p;self(self,U0);}
                }
                return;
            }
            assert(minimum<d&&r.n>=2);
            ++survive;
            U ways=1;for(int j=0;j<(int)b.slots.size();j++)ways*=6;
            actual+=ways;
            r.B[v]=weight;
            for(int i=0;i<n;i++)if(S&one(i)){
                ew[one(i)]=(weight+edge[i])%6;
                for(int j=0;j<i;j++)if(S&one(j))ew[one(i)|one(j)]=(weight+edge[i]+edge[j])%6;
            }
            refine(refine,0,0,0);
        };
        U num=2;for(int j=0;j<card(S);j++)num*=6;tries+=num;
        for(weight=0;weight<2;weight++)assign(assign,S);
    }
}
int main(int argc,char**argv){
    assert(argc==3);
    k=stoi(argv[1]);xorMode=k==22;
    if(xorMode)k=4;
    assert(k==6);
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
    for(int i=0;i<=all;i++){
        for(int j=0;j<6;j++){
            if(trans[i][j]==smallest[i])rot[i]=j;
            if(i&one(j))refl[i]|=one(invG(j));
        }
    }
    for(int n=3;n<=cap;n++)for(int a=0;a<n;a++)for(int b=0;b<n;b++)for(int v=0;v<n;v++)
        if(a!=b&&a!=v&&b!=v)tripleID[n][a][b][v]=ix[n].id.at(code(a,b)|reserved(one(v)));
    ifstream in(argv[2]);assert(in);
    string line;vector<Data> states;
    while(getline(in,line)){
        Data s=readRecord(line);install(s);states.push_back(s);
    }
    assert(in.eof());
#ifdef SEEDS
    for(int i=0;i<64;i++)if(card(i)==3){Data initial{2,{1,1},{0,0},{1,i}};assert(covered(initial));}
#else
    for(int a=0;a<k;a++)for(int b=0;b<k;b++)for(int c=0;c<k;c++){
        Data initial{2,{1,1},{a,b},{1,int(one(plusG(a,plusG(b,c))))}};
        assert(covered(initial));
    }
#endif
    cout<<"Records "<<states.size()<<endl;
    prepare();
    U allMoves=0,passed=0,number=0,need=0;
    int completed=0;
    #pragma omp parallel
    {
        #pragma omp for schedule(dynamic,512)
        for(int j=0;j<int(states.size());j++){
            check(states[j]);
            if(j%512==0){
                #pragma omp critical
                {
                    ++completed;
                    if(completed%200==0)cerr<<"Verified approximately "<<completed*512<<endl;
                }
            }
        }
        #pragma omp critical
        {
            allMoves+=tries;passed+=survive;number+=actual;need+=remaining;
        }
    }
    cout<<"Moves "<<allMoves<<" surviving "<<passed<<" refinements "<<number
        <<" requiring coverage "<<need<<endl<<"Closure verified"<<endl;
}
