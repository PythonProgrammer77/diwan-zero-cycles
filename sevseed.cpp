#include "engine2.hpp"
using ull=unsigned long long;
struct Record{
    int n;
    string P,L,B;
    int at(int x,int y)const{return P[menu[n].pairId[x][y]];}
    string str()const{return show(L)+" B "+show(B)+" "+show(P.substr(1,n*(n-1)/2));}
    // return a key for a relabeling, allowing translations at each endpoint
    // and a common translation per path.
    string key()const{
        static int mult[K][FULL+1];
        if(!mult[1][1])for(int j=1;j<K;j++)for(int u=1;u<=FULL;u++){
            int v=0;
            for(int c=0;c<K;c++)if(u&bit(c))v|=bit(j*c%K);
            mult[j][u]=v;
        }
        int b[N],I[N];
        int U[8000];
        vector<pair<int,int>> W;
        for(int i=0;i<n;i++){
            b[i]=neg(B[i]*((K+1)/2)%K);
            int score=1000000*L[i];
            for(int j=0;j<n;j++)if(j!=i)score+=1<<(3*sizeP[at(i,j)]-3);
            W.emplace_back(score,i);
        }
        sort(W.begin(),W.end());
        string l;
        for(auto [u,v]:W)l+=L[v];
        l+=string(n,0);l+=char(1);
        int nq=menu[n].tab.size();
        for(int i=0;i<nq;i++){
            int t=0;
            for(auto [x,y]:menu[n].tab[i].m)t=add(t,add(b[x],b[y]));
            U[i]=shiftBy[int(P[i])][t];
        }
        string bestKey(nq-1,char(FULL));
        do{
            for(int i=0;i<n;i++)I[i]=W[i].second;
            for(int j=1;j<K;j++){
                bool improve=false;
                for(int i=1;i<nq;i++){
                    int z;
                    if(i<=n*(n-1)/2){
                        auto [x,y]=menu[n].tab[i].m[0];z=menu[n].pairId[I[x]][I[y]];
                    }else{
                        auto &q=menu[n].tab[i];
                        M f;int F=0;
                        for(auto [x,y]:q.m)f.push_back(minmax(I[x],I[y]));
                        for(int r=0;r<n;r++)if(q.F&bit(r))F|=bit(I[r]);
                        z=menu[n].store(f,F);
                    }
                    int a=mult[j][U[z]];
                    if(a<bestKey[i-1])improve=true;
                    if(improve)bestKey[i-1]=a;
                    else if(a>bestKey[i-1])break;
                }
            }
            int t=n-1;
            for(;t>=0;){
                int r=t;
                while(t>0&&W[t-1].first==W[r].first)--t;
                if(next_permutation(W.begin()+t,W.begin()+r+1))break;
                --t;
            }
            if(t<0)break;
        }while(true);
        l+=bestKey;
        return l;
    }
};
int mn=0,mx=0;
ull visits=0,edges=0,deep=0,ex=0;
vector<string> route;
map<string,int> countL;
unordered_set<string> memo;
void stats(){
    cout<<memo.size()<<" unique "<<visits<<" visits "<<edges<<" edges "<<ex<<" extended "<<deep<<" depth ";
    for(auto [k,c]:countL)cout<<k<<":"<<c<<" ";
    cout<<endl;
}
[[noreturn]] void fail(Record g,string reason){
    stats();cout<<reason<<endl;
    for(auto v:route)cout<<v<<endl;
    cout<<g.str()<<endl;
    exit(1);
}
#ifndef CAP
#define CAP 5
#endif
Record project(const Record& g,V t){
    int n=t.size();string l,b,p;
    for(int i:t)l+=g.L[i],b+=g.B[i];
    if(n==3){
        static int av[4][4][4];
        if(!av[0][1][2])for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int c=0;c<4;c++)
            if(a!=b&&b!=c&&a!=c)av[a][b][c]=menu[4].store({minmax(a,b)},bit(c));
        p+=char(1);
        for(int i=0;i<3;i++)for(int j=i+1;j<3;j++)p+=char(g.at(t[i],t[j]));
        for(int i=0;i<3;i++)for(int j=i+1;j<3;j++)p+=g.P[av[t[i]][t[j]][t[3-i-j]]];
        return {n,p,l,b};
    }
    for(auto &q:menu[n].tab){
        M v;int F=0;
        for(auto [x,y]:q.m)v.push_back(minmax(t[x],t[y]));
        for(int j=0;j<n;j++)if(q.F&bit(j))F|=bit(t[j]);
        p+=g.P[menu[g.n].store(v,F)];
    }
    return {n,p,l,b};
}

struct Loss{};
vector<string> active;
unordered_set<string> lost;
ull drops=0,discarded=0;
vector<string> why;
void step(const Record&);
int avoidOne[N+1][N][N][N];
inline bool triWin(const Record&g){
    int n=g.n;
    for(int z=0;z<n;z++)if(g.L[z]<=6){
        for(int x=0;x<n;x++)if(x!=z&&g.L[x]<=6&&sizeP[g.at(z,x)]>=6){
            for(int y=0;y<n;y++)if(y!=x&&y!=z&&g.L[y]<=7&&sizeP[g.at(z,y)]>=6){
                if(sizeP[(int)g.P[avoidOne[n][x][y][z]]]>=6)return true;
            }
        }
    }
    return false;
}
void dfs(const Record&g){
    ++visits;
    int n0=g.n;
    if(n0>2){
        for(int i=0;i<n0;i++)for(int j=0;j<i;j++)if(sizeP[g.at(i,j)]>=min(7,max(3,1+max(g.L[i],g.L[j])))){

            return;
        }
    }
    if(triWin(g))return;
    if(n0>CAP){
        vector<pair<long long,int>> data;
        for(int i=0;i<n0;i++){
            long long score=10000000000LL*g.L[i];
            for(int j=0;j<n0;j++)if(j!=i)
                score-=sizeP[g.at(i,j)]*(1LL<<(4*(D-g.L[j])));
            data.push_back({score,i});
        }
        sort(data.begin(),data.end());

        for(int j=n0-1;j>=0;j--){
            V t;for(int k=0;k<n0;k++)if(k!=data[j].second)t.push_back(k);
            if(count(g.L.begin(),g.L.end(),*min_element(g.L.begin(),g.L.end()))==2&&
                g.L[data[j].second]==*min_element(g.L.begin(),g.L.end()))continue;
            try{dfs(project(g,t));++drops;return;}catch(Loss){}
        }
    }
    auto key=g.key();
    if(memo.contains(key))return;
    if(lost.contains(key))throw Loss{};
    memo.insert(key);
    auto marker=active.size();
    active.push_back(key);
    auto r=route.size();
    try{step(g);}
    catch(Loss){
        lost.insert(key);route.resize(r);
        while(active.size()>marker){memo.erase(active.back());active.pop_back();++discarded;}
        throw;
    }
}
void step(const Record&g){
    int n=g.n;
    auto &L=g.L;
    string s=show(L);sort(s.begin(),s.end());
    ++countL[s];
    if((memo.size()+discarded)%5000==0){stats(); cout<<"rollback "<<discarded<<" drops "<<drops<<" lost "<<lost.size()<<endl;}
    if(memo.size()>10000000||route.size()>140)fail(g,"too large");
    assert(n>=2&&s[0]==s[1]);
    deep=max(deep,(ull)route.size());
    int stop=1<<n;
    for(int sz=n;sz>=2;--sz)for(int mask=stop-1;mask>0;--mask)if(sizeP[0]+__builtin_popcount(mask)==sz){
        int kept=0,small=D;
        string L2;
        V S;
        for(int i=0;i<n;i++){
            int l=L[i]+bool(mask&bit(i));
            if(mask&bit(i))S.push_back(i);
            if(l<D)kept|=bit(i),L2+=char(l);
            small=min(small,l);
        }
        L2+=char(small);
        int m=L2.size();
        int need[33];
        for(int i=1;i<=m*(m-1)/2&&m<=N;i++){
            auto [x,y]=menu[m].tab[i].m[0];
            need[i]=min(7,max(3,1+max(L2[x],L2[y])));
        }
        string e(n,K),z(n,K);
        int part[1<<N]={},t[1<<N]={};
        for(int w=0;w<1;w++){
            auto setE=[&](auto&&setE,int r)->void{
                if(r<sz){
                    int x=S[r];
                    for(int v=0;v<K;v++){
                        bool pass=true;
                        for(int j=0;j<r;j++){
                            int y=S[j];
                            if(g.at(x,y)&bit(minusSum(w,e[y],v))){pass=false;break;}
                        }
                        if(pass){e[x]=char(v);setE(setE,r+1);}
                    }
                    return;
                }
                ++edges;
                if(small>=D||m>N){
                    route.push_back(g.str()+" E "+show(e)+" v "+to_string(w));
                    why=route;throw Loss{};
                }
                auto&step=get(n,mask,kept);
                for(int x:S){
                    part[bit(x)]=add(w,e[x]);
                    for(int y:S)if(x<y)part[bit(x)|bit(y)]=add(add(w,e[x]),e[y]);
                }
                int np=m*(m-1)/2;
                int changed=0;
                auto eval=[&](int i,int done)->int{
                    int p=0;
                    for(auto [idx,ea,tr]:step.tab[i])if((tr&~done)==0){
                        p|=shiftBy[(int)g.P[menu[n].relax[idx][changed]]][add(part[ea],t[tr])];
                        if(p==FULL)break;
                    }
                    return p;
                };
                for(int i=1;i<=np;i++)if(sizeP[eval(i,0)]>=need[i])return;
                auto setZ=[&](auto&&setZ,int r,int done)->void{
                    if(r<(int)step.W.size()){
                        int x=step.W[r];
                        for(int v=0;v<K;v++){
                            z[x]=v;t[bit(x)]=v;
                            for(int j=0;j<r;j++){
                                int y=step.W[j];
                                t[bit(x)|bit(y)]=add(v,z[y]);
                            }
                            int save=changed; if(g.B[x]!=v)changed|=bit(x);
                            int next=done|bit(x);bool ok=true;
                            for(int i=1;i<=np;i++)if(sizeP[eval(i,next)]>=need[i]){ok=false;break;}
                            if(ok)setZ(setZ,r+1,next);changed=save;
                        }
                        return;
                    }
                    ++ex;
                    string P2;P2.reserve(step.tab.size());
                    for(int i=0;i<(int)step.tab.size();i++)P2+=char(eval(i,done));
                    route.emplace_back();
                    string B2;for(int i:step.R)B2+=(mask&bit(i))?z[i]:g.B[i];B2+=char(w);
                    dfs({m,P2,L2,B2});
                    route.pop_back();
                };
                setZ(setZ,0,0);
            };
            setE(setE,0);
        }
    }
}
int main(int argc,char **argv){
    setup();
    for(int n=3;n<=N;n++)for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int z=0;z<n;z++)
        if(i!=j&&i!=z&&j!=z)avoidOne[n][i][j][z]=menu[n].store({minmax(i,j)},bit(z));
    string P(menu[2].tab.size(),1);
    try{
        for(int rank:{4,3,2}){
            for(int p=1;p<127;p++)if(sizeP[p]==rank){
                P[1]=p;dfs({2,P,string(2,rank-1),string(2,0)});
            }
            cout<<"Finished rank "<<rank<<endl;
            if(argc==2){
                ofstream out(string(argv[1])+to_string(rank));
                for(string key:set<string>(memo.begin(),memo.end())){
                    int m=2;
                    while(m<=N&&key.size()!=menu[m].tab.size()+2*m)++m;
                    assert(m<=N);
                    out<<m;
                    for(int c:key)out<<" "<<c;
                    out<<"\n";
                }
            }
        }
    }catch(Loss){cout<<"FAILED"<<endl;for(auto x:why)cout<<x<<endl;exit(1);}
    cout<<"rollback "<<discarded<<" drops "<<drops<<" lost "<<lost.size()<<endl;
    cout<<"WIN"<<endl;stats();
    if(argc==2){
        ofstream out(argv[1]);
        for(string key:set<string>(memo.begin(),memo.end())){
            int m=2;
            while(m<=N&&key.size()!=menu[m].tab.size()+2*m)++m;
            assert(m<=N);
            out<<m;
            for(int c:key)out<<" "<<c;
            out<<"\n";
        }
    }
    return 0;
}

