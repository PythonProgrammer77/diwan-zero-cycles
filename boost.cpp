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

        vector<pair<int,int>> W;
        for(int i=0;i<n;i++){
            b[i]=0;
            int score=1000000*L[i];
            for(int j=0;j<n;j++)if(j!=i)score+=1<<(3*sizeP[at(i,j)]-3);
            W.emplace_back(score,i);
        }
        sort(W.begin(),W.end());
        string bk,l;for(auto [u,v]:W)l+=L[v];
        while(true){
            for(int i=0;i<n;i++)I[i]=W[i].second;
            for(int unit:{1,K-1}){
                int a=neg(B[I[0]]);
                b[0]=0;
                auto findRep=[&](auto&&go,int i)->void{
                    if(i<n){
                        int choice=keepers[mult[unit][at(I[0],I[i])]];
                        while(choice){
                            int t=__builtin_ctz(choice);choice&=choice-1;
                            b[i]=add(neg(a),unit*t%K);
                            go(go,i+1);
                        }
                        return;
                    }
                    string g;
                    for(int j=0;j<n;j++)g+=char(unit*add(B[I[j]],add(a,add(b[j],b[j])))%K);
                    if(!bk.empty()&&g>bk.substr(0,n))return;
                    g+=char(1);
                    for(int j=0;j<n;j++)for(int h=j+1;h<n;h++){
                        int t=add(a,add(b[j],b[h]));
                        g+=char(mult[unit][shiftBy[at(I[j],I[h])][t]]);
                    }
                    if(!bk.empty()&&g>bk.substr(0,g.size()))return;
                    for(int idx=1+n*(n-1)/2;idx<(int)menu[n].tab.size();idx++){
                        auto&q=menu[n].tab[idx];M f;int F=0,v=0;
                        for(auto [x,y]:q.m){
                            f.push_back(minmax(I[x],I[y]));
                            v=add(v,add(a,add(b[x],b[y])));
                        }
                        for(int r=0;r<n;r++)if(q.F&bit(r))F|=bit(I[r]);
                        g+=char(mult[unit][shiftBy[(int)P[menu[n].store(f,F)]][v]]);
                    }
                    if(bk.empty()||bk>g)bk=g;
                };
                findRep(findRep,1);
            }
            int t=n-1;
            for(;t>=0;){
                int r=t;
                while(t>0&&W[t-1].first==W[r].first)--t;
                if(next_permutation(W.begin()+t,W.begin()+r+1))break;
                --t;
            }
            if(t<0)break;
        }
        l+=bk;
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
void dfs(const Record&g){
    ++visits;
    int n0=g.n;
    if(n0>2){
        for(int i=0;i<n0;i++)for(int j=0;j<i;j++)if(g.L[i]<=D-3&&g.L[j]<=D-3&&sizeP[g.at(i,j)]>=K-1){

            return;
        }
    }
    if(n0>CAP){
        vector<pair<long long,int>> data;
        for(int i=0;i<n0;i++){
            long long score=100000000LL*g.L[i];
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
    if((memo.size()+discarded)%25000==0){stats(); cout<<"rollback "<<discarded<<" drops "<<drops<<" lost "<<lost.size()<<endl;}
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
            need[i]=max(L2[x],L2[y])<=D-3 ? K-1:K;
        }
        string e(n,K),z(n,K);
        int part[1<<N]={},t[1<<N]={};
        for(int w=0;w<2;w++){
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
                    if(m>N)fail(g,"TOO MANY");why=route;throw Loss{};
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
    setup();string P(menu[2].tab.size(),1);
    try{
        for(int i=0;i<=K/2;i++)dfs({2,string(1,1)+char(FULL-1),string(2,D-3),string(1,0)+char(i)});
        for(int i=0;i<=K/2;i++)dfs({2,P,string(2,1),string(1,0)+char(i)});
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

