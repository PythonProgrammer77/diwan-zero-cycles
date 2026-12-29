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
        int anchor=0;
        vector<pair<long long,int>> order;
        for(int i=0;i<n;i++){
            long long r=0;
            for(int j=0;j<n;j++)if(j!=i)r+=1LL<<(sizeP[at(i,j)]*4);
            order.emplace_back(L[i]*100000000LL+r,i);
        }
        sort(order.begin(),order.end());
        anchor=order[0].second;
        for(int i=1;i<n;i++){
            int x=order[i].second;
            order[i].first=order[i].first*64+best[at(anchor,x)];
        }
        sort(order.begin()+1,order.end());
        int perm[N],ts[N];
        for(int i=0;i<n;i++)perm[i]=order[i].second;
        ts[0]=0;
        string l;
        for(int i=0;i<n;i++)l+=L[perm[i]];
        string result;
        for(int a=0;a<K;a++){
            auto rec=[&](auto&&rec,int i)->void{
                if(i<n){
                    int opts=keepers[at(anchor,perm[i])];
                    while(opts){
                        int b=__builtin_ctz(opts);opts&=opts-1;
                        ts[i]=add(b,neg(a));
                        rec(rec,i+1);
                    }
                    return;
                }
                string key;
                for(int j=1;j<n;j++)for(int k=j+1;k<n;k++)
                    key+=char(shiftBy[at(perm[j],perm[k])][add(a,add(ts[j],ts[k]))]);
                if(result.empty()||key<result)result=key;
            };
            rec(rec,1);
        }
        int a=0;
        auto select=[&](auto&&sel,int i)->bool{
            if(i<n){
                int opts=keepers[at(anchor,perm[i])];
                while(opts){
                    int b=__builtin_ctz(opts);opts&=opts-1;
                    ts[i]=add(b,neg(a));
                    if(sel(sel,i+1))return true;
                }
                return false;
            }
            int j0=0;
            for(int j=1;j<n;j++)for(int k=j+1;k<n;k++)
                if(result[j0++]!=shiftBy[at(perm[j],perm[k])][add(a,add(ts[j],ts[k]))])return false;
            return true;
        };
        while(!select(select,1)){++a;assert(a<K);}
        for(int i=0;i<n;i++)l+=char(add(B[perm[i]],add(a,add(ts[i],ts[i]))));
        for(auto &q:menu[n].tab){
            M p;int z=0,f=0;
            for(auto [x,y]:q.m){
                p.push_back(minmax(perm[x],perm[y]));
                z=add(z,add(a,add(ts[x],ts[y])));
            }
            int F=q.F;
            while(F){f|=bit(perm[__builtin_ctz(F)]);F&=F-1;}
            l+=char(shiftBy[P[menu[n].store(p,f)]][z]);
        }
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
            Record h=project(g,{j,i});
            h.L=string(2,D-3);
            dfs(h);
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
    if(lost.contains(key))throw Loss{};
    if(!memo.insert(key).second)return;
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
    if(memo.size()>4000000||route.size()>140)fail(g,"too large");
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
        string e(n,K),z(n,K);
        int part[1<<N]={},t[1<<N]={};
        for(int w=0;w<K;w++){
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
                for(int i=1;i<=np;i++)if(eval(i,0)==FULL)return;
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
                            for(int i=1;i<=np;i++)if(eval(i,next)==FULL){ok=false;break;}
                            if(ok)setZ(setZ,r+1,next);changed=save;
                        }
                        return;
                    }
                    ++ex;
                    string P2;
                    for(int i=0;i<(int)step.tab.size();i++)P2+=char(eval(i,done));
                    route.push_back(g.str()+" E "+show(e)+" v "+to_string(w)+" z "+show(z));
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
        for(int i=0;i<K;i++)dfs({2,P,string(2,1),string(1,0)+char(i)});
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

