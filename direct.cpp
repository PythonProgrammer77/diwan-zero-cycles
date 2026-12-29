// Second verification. Compute all path systems in a graph representative by DFS.
// Build with g++ -std=c++20 -O3 direct.cpp -o direct
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <deque>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using Mask=uint64_t;
using List=vector<int>;
constexpr int K=3;
constexpr int Cap=5;
struct Graph {
    vector<vector<pair<int,int>>> adj{{}};
    List ends{0};
    string bounds="0";
};
struct Query{
    vector<pair<int,int>> M;
    int F;
    auto operator<=>(const Query&)const=default;
};
struct Menu{
    vector<Query> Q;
    map<Query,int> id;
    vector<pair<List,List>> perms;
    int i1[Cap][Cap]{};
    void gen(int n,int k,int used,Query q){
        // Enumerate every nonempty matching and disjoint set of forbidden terminals.
        if(k==n){
            if(!q.M.empty()){
                id[q]=Q.size();
                if(!q.F&&q.M.size()==1){
                    auto [a,b]=q.M[0];
                    i1[a][b]=i1[b][a]=Q.size();
                }
                Q.push_back(q);
            }
            return;
        }
        gen(n,k+1,used,q);
        if(used>>k&1)return;
        Query f=q;f.F|=1<<k;gen(n,k+1,used,f);
        for(int j=k+1;j<n;j++)if(!(used>>j&1)){
            auto q2=q;q2.M.emplace_back(k,j);
            gen(n,k+1,used|(1<<j),q2);
        }
    }
    void init(int n){
        gen(n,0,0,{{},0});
        List p;
        for(int i=0;i<n;i++)p.push_back(i);
        do{
            List reorder;
            for(auto &q:Q){
                Query t{{},0};
                for(auto [a,b]:q.M)t.M.push_back(minmax(p[a],p[b]));
                sort(t.M.begin(),t.M.end());
                for(int i=0;i<n;i++)if(q.F>>i&1)t.F|=1<<p[i];
                reorder.push_back(id.at(t));
            }
            perms.emplace_back(p,reorder);
        }while(next_permutation(p.begin(),p.end()));
    }
} menu[Cap+1];
void dfs(const Graph&g,const Query&q,int i,int u,Mask occupied,
         int sum,char&answer){
    if(u==g.ends[q.M[i].second]){
        if(i+1==(int)q.M.size())answer|=1<<(sum%K);
        else{
            int v=g.ends[q.M[i+1].first];
            if(!(occupied>>v&1))dfs(g,q,i+1,v,occupied|(Mask(1)<<v),sum,answer);
        }
    }else{
        for(auto [v,w]:g.adj[u])if(!(occupied>>v&1))
            dfs(g,q,i,v,occupied|(Mask(1)<<v),sum+w,answer);
    }
}
char direct(const Graph&g,const Query&q){
    Mask occupied=0;
    for(int x=0;x<(int)g.ends.size();++x)if(q.F>>x&1)occupied|=Mask(1)<<g.ends[x];
    int s=g.ends[q.M[0].first];
    char ans=0;
    dfs(g,q,0,s,occupied|(Mask(1)<<s),0,ans);
    return ans;
}
set<pair<string,string>> states;
map<string,int> cnt;
deque<pair<Graph,string>> fifo;
int largest=0;
void insert_state(const Graph&g){
    int n=g.ends.size();
    largest=max(largest,(int)g.adj.size());
    assert(n>=1&&n<=Cap&&g.adj.size()<=63);
    auto &m=menu[n];
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)
        if(direct(g,m.Q[m.i1[i][j]])==(1<<K)-1)return;
    string P;
    for(auto &q:m.Q)P.push_back(direct(g,q));
    string L=g.bounds;
    sort(L.begin(),L.end());
    string best(P.size(),char(100));
    for(auto &[p,r]:m.perms){
        bool match=true;
        for(int i=0;i<n;i++)if(g.bounds[p[i]]!=L[i])match=false;
        if(!match)continue;
        size_t h=0;
        while(h<P.size()&&best[h]==P[r[h]])++h;
        if(h<P.size()&&P[r[h]]<best[h])
            for(;h<P.size();++h)best[h]=P[r[h]];
    }
    assert(best.empty()||best[0]<100);
    if(states.emplace(L,best).second){
        fifo.emplace_back(g,P);
        ++cnt[L];
    }
}
int main(){
    for(int n=1;n<=Cap;n++)menu[n].init(n);
    insert_state(Graph());
    long long total=0,passed=0;
    while(!fifo.empty()){
        auto [g,P]=fifo.front();fifo.pop_front();
        const int n=g.ends.size();
        int top=1;
        for(int i=0;i<n;i++)top*=K+1;
        for(int key=1;key<top;key++){
            ++total;
            int r=key;
            List S,E(n);
            for(int i=0;i<n;i++){
                E[i]=r%(K+1)-1;
                r/=K+1;
                if(E[i]>=0)S.push_back(i);
            }
            bool zero=false;
            for(int i:S)for(int j:S)if(i<j)
                if(P[menu[n].i1[i][j]]>>( (2*K-E[i]-E[j])%K )&1)zero=true;
            if(zero)continue;
            ++passed;
            Graph h=g;
            int v=g.adj.size();
            h.adj.emplace_back();
            auto level=g.bounds;
            for(int i:S){
                int x=g.ends[i];
                h.adj[x].emplace_back(v,E[i]);
                h.adj[v].emplace_back(x,E[i]);
                ++level[i];
            }
            if(n>1&&S.size()==1){
                assert(count(g.bounds.begin(),g.bounds.end(),
                       *min_element(g.bounds.begin(),g.bounds.end()))>=2);
                h.ends[S.front()]=v;
            }else{
                h.ends.clear();h.bounds.clear();
                char least=*min_element(level.begin(),level.end());
                assert(least<='0'+K);
                for(int i=0;i<n;i++)if(level[i]<='0'+K){
                    h.ends.push_back(g.ends[i]);h.bounds.push_back(level[i]);
                }
                h.ends.push_back(v);h.bounds.push_back(least);
            }
            insert_state(h);
        }
    }
    for(auto [L,size]:cnt)cout<<L<<" "<<size<<"\n";
    cout<<"States "<<states.size()<<" moves "<<total<<" without immediate zero "<<passed
        <<" largest graph "<<largest<<"\n";
}
