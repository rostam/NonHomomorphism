// Tests T6 on several non-bipartite H: |G,H|=|G,C_g| (g = odd girth of H) whenever |G,H| < lambda(H)-4.
// All non-bipartite simple quadrangulations of the projective plane (up to map isomorphism), generated
// from K4 by vertex splitting (inverse face contraction), with exact |G,C_{2k+1}|, |G,K2|, |G,Petersen|.
#include <bits/stdc++.h>
using namespace std; typedef vector<array<int,4>> Map; typedef vector<vector<int>> Adj;
struct Fl{vector<int> s[3], v;};
Fl flags(const Map&m){int F=m.size();Fl r;for(auto&x:r.s)x.assign(8*F,-1);r.v.resize(8*F);
 auto id=[](int f,int p,int d){return 8*f+2*((p+4)%4)+d;};map<pair<int,int>,vector<int>>M;
 for(int f=0;f<F;f++)for(int p=0;p<4;p++)for(int d=0;d<2;d++){int i=id(f,p,d),q=(p+(d?1:3))%4;
  r.v[i]=m[f][p];r.s[0][i]=id(f,q,!d);r.s[1][i]=id(f,p,!d);M[{m[f][p],m[f][q]}].push_back(i);}
 for(auto&[k,x]:M){assert(x.size()==2);r.s[2][x[0]]=x[1];r.s[2][x[1]]=x[0];}return r;}
string canon(const Map&m){Fl r=flags(m);int N=r.v.size();string best;for(int a=0;a<N;a++){vector<int>n(N,-1),q{a};n[a]=0;string c;
  for(int i=0;i<(int)q.size();i++)for(int k=0;k<3;k++){int y=r.s[k][q[i]];if(n[y]<0){n[y]=q.size();q.push_back(y);}c+=char(n[y]/200+1);c+=char(n[y]%200+1);}
  if(best.empty()||c<best)best=c;}return best;}
void split(const Map&m,int n,vector<Map>&out){Fl r=flags(m);for(int v=0;v<n;v++){int a=-1;for(int i=0;i<(int)r.v.size();i++)if(r.v[i]==v){a=i;break;}
  vector<int>nb,fc;int x=a;do{nb.push_back(r.v[r.s[0][x]]);fc.push_back(x/8);x=r.s[2][r.s[1][x]];}while(x!=a);
  int d=nb.size();for(int i=0;i<d;i++)for(int j=i+1;j<d;j++){Map w=m;for(int t=i;t<j;t++)for(int&y:w[fc[t]])if(y==v)y=n;
   w.push_back({v,nb[i],n,nb[j]});out.push_back(w);}}}
int solve(const Adj&g,const Adj&h,int ub){// min violated edges; ub = known achievable value; h vertex-transitive
 int n=g.size(),k=h.size();vector<int>o{0},pos(n,-1);pos[0]=0;while((int)o.size()<n){int b=-1,bc=-1;for(int v=0;v<n;v++)if(pos[v]<0){int c=0;for(int u:g[v])c+=pos[u]>=0;if(c>bc)bc=c,b=v;}pos[b]=o.size();o.push_back(b);}
 vector<int>c(n);int best=ub;function<void(int,int)>rec=[&](int i,int s){if(s>=best)return;if(i==n){best=s;return;}int v=o[i];
  for(int a=0;a<(i?k:1);a++){int t=s;for(int u:g[v])if(pos[u]<i)t+=!h[a][c[u]];c[v]=a;rec(i+1,t);}};rec(0,0);return best;}
Adj cyc(int k){Adj h(k,vector<int>(k));for(int i=0;i<k;i++)h[i][(i+1)%k]=h[(i+1)%k][i]=1;return h;}

// lambda(H): shortest cyclically non-backtracking closed walk of even length, by search on directed edges
int lambda(const Adj&h){int k=h.size(),b=99;for(int a=0;a<k;a++)for(int x=0;x<k;x++)if(h[a][x]){set<pair<int,int>>cur{{a,x}};for(int L=1;L<=20;L++){ // walk with L edges, last dart in cur
   set<pair<int,int>>nx;for(auto[u,v]:cur)for(int w=0;w<k;w++)if(h[v][w]&&w!=u)nx.insert({v,w});if(L%2==0&&nx.count({a,x}))b=min(b,L);cur=nx;}}return b;}
int ogirth(const Adj&h){int k=h.size();for(int L=3;;L+=2)for(int a=0;a<k;a++){vector<int>r(k);r[a]=1;for(int t=0;t<L;t++){vector<int>q(k);for(int u=0;u<k;u++)if(r[u])for(int v=0;v<k;v++)q[v]|=h[u][v];r=q;}if(r[a])return L;}}
int gen(const Adj&g,const Adj&h,int ub){int b=ub;int n=g.size(),k=h.size();vector<int>o{0},pos(n,-1);pos[0]=0;while((int)o.size()<n){int y=-1,c=-1;for(int v=0;v<n;v++)if(pos[v]<0){int t=0;for(int u:g[v])t+=pos[u]>=0;if(t>c)c=t,y=v;}pos[y]=o.size();o.push_back(y);}
 vector<int>c(n);function<void(int,int)>rec=[&](int i,int s){if(s>=b)return;if(i==n){b=s;return;}int v=o[i];for(int a=0;a<k;a++){int t=s;for(int u:g[v])if(pos[u]<i)t+=!h[a][c[u]];c[v]=a;rec(i+1,t);}};rec(0,0);return b;}
int main(int c,char**a){int N=atoi(a[1]);auto mk=[](int k,vector<pair<int,int>>e){Adj h(k,vector<int>(k));for(auto[x,y]:e)h[x][y]=h[y][x]=1;return h;};
 vector<pair<string,Adj>>T{{"bowtie",mk(5,{{0,1},{1,2},{2,0},{0,3},{3,4},{4,0}})},{"triangle+pendant",mk(4,{{0,1},{1,2},{2,0},{0,3}})},
  {"two C5 sharing a vertex",mk(9,{{0,1},{1,2},{2,3},{3,4},{4,0},{0,5},{5,6},{6,7},{7,8},{8,0}})},{"C5,C5 sharing an edge",mk(8,{{0,1},{1,2},{2,3},{3,4},{4,0},{0,5},{5,6},{6,7},{7,1}})},
  {"C5,C5 sharing a 2-path",mk(7,{{0,1},{1,2},{2,3},{3,4},{4,0},{0,5},{5,6},{6,2}})},{"C5,C7 sharing a vertex",mk(11,{{0,1},{1,2},{2,3},{3,4},{4,0},{0,5},{5,6},{6,7},{7,8},{8,9},{9,10},{10,0}})}};
 Adj K2{{0,1},{1,0}};vector<Map>cur{{{0,1,2,3},{0,2,1,3},{0,1,3,2}}};vector<array<long,3>>R(T.size());vector<int>L,O;for(auto&[s,h]:T)L.push_back(lambda(h)),O.push_back(ogirth(h));
 for(int n=4;n<=N;n++){for(auto&m:cur){set<pair<int,int>>E;for(auto&f:m)for(int i=0;i<4;i++)E.insert({f[i],f[(i+1)%4]}),E.insert({f[(i+1)%4],f[i]});Adj g(n);for(auto[u,v]:E)g[u].push_back(v);int w=solve(g,K2,2*n);
   for(size_t t=0;t<T.size();t++){int x=solve(g,cyc(O[t]),w),y=gen(g,T[t].second,x);R[t][0]++;R[t][1]+=(y<L[t]-4&&y!=x)||y<min(w,L[t]/2-2);R[t][2]+=y!=x;}}
  if(n<N){set<string>S;vector<Map>nx;for(auto&m:cur){vector<Map>o;split(m,n,o);for(auto&x:o)if(S.insert(canon(x)).second)nx.push_back(x);}cur=nx;}}
 for(size_t t=0;t<T.size();t++)printf("%-26s lambda=%d oddgirth=%d maps=%ld violations=%ld |G,H|!=|G,C_g|: %ld\n",T[t].first.c_str(),L[t],O[t],R[t][0],R[t][1],R[t][2]);}
