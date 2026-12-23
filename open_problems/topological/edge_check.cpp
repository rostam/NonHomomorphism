// Checks Theorem T2: G-e is 3-colourable iff e is not strictly inside a contractible 4-cycle.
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

int main(int c,char**a){int N=atoi(a[1]);vector<Map>cur{{{0,1,2,3},{0,2,1,3},{0,1,3,2}}};typedef pair<int,int> pi;
 auto K=[](int x,int y){return pi(min(x,y),max(x,y));};
 for(int n=4;n<=N;n++){long edges=0,inside=0,mism=0;for(auto&m:cur){map<pi,vector<int>>E;int F=m.size();
   for(int f=0;f<F;f++)for(int i=0;i<4;i++)E[K(m[f][i],m[f][(i+1)%4])].push_back(f);
   set<pi> in;for(int p=0;p<n;p++)for(int q=0;q<n;q++)for(int r=p+1;r<n;r++)for(int s=q+1;s<n;s++){
     if(set<int>{p,q,r,s}.size()<4)continue;set<pi>Z{K(p,q),K(q,r),K(r,s),K(s,p)};bool ok=1;for(auto&z:Z)ok&=E.count(z);if(!ok)continue;
     vector<int>col(F,-1);for(int f0=0;f0<F;f0++)if(col[f0]<0){vector<int>q2{f0};col[f0]=f0;set<pi>ie;set<int>iv;
       for(size_t i=0;i<q2.size();i++){int f=q2[i];for(int t=0;t<4;t++){int x=m[f][t];if(x!=p&&x!=q&&x!=r&&x!=s)iv.insert(x);pi e=K(x,m[f][(t+1)%4]);
         if(Z.count(e))continue;ie.insert(e);for(int g:E[e])if(col[g]<0)col[g]=f0,q2.push_back(g);}}
       if((int)iv.size()-(int)ie.size()+(int)q2.size()==1)in.insert(ie.begin(),ie.end());}}
   for(auto&[e,_]:E){Adj g(n);for(auto&[u,__]:E)if(u!=e)g[u.first].push_back(u.second),g[u.second].push_back(u.first);
     bool three=solve(g,cyc(3),1)==0;edges++;inside+=in.count(e);mism+=three==(bool)in.count(e);}}
  printf("n=%d maps=%zu edges=%ld inside=%ld mismatches=%ld\n",n,cur.size(),edges,inside,mism);fflush(stdout);
  if(n<N){set<string>S;vector<Map>nx;for(auto&m:cur){vector<Map>o;split(m,n,o);for(auto&x:o)if(S.insert(canon(x)).second)nx.push_back(x);}cur=nx;}}}
