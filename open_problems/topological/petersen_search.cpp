// Random walk (vertex splits / face contractions) looking for |G,Petersen| < |G,C5|. args: seed nmax seconds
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
int tau(vector<array<int,3>>&T,vector<char>&del,int b){for(auto&t:T)if(!del[t[0]]&&!del[t[1]]&&!del[t[2]]){if(!b)return 0;for(int e:t){del[e]=1;int r=tau(T,del,b-1);del[e]=0;if(r)return 1;}return 0;}return 1;}

bool contract(const Map&m,int n,int f,int s,Map&o){int x=m[f][s],y=m[f][s+2];if(x>y)swap(x,y);o.clear();set<pair<int,int>>E;for(int i=0;i<(int)m.size();i++)if(i!=f){auto q=m[i];for(int&v:q){if(v==y)v=x;else if(v>y)v--;}
  if(set<int>(q.begin(),q.end()).size()<4)return 0;o.push_back(q);for(int t=0;t<4;t++)E.insert(minmax({q[t],q[(t+1)%4]}));}return (int)E.size()==2*(n-1)-2;}
int main(int c,char**a){mt19937 R(atoi(a[1]));int N=atoi(a[2]);double T=atof(a[3]);auto t0=chrono::steady_clock::now();
 Adj K2{{0,1},{1,0}},P(10,vector<int>(10));for(int i=0;i<5;i++)for(auto[x,y]:{pair{i,(i+1)%5},{i,i+5},{i+5,(i+2)%5+5}})P[x][y]=P[y][x]=1;
 Map m{{0,1,2,3},{0,2,1,3},{0,1,3,2}};int n=4;double cur=-1e9;long steps=0,cand=0;map<array<int,4>,long>H;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T){Map o;int nn=n;
  if(n<8||(n<N&&R()%2)){vector<int>d(n);for(auto&f:m)for(int v:f)d[v]++;Fl r=flags(m);int s=R()%r.v.size(),v=r.v[s];vector<int>nb,fc;int x=s;do{nb.push_back(r.v[r.s[0][x]]);fc.push_back(x/8);x=r.s[2][r.s[1][x]];}while(x!=s);
    int k=nb.size(),j=1+R()%(k-1);o=m;for(int t=0;t<j;t++)for(int&y:o[fc[t]])if(y==v)y=n;o.push_back({v,nb[0],n,nb[j]});nn=n+1;}
  else{if(!contract(m,n,R()%m.size(),R()%2,o))continue;nn=n-1;}
  steps++;vector<vector<int>> id(nn,vector<int>(nn,-1));int k=0;Adj g(nn);for(auto&f:o)for(int i=0;i<4;i++){int u=f[i],v=f[(i+1)%4];if(id[u][v]<0){id[u][v]=id[v][u]=k++;g[u].push_back(v);g[v].push_back(u);}}
  vector<array<int,3>>t;for(int x=0;x<nn;x++)for(int y=x+1;y<nn;y++)for(int z=y+1;z<nn;z++)if(id[x][y]>=0&&id[y][z]>=0&&id[x][z]>=0)t.push_back({id[x][y],id[y][z],id[x][z]});
  int w=solve(g,K2,7);vector<char>d(k);int b=0;while(b<7&&!tau(t,d,b))b++;int v=w>=4?solve(g,cyc(5),w):min(w,3);
  double sc=3*v-2.0*b+0.7*w-0.15*nn;if(sc<cur&&exp((sc-cur)/0.6)<(R()%100000)/1e5)continue;m=o;n=nn;cur=sc;
  if(v>=5&&b<v){cand++;int p=solve(g,P,v);H[{w,b,v,p}]++;if(p<v){printf("COUNTEREXAMPLE n=%d w=%d tau=%d C5=%d P=%d faces:",n,w,b,v,p);for(auto&f:m)printf(" %d,%d,%d,%d",f[0],f[1],f[2],f[3]);puts("");return 0;}}}
 printf("seed %s steps %ld candidates %ld (w,tau,C5,P):",a[1],steps,cand);for(auto&[r,x]:H)printf(" (%d,%d,%d,%d):%ld",r[0],r[1],r[2],r[3],x);puts("");}
