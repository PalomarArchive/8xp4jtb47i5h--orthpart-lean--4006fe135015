// 2609.16757 Problem q:smaller-discrete. Centrally symmetric P = {±p_i}, i<m, N=2m.
// q(a) = #{x in Top_2k(a) : (Ja).x > 0}, J = rotation by +90deg. Counterexample iff q(a) != k for all a
// (with ties allowed either way). We search for q(a) >= k+1 everywhere.
// usage: sa m k secs seed   -> prints point set when sampled cost hits 0 and the exact sweep passes.
#include <bits/stdc++.h>
using namespace std; typedef long double ld;
int m,k,M=720; vector<ld> X,Y; mt19937_64 R;
int qdir(ld th,const vector<ld>&X,const vector<ld>&Y){ ld c=cosl(th),s=sinl(th); int N=2*m;
  static vector<pair<ld,int>> v; v.resize(N);
  for(int i=0;i<m;i++){ v[2*i]={c*X[i]+s*Y[i],2*i}; v[2*i+1]={-(c*X[i]+s*Y[i]),2*i+1}; }
  nth_element(v.begin(),v.begin()+2*k,v.end(),[](auto&a,auto&b){return a.first>b.first;});
  int q=0; for(int j=0;j<2*k;j++){ int id=v[j].second; ld x=X[id/2],y=Y[id/2]; if(id&1){x=-x;y=-y;} if(-s*x+c*y>0) q++; } return q; }
ld cost(const vector<ld>&X,const vector<ld>&Y){ ld C=0; for(int t=0;t<M;t++){ int q=qdir(M_PI*(t+0.5)/M,X,Y); if(q<=k) C+=k+1-q; } return C; }
// sweep: all critical angles in [0,pi): projection ties (a perp x-y for x,y in P) and halving (a parallel to x)
int sweep(const vector<ld>&X,const vector<ld>&Y,ld&minsep){ vector<ld> P,Q; for(int i=0;i<m;i++){P.push_back(X[i]);Q.push_back(Y[i]);P.push_back(-X[i]);Q.push_back(-Y[i]);}
  int N=2*m; vector<ld> ang; auto add=[&](ld dx,ld dy){ ld t=atan2l(dy,dx); t=fmodl(t+2*M_PI,M_PI); ang.push_back(t);} ;
  for(int i=0;i<N;i++)for(int j=i+1;j<N;j++) add(-(Q[j]-Q[i]),P[j]-P[i]);  // a perp (x-y)
  for(int i=0;i<N;i++) add(P[i],Q[i]);                                     // a parallel x  -> Ja.x = 0
  sort(ang.begin(),ang.end()); ang.push_back(ang[0]+M_PI); minsep=1e9; int bad=0;
  for(size_t i=0;i+1<ang.size();i++){ ld g=ang[i+1]-ang[i]; if(g<1e-15) continue; minsep=min(minsep,g); int q=qdir((ang[i]+ang[i+1])/2,X,Y); if(q<=k) bad++; }
  return bad; }
int main(int c,char**v){ m=atoi(v[1]);k=atoi(v[2]);double secs=atof(v[3]);R.seed(atoll(v[4]));
  normal_distribution<ld> nd(0,1); uniform_real_distribution<ld> U(0,1);
  // start: a "vortex" ring: points at angle phi, radius r, skewed
  X.resize(m);Y.resize(m); for(int i=0;i<m;i++){X[i]=nd(R);Y[i]=nd(R);}
  if(c>5){ FILE*f=fopen(v[5],"r"); for(int i=0;i<m;i++){double a,b; if(fscanf(f,"%lf %lf",&a,&b)!=2) return 1; X[i]=a;Y[i]=b;} fclose(f); M=5760; }
  ld T0f = (c>5)?0.05:1.5;
  ld C=cost(X,Y),best=C; if(c>5) fprintf(stderr,"start cost %.0Lf at M=%d\n",C,M); auto st=chrono::steady_clock::now(); double lastp=0; long it=0;
  while(true){ double el=chrono::duration<double>(chrono::steady_clock::now()-st).count(); if(el>secs) break;
    if(el-lastp>30){lastp=el; fprintf(stderr,"m=%d k=%d t=%.0f cost=%.0Lf best=%.0Lf it=%ld\n",m,k,el,C,best,it);}
    ld T=T0f*(1-el/secs)+0.02; int i=R()%m; ld ox=X[i],oy=Y[i], sc=0.3*U(R)+0.01; X[i]+=sc*nd(R);Y[i]+=sc*nd(R); it++;
    ld Cn=cost(X,Y); if(Cn<=C||expl((C-Cn)/T)>U(R)){C=Cn; if(C<best)best=C;
      if(C==0){ ld ms; int bad=sweep(X,Y,ms); if(bad==0){ printf("FOUND m=%d k=%d N=%d minsep=%.3Le\n",m,k,2*m,ms); for(int j=0;j<m;j++) printf("%.12Lf %.12Lf\n",X[j],Y[j]); fflush(stdout); return 0;} else { M=min(M*2,23040); C=cost(X,Y); fprintf(stderr,"sweep bad=%d, M->%d\n",bad,M);} } }
    else {X[i]=ox;Y[i]=oy;} }
  printf("NONE m=%d k=%d best=%.0Lf\n",m,k,best); }
