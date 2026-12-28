// Enumerate long graphs on the middle profiles. Input has twelve fields per line.
#include <iostream>
#include <array>
#include <algorithm>
#include <string>
#include <vector>
#include <cassert>
#include <cstdint>
using namespace std;
using Mask=uint64_t;
constexpr int N=10;
using Vec=array<int,N>;
int C(int a){return a<2 ? 0 : a*(a-1)/2;}
int card(int a){return __builtin_popcount(a);}
int first(int a){assert(a);return __builtin_ctz(a);}
Mask pairset[1024]; // bit C(j)+i denotes the unordered pair i<j
struct Part {
    int n,def,wt,r,nonzero; string code,shorts;
    Vec deg{},base{},minfee{},neigh{};
    void init(const Part& y){
        r=8+def-n; assert(r>=0 && r<=2 && n<=N && n>0);nonzero=0;
        for(int i=0;i<n;++i){
            int d=deg[i]=code[n-1-i]-65;nonzero+=d>0;
            int b=6+d;
            for(int l=1;l<int(shorts.size());l+=2){
                int u=shorts[l]-48,k=shorts[l+1]-48;
                b+=C(d+k-y.n-1)+(d==0 && u+k==8);
            }
            base[i]=b;
            minfee[i]=1000;
            for(int a=b-y.def;a<=b+7*r+(8+y.def-y.n);++a)
                minfee[i]=min(minfee[i],max({0,5*d-2*a,5*d-a-C(d),a-n+1-C(d)}));
        }
    }
    int tail(int i)const{return (1<<n)-(1<<i);}
    int fixed(int i,int other)const{
        int mult=7, A=0;
        for(int j=0;j<i;j++)mult=min(mult,card(neigh[j]&other));
        for(int j=i;j<n;j++)A+=base[j];
        return A+mult*r;
    }
    int pairs(int i,int other)const{
        int cnt=0;
        for(int j=i;j<n;++j)for(int l=i;l<j;++l)cnt+=bool(neigh[j]&neigh[l]&other);
        return cnt;
    }
    int cost(int i,const Part& y,int j)const{
        int sum=0;
        for(int l=i;l<n;++l){
            int t=neigh[l]&y.tail(j), z=card(t),f=0;
            for(;t;t&=t-1)f+=max(0,7-z-card(y.neigh[first(t)]&tail(i)));
            int hi=base[l]+7*r+y.r;
            sum+=max({f,5*z-2*hi,5*z-hi-C(z),base[l]-y.def-(n-i)+1-C(z)});
        }
        return sum;
    }
    // Compute B* from its definition, without edge corrections.
    int gap(const Part& y)const{
        int a=0,b=0;
        for(int i=0;i<n;i++){
            int q=base[i];
            for(int j=0;j<n;j++)if(j!=i){
                int k=card(neigh[i]&neigh[j]);
                if(k)q-=max(1,k-1);
            }
            for(int u=neigh[i];u;u&=u-1)for(int t=u&(u-1);t;t&=t-1)
                q-=card(y.neigh[first(u)]&y.neigh[first(t)])==1;
            a+=max(0,q);b+=max(0,q-y.def);
        }
        return max(b,a-y.wt);
    }
};
struct Row {int mask,cost,gap;};
long long counts[8]={};
struct Search {
    Part x,y;
    int h,w,W,A,L,G;
    Vec remain;
    int minCost[N+1], minGap[N+1], oppGap;
    vector<Row> options[N];
    void output(){
        cout<<x.n<<' '<<y.n<<' '<<y.def<<' '<<x.def<<' '<<y.wt<<' '<<x.wt<<' '<<w<<' '<<h<<' '
            <<x.code<<' '<<y.code<<' '<<x.shorts<<' '<<y.shorts<<' ';
        for(int i=0;i<x.n;i++)cout<<x.neigh[i]<<',';
        cout<<'\n'; ++counts[6];
    }
    void finish(int Z,int E){
        ++counts[3];
        int budget=2*(48+Z-A-2*E);
        if(budget<0 || x.gap(y)+y.gap(x)>budget)return;
        ++counts[4];
        for(int i=0;i<=x.n && (i==0||x.deg[i-1]>=2);++i)
        for(int j=0;j<=y.n && (j==0||y.deg[j-1]>=2);++j){
            int M=x.fixed(i,y.tail(j))+y.fixed(j,x.tail(i))-96
                -min((x.n-i)*y.def,y.wt)-min((y.n-j)*x.def,x.wt);
            if(M>x.pairs(i,y.tail(j))+y.pairs(j,x.tail(i)))return;
            int edges=0;
            for(int l=i;l<x.n;l++)edges+=card(x.neigh[l]&y.tail(j));
            int lim=5*edges-2*M;
            if(x.cost(i,y,j)>lim || y.cost(j,x,i)>lim)return;
        }
        ++counts[5]; output();
    }
    // Within each degree class use increasing integer row masks.
    // In the first differing row of two tied columns the lower bit wins.
    void grow(int i,int tied,Mask seen,int Z,int E,int cost,int gap){
        ++counts[2];
        if(i==x.nonzero){finish(Z,E);return;}
        int d=x.deg[i],low=i&&d==x.deg[i-1]?x.neigh[i-1]:0;
        int must=0,usable=0;
        for(int j=0;j<y.n;++j){
            if(remain[j]>x.nonzero-i)return;
            if(remain[j]==x.nonzero-i)must|=1<<j;
            if(remain[j])usable|=1<<j;
        }
        if(card(must)>d || card(usable)<d)return;
        for(auto o:options[i]){
            int v=o.mask;
            if(v<low || (v&~usable) || (must&~v) || ((v&~(v<<1))&tied))continue;
            if(cost+o.cost+minCost[i+1]>L)continue;
            int z=0,a=0,duplicates=__builtin_popcountll(seen&pairset[v]);
            int b=o.gap+duplicates;
            for(int k=0;k<i;k++){
                int common=card(v&x.neigh[k]);
                z+=C(common); a+=C(common-1); b+=(common>=2);
            }
            // For a column pair used k>0 times before, E increases by k-1.
            int newE=E+a+z-duplicates,newZ=Z+z;
            int newGap=gap+max(0,b);
            if(2*newZ-newE>W-A || newGap+minGap[i+1]+oppGap+3*newE>G)continue;
            x.neigh[i]=v;
            for(int t=v;t;t&=t-1){int j=first(t);--remain[j];y.neigh[j]|=1<<i;}
            grow(i+1,tied&~(v^(v<<1)),seen|pairset[v],newZ,newE,cost+o.cost,newGap);
            for(int t=v;t;t&=t-1){int j=first(t);++remain[j];y.neigh[j]^=1<<i;}
        }
    }
    void run(){
        ++counts[0];
        // Keep the smaller axis signature first when the total deficits coincide.
        if(x.def==y.def && make_pair(x.shorts,x.code)>make_pair(y.shorts,y.code))return;
        auto width=[](const Part&t){return count_if(t.code.begin(),t.code.end(),[](char z){return z>'B';});};
        if(width(x)>width(y))swap(x,y);
        x.init(y);y.init(x);remain=y.deg;
        W=0;A=2*h+w;
        for(const Part* p:{&x,&y}){
            A+=p->r*p->deg[p->n-1];
            for(int i=0;i<p->n;++i){W+=C(p->deg[i]); A+=p->base[i]-6-p->deg[i];}
        }
        G=96+W-3*A;L=5*h-2*A;
        if(min({W-A,G,L})<0)return;
        auto cheap=[](const Part &a,const Part &b,int i){
            int d=a.deg[i],z=a.base[i]-b.def-C(d);
            for(int j=0;j<d;j++)z-=b.deg[j]-1;
            return max(0,z);
        };
        minGap[x.n]=minCost[x.n]=oppGap=0;
        for(int j=0;j<y.n;++j)oppGap+=cheap(y,x,j);
        for(int i=x.n-1;i>=0;--i){
            minGap[i]=minGap[i+1]+cheap(x,y,i);
            minCost[i]=minCost[i+1]+x.minfee[i];
        }
        if(minGap[0]+oppGap>G||minCost[0]>L)return;
        ++counts[1]; int ties=0;
        for(int j=1;j<y.n;j++)if(y.deg[j]==y.deg[j-1])ties|=1<<j;
        for(int i=0;i<x.nonzero;++i){
            int d=x.deg[i]; if(i&&x.deg[i-1]==d){options[i]=options[i-1];continue;}
            for(int v=1;v<(1<<y.nonzero);v++)if(card(v)==d){
                int b=x.base[i]-y.def-C(d),f=0;
                for(int t=v;t;t&=t-1){int j=first(t);b-=y.deg[j]-1; f+=max(0,7-d-y.deg[j]);}
                options[i].push_back({v,max(x.minfee[i],f),b});
            }
        }
        grow(0,ties,0,0,0,0,0);
    }
};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    for(int v=0;v<1024;v++)for(int j=0;j<N;j++)for(int i=0;i<j;i++)
        if((v>>i&1)&&(v>>j&1))pairset[v]|=Mask(1)<<(C(j)+i);
    for(;;){
        Search s{}; auto &a=s.x,&b=s.y;
        if(!(cin>>a.n>>b.n>>b.def>>a.def>>b.wt>>a.wt>>s.w>>s.h>>a.code>>b.code>>a.shorts>>b.shorts))break;
        assert(a.n==(int)a.code.size()&&b.n==(int)b.code.size()&&a.n<=10&&b.n<=10);
        assert(a.code.back()-65<=b.n&&b.code.back()-65<=a.n);
        s.run();
    }
    assert(cin.eof());
    cerr<<"input roots nodes leaves gap pass written\n";
    for(int i=0;i<7;i++)cerr<<counts[i]<<' ';
    cerr<<'\n';
}
