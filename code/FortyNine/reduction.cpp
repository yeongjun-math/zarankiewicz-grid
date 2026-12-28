// Regenerate degree profiles for p = 5, T = 48. Use an empty working directory.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using V=vector<int>;
using F=array<int,3>;
int nz(int x){return max(0,x);}
int c(int x){return nz(x)*nz(x-1)/2;}
int even_cost(int x,int k){int q=x/k,a=x%k;return (k-a)*c(q)+a*c(q+1);}
struct ShortSet{
    int U=0,J=0,tax=0,room=0;
    V degree;
    string name="X";
};
// At most three deficiencies. Allow ordered lists, but test their order.
vector<ShortSet> shorts(int U,int n){
    vector<ShortSet> ans;
    for(int k=0;k<=U;k++){
        int choices=1;
        for(int i=0;i<k;i++)choices*=24;
        for(int code=0;code<choices;code++){
            int s=code,total=0,prev=99;
            ShortSet a;
            a.room=21-7*U-k+c(k);
            bool ok=true;
            for(int i=0;i<k;i++){
                int u=1+s%3; s/=3;
                int b=s%8; s/=8;
                if(8*u+b>prev || u+b>8 || b>n){ok=false; break;}
                prev=8*u+b;
                a.name+=to_string(u)+to_string(b);
                a.U+=u; a.J+=u*b; a.tax+=c(u); total+=b;
                for(int y:a.degree)a.room-=c(y+b-n);
                a.degree.push_back(b);
            }
            a.room-=nz(n-total);
            if(ok && a.U==U && a.room>=0)ans.push_back(a);
        }
    }
    return ans;
}
struct Data{
    int h=0,W=0,p=0,force=0,over=0,count=0;
    V d;
    F fee{};
    string txt()const{string t;for(int x:d)t+=char(65+x);return t;}
};
struct Axis{
    ShortSet Q,P;
    int m,n,r,w;
    int debit[12]{},forced[12]{};
    F fee[12];
    array<vector<Data>,122> pool;
    Axis(ShortSet a,ShortSet b,int left,int right,int z):
        Q(a),P(b),m(left),n(right),r(8+a.U-m),w(z){
        for(int d=0;d<=n;++d){
            for(int j=0;j<int(Q.degree.size());j++){
                int v=Q.degree[j],u=Q.name[1+2*j]-'0';
                debit[d]+=c(d+v-n);
                forced[d]+=c(d+v-n-1)+(d==0 && u+v==8);
            }
            for(int l=0;l<3;l++){
                int best=1000000;
                for(int x=0;x<=P.U;x++)for(int t=0;t<=10;t++){
                    int base=6+d+forced[d]-x+7*t;
                    int g=max({0, 5*d-2*base,5*d-c(d)-base,base-m+1-c(d)});
                    int score=g+2*forced[d]+2*t*d-l*x;
                    best=min(best,score);
                }
                fee[d][l]=best;
            }
            assert(fee[d][0]+1>=d);
        }
        V d; grow(d,0,0,Q.room-P.tax,m-2*w);
    }
    // Append one degree. fee(d,0)+1-d is nonnegative.
    void grow(V &d,int lo,int h,int room,int budget){
        if(room<0 || budget<0 || 2*h+w>c(m)+c(n))return;
        if(int(d.size())==m){
            Data x; x.h=h;
            for(int j:d){
                x.W+=c(j); x.p+=(j>0);
                x.force+=forced[j];x.over+=nz(3*j-12);x.count+=(j>4);
                for(int l=0;l<3;l++)x.fee[l]+=fee[j][l];
            }
            for(int l=0;l<3;l++)if(x.fee[l]+l*P.J>h-2*w)return;
            x.d=d;
            pool[h].push_back(x);
            return;
        }
        for(int j=lo;j<=n;j++){
            d.push_back(j);
            grow(d,j,h+j,room-debit[j],budget-(fee[j][0]+1-j));
            d.pop_back();
        }
    }
    // Pair the smallest stubs with the largest allowed opposite stubs.
    // Pad a capacity shortage with degree one (fails all five thresholds).
    int pairing(const Data &x,const Data &y,int k)const{
        int result=0,j=n-1,capacity=min(k,y.d[j]);
        for(int i=0;i<k;++i){
            int rem=x.d[i];
            while(rem>0 && x.d[i]<6){
                if(j<0 || y.d[j]<=1){result+=rem*(6-x.d[i]);break;}
                int take=min(rem,capacity);
                result+=take*nz(7-x.d[i]-y.d[j]);
                rem-=take;capacity-=take;
                if(capacity==0 && --j>=0)capacity=min(k,y.d[j]);
            }
        }
        return result;
    }
    bool restrictions(const Data &x,const Data &y,int regular)const{
        int H=0,p=0,W=0,e=0;
        F left=x.fee;
        for(int k=0;k<=m;k++){
            int loss=6*(m-k)+x.h-H-nz(P.J-k*P.U);
            if(k<m)loss+=r*nz(7-x.d[k]);
            int support=min(c(p),y.W)+min(c(min(H,y.p)),W);
            if(support+loss<2*x.h+w)return false;
            if(regular && k){
                int need=pairing(x,y,k)+2*(e+y.force);
                for(int l=0;l<3;l++)
                  if(need+left[l]+l*nz(P.J-k*P.U)>x.h-2*w)return false;
            }
            if(k==m)break;
            int j=x.d[k]; H+=j; p+=j>0; W+=c(j); e+=forced[j];
            for(int l=0;l<3;l++)left[l]-=fee[j][l];
        }
        return true;
    }
    bool deletion(const Data &x,const Data &y)const{
        int k=Q.degree.size();
        if(k==0)return true;
        int b=Q.degree[0];
        if(k==3)return x.d.back()<=3 && accumulate(Q.degree.begin(),Q.degree.end(),0)<=n+3;
        int z=k==1?0:Q.degree[1];
        for(int a=0;a<=min(b,z);a++){
            int covered=b+z-a;
            if(covered>n)continue;
            int free=n-covered;
            int room=21-7*Q.U-k+c(k)-c(a)-free-P.tax;
            int need=0,L=0;
            for(int d:x.d)need+=even_cost(nz(d-free),k);
            for(int j=0;j<n;j++)L+=y.d[j]*((j<a)+(j<covered));
            if(room>=max(need,even_cost(L,k*m)))return true;
        }
        return false;
    }
};
int main(){
    ofstream all("positive.txt"),zero("zero.txt"),small("small.txt"),middle("middle.txt"),high("high.txt");
    if(!(all && zero && small && middle && high))return 2;
    long long count=0,first=0,under=0,mid=0,big=0,kept=0;
    long long by_h[122]{},raw[122]{};
    vector<ShortSet> options[4][12];
    for(int u=0;u<=3;u++)for(int n=1;n<=11;n++)options[u][n]=shorts(u,n);
    for(int m=1;m<=11;m++)for(int n=1;n<=11;n++)
    for(int U=nz(m-8);U<=3;U++)for(int V=nz(n-8);V<=U;V++)
    for(auto &q:options[U][n])for(auto &p:options[V][m]){
        int r=8+U-m,s=8+V-n;
        int w=6*(U+V)+r+s-p.J-q.J;
        if(2*w>min(m,n))continue;
        first++;
        Axis A(q,p,m,n,w),B(p,q,n,m,w);
        for(int h=0;h<=m*n;h++)
        for(auto &x:A.pool[h])for(auto &y:B.pool[h]){
            int L=h-2*w,lim=2*h+w+x.force+y.force;
            if(lim>min(x.W,c(n))+min(y.W,c(m)))continue;
            if(A.pairing(x,y,m)+2*(x.force+y.force)>L)continue;
            if(r+s==0 && x.over+y.over-5*x.count*y.count>L)continue;
            if(!A.restrictions(x,y,r+s==0) || !B.restrictions(y,x,r+s==0))continue;
            string rec=to_string(m)+" "+to_string(n)+" "+to_string(V)+" "+to_string(U)+" "+
                to_string(p.J)+" "+to_string(q.J)+" "+to_string(w)+" "+to_string(h)+" "+
                x.txt()+" "+y.txt()+" "+q.name+" "+p.name+"\n";
            ++count; ++raw[h];
            if(!h){zero<<rec;continue;}
            all<<rec;
            if(h<10){small<<rec;under++;}
            if(A.deletion(x,y) && B.deletion(y,x)){
                assert(U<=2 && V<=2);
                kept++;by_h[h]++;
                if(h>=29){big++; high<<rec;}
                else if(h>=10){mid++;middle<<rec;}
            }
        }
    }
    for(int h=0;h<=121;h++)if(raw[h])cout<<"h "<<h<<" initial "<<raw[h]<<" kept "<<by_h[h]<<"\n";
    cout<<"parameters "<<first<<" total "<<count<<" positive "<<count-raw[0]<<" small "<<under
        <<" after_bounds "<<kept<<" mid "<<mid<<" high "<<big<<"\n";
    return 0;
}
