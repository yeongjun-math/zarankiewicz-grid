// Finite residual test for a binary cover with 160 lines in order twelve.
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
#include <stdexcept>
using namespace std;
using Z=long long;
struct Type {int x,y,p; Z s,d,a,q;};
constexpr int cap=288;
int hi[cap][cap],lo[cap][cap];
Z square(Z z){return z*z;}
void check(bool b){if(!b)throw runtime_error("arithmetic failure");}
void profile(int b,int m){
    Z n=22+b+2*m,h=24-b,D=(6-m)*n+2*square(m-1);
    Z c=2*n*h*D;
    check(D>0);
    // The multiplier c clears all denominators in f and q.
    auto f=[&](Type a,Type t){return h*D*a.s*t.s+n*D*a.d*t.d-2*h*a.a*t.a;};
    vector<Type> v;
    for(int x=5;x>=0;--x)for(int y=0;y<=5;++y)for(int p=0;p<=m;++p){
        if((!x&&!y&&p!=1)||x+y+p>5+m)continue;
        int s=x+y-2+2*p;
        Type a{x,y,p,s,x-y,(1-p)*n+(m-1)*s,0};
        a.q=f(a,a)+c*(1-p);
        if(a.q<0 || (m==7&&a.q!=0))continue;
        v.push_back(a);
    }
    int count=int(v.size());
    check(count<=cap);
    for(int i=0;i<count;++i)for(int j=0;j<count;++j){
        auto a=v[i],t=v[j];
        // Empty intervals are detected by a lower sum above every target.
        lo[i][j]=100;hi[i][j]=-1;
        for(int z=0;z<=min(a.x+a.p-1,t.x+t.p-1);++z){
            if(square(c*z-f(a,t))<=a.q*t.q){
                lo[i][j]=min(lo[i][j],z);hi[i][j]=z;
            }
        }
    }
    bool allowed[cap][6]={};
    bool seen[cap][6]={};
    int mirror[cap]={};
    for(int i=0;i<count;++i){
        auto a=v[i];
        mirror[i]=-1;
        for(int t=0;t<count;++t)if(a.x==v[t].y&&a.y==v[t].x&&a.p==v[t].p)mirror[i]=t;
        check(mirror[i]>=0);
        for(int j=0;j<=min({a.x,a.y,b});++j)allowed[i][j]=!j||a.x+a.y+a.p>=23+2*b-4*m;
    }
    for(int turn=0;;++turn){
        int small[cap],large[cap];
        for(int i=0;i<count;++i){
            small[i]=7;large[i]=-1;
            for(int j=0;j<v[i].x;++j){
                seen[i][j]=false;
                if(allowed[i][j]){small[i]=min(small[i],j);large[i]=j;}
            }
        }
        // At a point on the first transversal only, the seven x-deficits sum to six.
        Z tested=0,success=0;
        int choice[7];
        auto visit=[&](auto&& self,int k,int start,int d,int y,int p,int room,int low)->void{
            if(!k){
                if(d||y||p||room<2*b||low>2*b)return;
                ++tested;
                for(int i=0;i<7;i++){
                    int s=0,t=0,w=choice[i];
                    for(int j=0;j<7;j++)if(i!=j){s+=lo[w][choice[j]];t+=hi[w][choice[j]];}
                    if(v[w].x+v[w].p-1<s||v[w].x+v[w].p-1>t)return;
                }
                ++success;
                for(int i:choice)for(int j=small[i];j<=large[i];++j)
                    if(low-small[i]+j<=2*b&&room-large[i]+j>=2*b)seen[i][j]=true;
                return;
            }
            for(int i=start;i<count;++i){
                auto a=v[i];
                if(!a.x||(5-a.x)*k>d)break;
                if(large[i]<0||a.y>y||a.p>p)continue;
                choice[k-1]=i;
                self(self,k-1,i,d-(5-a.x),y-a.y,p-a.p,room+large[i],low+small[i]);
            }
        };
        visit(visit,7,0,6,5+b,2*m,0,0);
        constexpr int none=99;
        // At a point on neither transversal, minimize total j over five partners.
        using DP=array<array<array<int,8>,6>,6>;
        DP best;
        for(auto& x:best)for(auto& y:x)y.fill(none);
        best[0][0][0]=0;
        for(int rep=0;rep<5;++rep){
            DP next;
            for(auto& x:next)for(auto& y:x)y.fill(none);
            for(int i=0;i<count;++i){
                auto a=v[i];int js=none;
                for(int j=0;j<=5;++j)if(allowed[i][j])js=min(js,j);
                if(js==none)continue;
                for(int x=0;x+a.x<=5;++x)for(int y=0;y+a.y<=5;++y)for(int p=0;p+a.p<=m;++p){
                    auto& d=next[x+a.x][y+a.y][p+a.p];
                    d=min(d,js+best[x][y][p]);
                }
            }
            best=next;
        }
        int mp=-1,kept=0;
        bool change=false;
        for(int i=0;i<count;++i)for(int j=0;j<=5;++j)if(allowed[i][j]){
            auto a=v[i];
            if(best[5-a.x][5-a.y][m-a.p]+j>b||(a.x>j&&!seen[i][j])||(a.y>j&&!seen[mirror[i]][j])){
                allowed[i][j]=false;change=true;
            }else{
                ++kept;
                mp=max(mp,a.p);
            }
        }
        if(!success||mp<2){
            cout<<b<<" "<<m<<" "<<count<<" "<<turn+1<<" "<<kept<<" "<<tested<<" "<<success<<" "<<mp<<endl;
            break;
        }
        check(change);
    }
}
int main(){
    for(int b=0;b<=5;++b)for(int m=3;m<=7;++m)if(!b||5*m>=18+2*b)profile(b,m);
}
