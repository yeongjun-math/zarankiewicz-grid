// Integer certificate for the sum of the two Hamming distances.
// Feed in the 31 lines of rules.txt. No floating-point solver is used.
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <string>
#include <numeric>

using Count = std::array<int,11>; // Residue 0 is left empty.
using Value = long long;
void check(bool b) { if(!b) throw std::runtime_error("invalid integer certificate"); }
int residue(int n) { return (n%11+11)%11; }
struct Cut {
    Value d, e, a[11], b[11][11], c[11];
    void read(){
        auto read_integer=[](){
            Value u;
            check(bool(std::cin>>u) && u>=-100000000 && u<=100000000);
            return u;
        };
        d=read_integer(); e=read_integer();
        check(d>0 && e>=0);
        for(int i=1;i<=10;++i) a[i]=read_integer();
        for(int i=1;i<=10;++i) for(int j=i;j<=10;++j)
            b[j][i]=b[i][j]=read_integer();
        for(int i=1;i<=10;++i) c[i]=read_integer();
    }
    // Sum over ordered pairs. Multiply all single-point terms by two.
    Value twice(const Count& x, int copies,int pencils) const {
        Value total=0;
        for(int i=1;i<=10;++i) if(x[i]){
            Value row=2*(copies*a[i]+pencils*c[i])-b[i][i];
            for(int j=1;j<=10;++j) row+=b[i][j]*x[j];
            total+=row*x[i];
        }
        return total;
    }
};
std::array<Cut,31> cuts{};
int lines=0,pencils=0,profiles=0,classes=0;
std::vector<Count> survivors;
template<class Action>
void generate(int lo, int end, int limit, int used, int sum, int sq, Count& x, const Action& f){
    if(lo==end){ f(used,sum%11,sq%11,x);return; }
    for(int m=0;m<=limit-used;++m){
        x[lo]=m;
        generate(lo+1,end,limit,used+m,sum+m*lo,sq+m*lo*lo,x,f);
    }
    x[lo]=0;
}
void local_checks(){
    Count empty{};
    generate(1,11,11,0,0,0,empty,[](int s,int a,int,const Count& z){
        if(s<=10){
            ++lines;
            for(auto& cut:cuts) check(cut.twice(z,1,0)<=2*(cut.e+cut.d*(a!=0)));
        }
        if(!a){
            ++pencils;
            for(auto& cut:cuts) check(cut.twice(z,1,1)<=2*cut.e);
        }
    });
    check(lines==184756 && pencils==32066);
    std::cout<<"local "<<lines<<' '<<pencils<<'\n';
}
void test(const Count& n,int s) {
    ++profiles;
    Count images[10]{};
    for(int m=1;m<=10;++m){
        auto& p=images[m-1];
        for(int j=1;j<=10;++j) p[residue(j*m)]=n[j];
        if(n<p) return;
    }
    ++classes;
    for(auto& cut:cuts){
        Value rhs=2*(157*cut.e+(49-s)*cut.d);
        for(auto& p:images) if(cut.twice(p,13,3)>rhs) return;
    }
    survivors.push_back(n);
}
int weight(const Count& p){return std::accumulate(p.begin(),p.end(),0);}
void profiles_test(){
    // Join two disjoint alphabets using their two moments, modulo 11.
    Count empty{};
    std::vector<Count> tail[11][11];
    generate(6,11,24,0,0,0,empty,[&](int,int a,int b,const Count& p){
        tail[residue(-a)][residue(-b)].push_back(p);
    });
    generate(1,6,24,0,0,0,empty,[&](int s,int a,int b,const Count& p){
        for(auto& other:tail[a][b]){
            int size=s+weight(other);
            if(size==0 || size>24) continue;
            auto n=p;
            for(int j=6;j<=10;++j)n[j]=other[j];
            test(n,size);
        }
    });
    check(profiles==1083704 && classes==108433 && survivors.size()==7);
    std::sort(survivors.begin(),survivors.end(),[](auto& x,auto& y){
        if(weight(x)!=weight(y))return weight(x)<weight(y);
        return x<y;
    });
    std::cout<<"profiles "<<profiles<<' '<<classes<<' '<<survivors.size()<<'\n';
}
using Mask=__uint128_t;
Mask cell(int p){return Mask(1)<<p;}
int lowest(Mask m){
    unsigned long long low=static_cast<unsigned long long>(m);
    return low?__builtin_ctzll(low):(64+__builtin_ctzll(static_cast<unsigned long long>(m>>64)));
}
int size_mask(Mask m){
    return __builtin_popcountll(static_cast<unsigned long long>(m))
        +__builtin_popcountll(static_cast<unsigned long long>(m>>64));
}
struct Search{
    Count rem;
    int f[121]{};
    int leaves=0;
    void inspect(){
        int row[11]{},col[11]{};
        bool xonly=true,yonly=true,zonly=true;
        for(int p=0;p<121;++p){
            int x=p/11,y=p%11,z=residue(y-x);
            xonly &= f[p]==f[11*x];
            yonly &= f[p]==f[y];
            zonly &= f[p]==f[z];
            int bit=1<<residue(z+f[p]);
            row[x]|=bit;
            col[y]|=bit;
        }
        for(int i=0;i<=10;++i) check(row[i]==2047 && col[i]==2047);
        check(xonly || yonly || zonly);
        check(leaves<3);
        ++leaves;
    }
    void extend(int left,Mask done,Mask row_images,Mask col_images){
        Mask pending=(row_images|col_images)&~done;
        if(size_mask(pending)>left)return;
        if(!left){ inspect();return; }
        Mask options=pending?cell(lowest(pending)):((cell(121)-1)&~done);
        for(;options;options&=options-1){
            int p=lowest(options);
            for(int d=1;d<=10;++d) if(rem[d]) assign(p,d,left,done,row_images,col_images);
        }
    }
    void assign(int p,int d,int left,Mask done,Mask row_images,Mask col_images){
        int x=p/11,y=p%11;
        Mask r=cell(11*x+residue(y+d)),c=cell(11*residue(x-d)+y);
        if((r&row_images)||(c&col_images)) return;
        --rem[d];
        f[p]=d;
        extend(left-1,done|cell(p),row_images|r,col_images|c);
        f[p]=0;
        ++rem[d];
    }
};
int main(){
    for(auto& cut:cuts) cut.read();
    std::string extra;
    check(!(std::cin>>extra));
    local_checks();
    profiles_test();
    int total=0;
    for(auto& n:survivors){
        int origin=0;
        for(int i=1;i<=10;++i) if(n[i] && (!origin || n[i]<n[origin])) origin=i;
        check(origin!=0);
        Search full{n};
        full.assign(0,origin,weight(n),0,0,0);
        std::cout<<weight(n);
        for(int i=1;i<=10;++i) std::cout<<' '<<n[i];
        std::cout<<' '<<full.leaves<<'\n';
        total+=full.leaves;
    }
    check(total==3);
}
