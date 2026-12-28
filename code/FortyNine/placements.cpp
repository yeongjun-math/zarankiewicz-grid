// Test placements on a graph file. Two files also enable small labelled checks on stdin.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Assertions must be enabled
#endif
using namespace std;
using L=long long;
using Vec=vector<int>;
int count1[1024];
Vec lookup[11][11], members[1024];
int pairs(int t){return t*(t-1)/2;}
int pos(int t){return max(0,t);}
int flag(int i){return 1<<i;}
int size1(int s){return count1[s];}
int universe(int n){return flag(n)-1;}
int total(const Vec& v){return accumulate(v.begin(),v.end(),0);}
int mult(const Vec& u,const Vec& v){assert(u.size()==v.size());return inner_product(u.begin(),u.end(),v.begin(),0);}
struct Axis {
    int n, opposite, U, r, k=0, weight=0, fallback=0;
    Vec deg, adj, u, b;
    Axis(int n,int m,int U,string code,string def):n(n),opposite(m),U(U),r(8+U-n) {
        assert(n>0 && n<=10 && U>=0 && U<=2 && r>=0 && r<=2);
        assert((int)code.size()==n && def.at(0)=='X' && def.size()%2==1);
        for(auto it=code.rbegin();it!=code.rend();it++){
            int d=*it-'A';assert(0<=d && d<=m);deg.push_back(d);
        }
        assert(is_sorted(deg.rbegin(),deg.rend()));
        for(int j=1;j<(int)def.size();j+=2){
            u.push_back(def[j]-'0'); b.push_back(def[j+1]-'0');
            assert(u.back()>0 && 0<=b.back() && b.back()<=min(m,8-u.back()));
            weight+=u.back()*b.back(); fallback+=pairs(u.back());k++;
        }
        assert(total(u)==U);
        adj.assign(n,0);
    }
};
struct Record {
    int h,K;
    Axis x,y;
    Record(const Vec& c,string dr,string dc,string qr,string qc):
      h(c[7]),K(2*h+c[6]),x(c[0],c[1],c[3],dr,qr),y(c[1],c[0],c[2],dc,qc){
        assert(total(x.deg)==h && total(y.deg)==h);
        assert(x.weight==c[5] && y.weight==c[4]);
        assert(c[6]==6*(x.U+y.U)+x.r+y.r-x.weight-y.weight);
    }
    void transpose(){
        fill(y.adj.begin(),y.adj.end(),0);
        for(int i=0;i<x.n;i++){
            assert(0<=x.adj[i] && x.adj[i]<=universe(y.n) && size1(x.adj[i])==x.deg[i]);
            for(int j:members[x.adj[i]])y.adj[j]|=flag(i);
        }
        for(int j=0;j<y.n;j++)assert(size1(y.adj[j])==y.deg[j]);
    }
};
// Post-hoc diagnostic markers, never used to restrict the independent acceptance test.
bool sorted_display(const Axis& x,const Axis& y){
    for(int i=1;i<x.n;i++)
        if(x.deg[i-1]==x.deg[i] && x.adj[i-1]>x.adj[i])return false;
    for(int j=1;j<y.n;j++)if(y.deg[j-1]==y.deg[j]){
        for(int row:x.adj)if(bool(row&flag(j))!=bool(row&flag(j-1))){
            if(row&flag(j))return false;
            break;
        }
    }
    return true;
}
struct Candidate {
    int set[2]={0,0};
    int e[10]={}, covered[10]={};
    int loss=0, force=0, cost=0;
    bool twin=true, order=true;
};
// For at most two deficient vertices, use two independent 1-vertex tables, then
// combine. With two footprints, overlap t adds C(t)+t to the deletion cost.
vector<Candidate> census(const Axis& x,const Axis& y){
    int cap=21-7*x.U-x.k+pairs(x.k)-y.fallback;
    if(cap<0)return {};
    int solo[1024]={};
    Vec choices[2]={{0},{0}};
    for(int a=0;a<x.k;a++){
        choices[a].clear();
        for(int s:lookup[y.n][x.b[a]]){
            int z=0;for(int row:x.adj)z+=pairs(size1(s&row));
            solo[s]=z;
            if(z<=cap)choices[a].push_back(s);
        }
    }
    vector<Candidate> out;
    for(int s:choices[0])for(int t:choices[1]){
        int overlap=size1(s&t);
        int d=y.n-size1(s)-size1(t)+solo[s]+solo[t]+pairs(overlap+1);
        if(d>cap)continue;
        Candidate a;
        a.cost=d; a.set[0]=s;a.set[1]=t;
        if(x.k==2 && x.u[0]==x.u[1] && x.b[0]==x.b[1])a.order=s<=t;
        int prev=4;
        for(int j=0;j<y.n;j++){
            int f=bool(s&flag(j)),g=bool(t&flag(j));
            a.covered[j]=f+g;
            if(j && y.adj[j]==y.adj[j-1] && 2*f+g>prev)a.twin=false;
            prev=2*f+g;
        }
        for(int l=0;l<x.k;l++){
            int footprint=a.set[l],free_slots=8-x.u[l]-size1(footprint);
            int never=0;
            for(int i=0;i<x.n;i++){
                int points=size1(x.adj[i]&footprint);
                if(!points)never|=flag(i);
                int charge=points?pairs(points-1):int(free_slots==0);
                a.e[i]+=charge; a.loss+=charge;
            }
            for(int j=0;j<y.n;j++)if(!(footprint&flag(j)))
                a.force=max(a.force,size1(y.adj[j]&never)-2*free_slots);
        }
        out.push_back(a);
    }
    return out;
}
// Exact cost change when column excesses are restored.
bool affordable(const Axis& x,const Axis& y,const Candidate& a,const Vec& other){
    int cost=a.cost+y.fallback;
    for(int j=0;j<y.n;j++)cost+=other[j]*(2-a.covered[j])+pairs(other[j]);
    return cost+7*x.U+x.k-pairs(x.k)<=21;
}
vector<Vec> excess(const Axis& x){
    vector<Vec> ans; Vec r(x.n);
    auto visit=[&](auto&& self,int i,int budget)->void {
        if(i==x.n-1){r[i]=budget;ans.push_back(r);return;}
        for(int t=0;t<=budget;t++){r[i]=t;self(self,i+1,budget-t);}
    };
    visit(visit,0,x.r);
    return ans;
}
struct PairData {
    int Z=0,E=0,P=0;
    Vec credit;
    PairData(const Axis& x,const Axis& y):credit(x.n,0){
        // Accumulate credits at the endpoints and at the unique common neighbour.
        for(int i=0;i<x.n;i++)for(int j=0;j<i;j++){
            int b=size1(x.adj[i]&x.adj[j]);
            if(!b)continue;
            Z+=pairs(b); P++; E+=pairs(b-1);
            credit[i]+=max(b,2)-1; credit[j]+=max(b,2)-1;
        }
        for(int i=0;i<y.n;i++)for(int j=0;j<i;j++){
            int s=y.adj[i]&y.adj[j];
            if(size1(s)==1)credit[members[s].front()]++;
        }
    }
};
Vec raw(const Axis& x,const Axis& y,const Vec& own,const Vec& other,const Candidate& incoming){
    // Count all other-row visits through the 9+own[i] neighbours, then subtract 57.
    Vec base(x.n);
    for(int i=0;i<x.n;i++)base[i]=7*(9+own[i])-57;
    for(int j=0;j<y.n;j++)for(int i:members[y.adj[j]])base[i]+=1+other[j];
    for(int l=0;l<y.k;l++)for(int i:members[incoming.set[l]])base[i]-=y.u[l];
    return base;
}
Vec lift(Vec v,const Candidate& a){
    for(int i=0;i<(int)v.size();i++)v[i]+=a.e[i];
    return v;
}
int shortfall(const Vec& a,const PairData& p){
    int d=0;for(int i=0;i<(int)a.size();i++)d+=pos(a[i]-p.credit[i]);
    return d;
}
Vec selection(const Axis& x,bool aux){
    int active=0,big=0,all=universe(x.n);Vec v={all};
    for(int i=0;i<x.n;i++){
        if(x.deg[i])active|=flag(i);
        if(x.deg[i]>=2)big|=flag(i);
    }
    v.push_back(all^active);
    if(aux){
        for(int s=big;s;s=(s-1)&big)v.push_back(all^s);
    } else {
        for(int i:members[active])v.push_back(all^flag(i));
        int prefix=0;for(int i:members[big]){prefix|=flag(i);v.push_back(all^prefix);}
    }
    sort(v.rbegin(),v.rend());v.erase(unique(v.begin(),v.end()),v.end());return v;
}
// Count all supported pairs by forming the cliques generated by individual opposite vertices.
int support(const Axis& y,int I,int J){
    int neighbours[10]={};
    for(int j:members[J]){
        int s=y.adj[j]&I;
        for(int i:members[s])neighbours[i]|=s&universe(i);
    }
    int sum=0;for(int z:neighbours)sum+=size1(z);
    return sum;
}
int sumAt(const Vec& v,int I){int z=0;for(int i:members[I])z+=v[i];return z;}
// Count only losses not included in the lifted values. For every forced rectangle, inspect its four vertices.
int remainder(const Axis& x,const Candidate& a,int I,int J){
    int charge=0;
    for(int l=0;l<x.k;l++){
        int s=a.set[l],free_slots=8-x.u[l]-size1(s),unmet=0;
        for(int i=0;i<x.n+l;i++){
            int other=i<x.n?x.adj[i]:a.set[i-x.n];
            int both=other&s;
            int taken=(i<x.n && (I&flag(i)))?1:0;
            if(taken && !both)unmet++;
            for(int j:members[both])for(int k:members[both&universe(j)])
                charge+=pos(2-taken-int(bool(J&flag(j)))-int(bool(J&flag(k))));
        }
        if(free_slots>0)charge+=pos(unmet-7*free_slots);
    }
    return charge;
}
int edgecost(const Axis& x,const Axis& y,int I,int J,const Vec& a){
    int cost=0;
    for(int i:members[I]){
        int local=0,s=x.adj[i]&J,z=size1(s);
        for(int j:members[s])local+=pos(7-z-size1(y.adj[j]&I));
        int g=max({0,5*z-2*a[i],5*z-pairs(z)-a[i],a[i]-size1(I)+1-pairs(z)});
        cost+=max(g,local);
    }
    return cost;
}
bool subsets(const Axis& x,const Axis& y,const Candidate& q,const Candidate& p,
             const Vec& a,const Vec& b,bool aux){
    Vec X=selection(x,aux),Y=selection(y,aux);
    for(int I:X)for(int J:Y){
        int M=sumAt(a,I)+sumAt(b,J)-96;
        int cap=support(y,I,J)+support(x,J,I);
        if(M+remainder(x,q,I,J)+remainder(y,p,J,I)>cap)return false;
        if(!aux){
            int h=0;for(int i:members[I])h+=size1(x.adj[i]&J);
            if(2*M+max(edgecost(x,y,I,J,a),edgecost(y,x,J,I,b))>5*h)return false;
        }
    }
    return true;
}
struct Counts {
    L input=0,graphs=0,both=0,rawPairs=0,combinations=0,after2=0,left=0;
    L sortedBoth=0,sortedPairs=0,sortedAfter2=0,sortedLeft=0;
    L auxGraphs=0,auxExcess=0,auxPairs=0,auxD=0,auxS=0,auxCover=0;
    map<pair<int,string>,L> examples;
    void show(const string& name)const{
        cout<<name<<" input="<<input<<" graphs="<<graphs<<" weakD="<<both<<" nominal="<<rawPairs
            <<" placed="<<combinations<<" budget="<<after2<<" leaves="<<left<<'\n';
        if(auxGraphs)cout<<" auxiliary original-order diagnostic graphs="<<auxGraphs<<" slack="<<auxExcess
           <<" pairs="<<auxPairs<<" D="<<auxD<<" S="<<auxS<<" cover="<<auxCover<<'\n';
        else cout<<" original-order diagnostic weakD="<<sortedBoth<<" placed="<<sortedPairs
           <<" budget="<<sortedAfter2<<" leaves="<<sortedLeft<<'\n';
        for(auto& [k,v]:examples)cout<<"  line="<<k.first<<" case="<<k.second<<" multiplicity="<<v<<'\n';
        cout.flush();
    }
};
string classify(const Axis& x,const Axis& y,const Candidate& q,const Candidate& p,int h,int slack){
    if(h==10 && x.n==9 && y.n==9){
        assert(slack==0);
        for(auto e:{make_pair(&x,&p),make_pair(&y,&q)}){
            const Axis& A=*e.first; int s=e.second->set[0];
            assert(A.U==1 && A.deg==Vec({5,1,1,1,1,1,0,0,0}));
            assert(A.adj[0]==62 && A.adj[1]==1 && A.adj[2]==1 && A.adj[3]==1 && A.adj[4]==1 && A.adj[5]==1);
            assert((s&449)==449 && size1(s&62)==2);
        }
        return "10B";
    }
    if(h==10 || h==11){
        if(x.deg[0]<5){assert(y.deg[0]>=5);return classify(y,x,p,q,h,slack);}
        if(h==10){
            assert(slack==2 && x.n==8 && y.n==9 && !x.U && y.U==1);
            assert(x.deg[0]==5 && x.deg[1]==5 && size1(x.adj[0]&x.adj[1])==1);
            assert(size1(p.set[0])==7 && (p.set[0]&3)==3);
            return "10A";
        }
        assert(slack==3 && x.n==9 && y.n==9 && x.U==1 && y.U==1);
        assert(x.deg[0]==6 && x.deg[1]==5 && size1(x.adj[0]&x.adj[1])==2);
        assert(size1(x.adj[0]&q.set[0])==4 && size1(x.adj[1]&q.set[0])==2);
        assert((p.set[0]&3)==2 && size1(p.set[0])==6);
        return "11";
    }
    assert(x.n==8 && y.n==8 && !x.U && !y.U && !slack);
    if(h==21 || h==24){
        for(auto A:{&x,&y}){
            for(int i=0;i<8;i++)assert(A->deg[i]==(3*i<h?3:0));
        }
        assert(PairData(x,y).Z==0);
        return to_string(h);
    }
    assert(h==26 && PairData(x,y).Z==6);
    bool found=false;
    for(int i=0;i<x.n;i++)for(int j:members[x.adj[i]])
        if(min(x.deg[i],y.deg[j])==1 && max(x.deg[i],y.deg[j])==5)found=true;
    assert(found);return "26";
}
L rawSide(const Axis& x){
    L t=1;for(int b:x.b)t*=lookup[x.opposite][b].size();return t;
}
L twinSide(const Axis& x,const Axis& y){
    Vec sides[2]={{0},{0}};
    for(int a=0;a<x.k;a++)sides[a]=lookup[y.n][x.b[a]];
    L n=0;
    for(int s:sides[0])for(int t:sides[1]){
        int j=1;
        for(;j<y.n;j++)if(y.adj[j]==y.adj[j-1]){
            int mask=flag(j);
            if(2*int(bool(s&mask))+int(bool(t&mask))>2*int(bool((s<<1)&mask))+int(bool((t<<1)&mask)))break;
        }
        if(j==y.n)n++;
    }
    return n;
}
void audit(Record& r,Counts& c,int line,bool direct){
    r.transpose();
    Axis& x=r.x;Axis& y=r.y;
    const bool aux=direct && (x.deg[0]>y.deg[0]?sorted_display(y,x):sorted_display(x,y));
    c.graphs++; c.auxGraphs+=aux;
    auto rows=excess(x),cols=excess(y);
    c.rawPairs+=rawSide(x)*rawSide(y)*rows.size()*cols.size();
    PairData l(x,y),t(y,x);assert(l.Z==t.Z);
    int P=l.P+t.P;
    auto Q=census(x,y),U=census(y,x);
    if(!Q.empty() && !U.empty()){
        c.both++;
        auto marked=[](const auto& a){return a.order && a.twin;};
        bool sorted=any_of(Q.begin(),Q.end(),marked) && any_of(U.begin(),U.end(),marked);
        assert(sorted);c.sortedBoth++;
    }
    L auxN=aux?twinSide(x,y)*twinSide(y,x):0;
    for(auto& R:rows)for(auto& S:cols){
        int K=r.K+mult(R,x.deg)+mult(S,y.deg);
        int slack=P-K;
        if(slack<0)continue;
        if(aux){c.auxExcess++;c.auxPairs+=auxN;}
        int top=48+l.Z-K-2*(l.E+t.E);
        vector<const Candidate*> left,right;
        for(auto& q:Q)if(affordable(x,y,q,S) && ((aux && q.twin) || (q.force<=slack && q.loss<=slack)))left.push_back(&q);
        for(auto& p:U)if(affordable(y,x,p,R) && ((aux && p.twin) || (p.force<=slack && p.loss<=slack)))right.push_back(&p);
        for(auto pq:left)for(auto pp:right){
            auto& q=*pq; auto& p=*pp;
            bool covered=max(q.force,p.force)<=slack;
            bool tagged=q.twin && p.twin && q.order && p.order;
            if(aux && q.twin && p.twin){
                c.auxD++;
                auto a=lift(raw(x,y,R,S,p),q),b=lift(raw(y,x,S,R,q),p);
                if(subsets(x,y,q,p,a,b,true)){c.auxS++; c.auxCover+=covered;}
            }
            if(top<0 || !covered || max(q.loss,p.loss)>slack)continue;
            c.combinations++;c.sortedPairs+=tagged;
            if(q.loss+p.loss>slack)continue;
            Vec a=lift(raw(x,y,R,S,p),q),b=lift(raw(y,x,S,R,q),p);
            assert(total(a)+total(b)-96==K+q.loss+p.loss);
            if(shortfall(a,l)+shortfall(b,t)>2*(top-q.loss-p.loss))continue;
            c.after2++; c.sortedAfter2+=tagged;
            if(!subsets(x,y,q,p,a,b,false))continue;
            c.left++;c.sortedLeft+=tagged;
            assert(!x.r && !y.r);
            c.examples[{line,classify(x,y,q,p,r.h,slack)}]++;
        }
    }
}
// Labelled graph enumeration for h=10,11,12. No symmetry inequalities.
void generate(Record& r,Counts& c,int line){
    Vec need=r.y.deg;
    auto visit=[&](auto&& self,int i)->void {
        if(i==r.x.n){assert(total(need)==0);audit(r,c,line,true);return;}
        int must=0,may=0;
        for(int j=0;j<r.y.n;j++){
            int t=need[j];
            if(t<0 || t>r.x.n-i)return;
            if(t)may|=flag(j);
            if(t==r.x.n-i)must|=flag(j);
        }
        for(int s:lookup[r.y.n][r.x.deg[i]])if((s&must)==must && (s&may)==s){
            r.x.adj[i]=s;
            for(int j:members[s])need[j]--;
            self(self,i+1);
            for(int j:members[s])need[j]++;
        }
    };
    visit(visit,0);
}
void readall(istream& in,Counts* c,bool direct){
    string line;int index=0;
    while(getline(in,line)){
        ++index;istringstream f(line);
        Vec z(8); for(int& v:z){f>>v;assert(f);}
        int h=z[7];if(direct && (h<10 || h>12))continue;
        string dr,dc,q,p;
        f>>dr>>dc>>q>>p;assert(f);Record r(z,dr,dc,q,p);
        if(direct){
            auto& t=c[h-10];t.input++;generate(r,t,int(t.input));
        }else{
            c->input++;
            for(int& s:r.x.adj){
                char delim;f>>s>>delim;assert(f && delim==',');
            }
            audit(r,*c,index,false);
        }
        string extra;assert(!(f>>extra));
    }
}
int main(int argc,char** argv){
    assert(argc==3 || argc==2);
    for(int n=0;n<=10;n++)for(int s=0;s<=universe(n);s++){
        if(n==10)for(int i=0;i<n;i++)if(s&flag(i))members[s].push_back(i);
        count1[s]=__builtin_popcount(unsigned(s));
        lookup[n][size1(s)].push_back(s);
    }
    if(argc==2){
        Counts c;ifstream f(argv[1]);assert(f);readall(f,&c,false);
        c.show("external");return 0;
    }
    for(int k=1;k<=2;k++){
        Counts c;ifstream f(argv[k]);assert(f);readall(f,&c,false);
        c.show(k==1?"main":"cross");
        assert(c.left==174 && c.examples.size()==8);
        assert(c.combinations==(k==1?1724106:1717517) && c.after2==(k==1?186056:186329));
        assert(c.input==(k==1?1522:1545) && c.sortedBoth==(k==1?345:350));
        assert(c.sortedPairs==(k==1?2837:2785) && c.sortedAfter2==(k==1?182:184) && c.sortedLeft==8);
    }
    Counts c[3];readall(cin,c,true);
    for(int j=0;j<3;j++)c[j].show("direct h="+to_string(10+j));
    assert(c[0].input==190 && c[1].input==260 && c[2].input==257);
    assert(c[0].graphs==7324 && c[1].graphs==9522 && c[2].graphs==16850);
    assert(c[0].left==520 && c[1].left==4410 && c[2].left==0);
    assert(c[0].auxGraphs==141 && c[0].auxExcess==107 && c[0].auxPairs==468922 && c[0].auxD==2621 && c[0].auxS==18 && c[0].auxCover==5);
    assert(c[1].auxGraphs+c[2].auxGraphs==480 && c[1].auxPairs+c[2].auxPairs==8189287
           && c[1].auxD+c[2].auxD==28166 && c[1].auxS+c[2].auxS==18 && c[1].auxCover+c[2].auxCover==18);
}
