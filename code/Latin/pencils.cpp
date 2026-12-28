// Exact cover of two pencils in order 12. No solver, external tables or floating point.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;

using Bits = __uint128_t;
using Word = uint64_t;
using Line = array<unsigned char,12>;   // column of each row
using Action = array<unsigned char,144>;
using Square = array<int,144>;
constexpr Bits bit(int x){ return Bits(1) << x; }
int first(Bits w) {
    return Word(w) ? __builtin_ctzll(Word(w)) : 64 + __builtin_ctzll(Word(w>>64));
}
void require(bool b, const char* msg){ if(!b) throw runtime_error(msg); }
void bump(Word& a, unsigned n=1){
    require(n<=numeric_limits<Word>::max()-a, "counter overflow");
    a += n;
}
int point(const Line& l, int r){ return 12*r+l[r]; }
bool contains(const Line& l, int v){ return l[v/12]==v%12; }
Word index_of(const Line& l) {
    Word u=0;
    for(int c:l) u=(u<<4)+c;
    return u;
}
int common(const Line& a, const Line& b){
    int s=0;
    for(int r=0;r<12;++r) s += a[r]==b[r];
    return s;
}
bool separate(const Square& a,int u,int v) {
    return u/12!=v/12 && u%12!=v%12 && a[u]!=a[v];
}

// Enumerate all transversals of a validated Latin square.
vector<Line> transversals(const Square& a){
    for(int i=0;i<12;++i) {
        unsigned x=0,y=0;
        for(int j=0;j<12;++j){
            require(a[12*i+j]>=0 && a[12*i+j]<12,"bad symbol");
            x |= 1u<<a[12*i+j];
        }
        require(x==4095,"repeated symbol in row");
        for(int j=0;j<12;++j){
            require(a[12*j+i]>=0 && a[12*j+i]<12,"bad symbol");
            y |= 1u<<a[12*j+i];
        }
        require(y==4095,"repeated symbol in column");
    }
    Line t{};
    vector<Line> result;
    auto visit=[&](auto&& self,int r,int cols,int symbols)->void{
        if(r==12){ result.push_back(t); return; }
        for(int opts=cols;opts;opts&=opts-1){
            int j=__builtin_ctz(opts), s=1<<a[12*r+j];
            if(symbols&s) {
                t[r]=j;
                self(self,r+1,cols^(1<<j),symbols^s);
            }
        }
    };
    visit(visit,0,4095,4095);
    require(result.size()<1000000,"unexpected transversal count");
    return result;
}

// A side consists of 11-point subsets encoded on a common ground set.
struct Side {
    Bits universe;
    vector<int> global;
    vector<Bits> sets;
    vector<array<uint8_t,11>> positions;
    int depth;
    Side(const Square& a,const vector<Line>& lines,int x,int u,
         const vector<bool>& keep){
        depth = (u<0 ? 10 : 9);
        int m=0, rank[144];
        for(int i=0;i<144;++i) {
            rank[i] = (separate(a,x,i) && (u<0||!contains(lines.at(u),i)))?m++:-1;
        }
        require(m==depth*11,"incorrect pencil size");
        universe=bit(m)-1;
        for(int j=0;j<(int)lines.size();++j){
            if(!keep.at(j)||!contains(lines[j],x))continue;
            if(u>=0 && common(lines[u],lines[j])!=1)continue;
            array<uint8_t,11> row{};
            Bits v=0; int n=0;
            for(int r=0;r<12;++r)if(r!=x/12){
                int i=rank[point(lines[j],r)];
                require(i>=0,"line uses covered pair");
                row.at(n++)=i; v |= bit(i);
            }
            global.push_back(j); sets.push_back(v); positions.push_back(row);
        }
    }
    int rare(Bits need,const int* ids,int n)const{
        int weight[110]={};
        for(int i=0;i<n;++i) for(int x:positions[ids[i]]) ++weight[x];
        int best=first(need);
        for(Bits v=need;v;v&=v-1){
            int x=first(v);
            if(weight[x]<weight[best])best=x;
        }
        return best;
    }
};

// A small independent exact-cover test for the second pencil.
bool covers(const Bits* candidates,int n,Bits need,int depth,vector<Bits>* scratch){
    if(!need)return true;
    if(n<depth)return false;
    Bits seen=0,many=0;
    for(int i=0;i<n;++i){
        many |= seen&candidates[i]; seen |= candidates[i];
    }
    if(seen!=need)return false;
    Bits distinct=seen^many;
    Bits pivot=bit(first(distinct?distinct:need));
    for(int i=0;i<n;++i)if(candidates[i]&pivot){
        auto& child=scratch[depth-1];
        child.clear();
        for(int j=0;j<n;++j)if(!(candidates[i]&candidates[j]))child.push_back(candidates[j]);
        if(covers(child.data(),int(child.size()),need^candidates[i],depth-1,scratch))return true;
    }
    return false;
}
struct Search {
    const Side& a;
    const Side& b;
    int words;
    vector<Word> agree;
    vector<int> bounds;
    array<vector<int>,11> lists;
    array<vector<Bits>,11> qrows;
    array<int,10> chosen{};
    Word pencils=0, available=0;

    Search(const Side& left,const Side& right,const vector<Line>& all):
          a(left),b(right),words((b.global.size()+63)/64),
          agree(a.global.size()*size_t(words)),bounds(a.global.size(),int(a.global.size())){
        for(auto& v:lists)v.resize(a.global.size());
        iota(lists[a.depth].begin(),lists[a.depth].end(),0);
        // For each block of 64 second-side lines, count hits up to two in parallel.
        vector<Word> hit(144*words);
        for(int j=0;j<(int)b.global.size();++j)for(int r=0;r<12;++r)
            hit[point(all[b.global[j]],r)*words+(j>>6)] |= Word(1)<<(j%64);
        for(int i=0;i<(int)a.global.size();++i){
            const Line& l=all[a.global[i]];
            for(int j=0;j<words;++j){
                Word once=0,twice=0;
                for(int r=0;r<12;++r){
                    Word h=hit[point(l,r)*words+j];
                    twice|=once&h;
                    once|=h;
                }
                Word mask=~twice;
                if(j==words-1 && b.global.size()%64)
                    mask &= (Word(1)<<(b.global.size()%64))-1;
                agree[size_t(i)*words+j]=mask;
            }
        }
    }
    void inspect(){
        bump(pencils);
        auto& eligible=qrows[b.depth]; eligible.clear();
        array<const Word*,10> row;
        if(!words)return;
        for(int i=0;i<a.depth;++i)row[i]=&agree[size_t(chosen[i])*words];
        for(int w=0;w<words;++w){
            Word keep=~Word(0);
            for(int i=0;i<a.depth;++i)keep&=row[i][w];
            for(;keep;keep&=keep-1)eligible.push_back(b.sets[64*w+__builtin_ctzll(keep)]);
        }
        bump(available,unsigned(eligible.size()));
        require(!covers(eligible.data(),int(eligible.size()),b.universe,b.depth,qrows.data()),
                "compatible pair of pencils found");
    }
    void enumerate(Bits need,int left,int n){
        if(n<left)return;
        auto* ids=lists[left].data();
        if(left==1){
            for(int i=0;i<n;++i)if(a.sets[ids[i]]==need){chosen[0]=ids[i];inspect();}
            return;
        }
        // Choose an uncovered element. For shorter lists, first check low multiplicities.
        Bits pivot=0;
        if(n<=64){
            Bits x=0,y=0,z=0;
            for(int i=0;i<n;++i){
                Bits v=a.sets[ids[i]];
                z |= y&v; y |= x&v; x |= v;
            }
            if(x!=need)return;
            if(y!=x)pivot=bit(first(x^y));
            else if(z!=x)pivot=bit(first(x^z));
            else if(n<=36)pivot=bit(first(need));
        }
        if(!pivot)pivot=bit(a.rare(need,ids,n));
        auto* dst=lists[left-1].data();
        for(int i=0;i<n;++i){
            int k=ids[i]; Bits v=a.sets[k];
            if(!(pivot&v))continue;
            int m=0;
            for(int j=0;j<n;++j){
                int t=ids[j]; dst[m]=t;
                m+=!(v&a.sets[t]);
            }
            chosen[left-1]=k;
            enumerate(need^v,left-1,m);
        }
    }
    void run(int anchor){
        int n=int(a.sets.size());
        if(anchor<0){enumerate(a.universe,a.depth,n);return;}
        auto& dst=lists[a.depth-1];
        for(int i=0;i<n;++i){
            Bits v=a.sets[i];
            if(!(v&bit(anchor))||bounds[i]<i)continue;
            int m=0;
            for(int j=0;j<n;++j)if(bounds[j]>=i&&!(v&a.sets[j]))dst[m++]=j;
            chosen[a.depth-1]=i;
            enumerate(a.universe^v,a.depth-1,m);
        }
    }
};

int add(int i,int j){return (i/3^j/3)*3+(i+j)%3;}
int neg(int i){return (i/3)*3+(12-i)%3;}
int profile(const Line& t){
    array<int,3> n{};
    for(int i=0;i<12;++i) ++n[(12+i-t[i])%3];
    sort(n.rbegin(),n.rend());
    for(int k:n)require(k%3==0,"colour multiplicity");
    return (100*n[0]+10*n[1]+n[2])/3;
}
Line map_line(const Line& l,const Action& g){
    Line o{};
    for(int r=0;r<12;++r){
        int j=g[point(l,r)];
        o[j/12]=j%12;
    }
    return o;
}
vector<Action> abelian_group(){
    vector<Action> actions;
    array<int,3> order{0,1,2};
    do{
        array<int,4> perm{0,1,2,3};
        do{
            for(int sign:{1,2})for(int shift=0;shift<144;++shift){
                Action m{};
                for(int p=0;p<144;++p) {
                    int c[]={p/12,p%12,neg(add(p/12,p%12))};
                    auto coord=[&](int k,int plus){
                        int a=c[order[k]];
                        return add(3*perm[a/3]+(a*sign)%3,plus);
                    };
                    m[p]=12*coord(0,shift/12)+coord(1,shift%12);
                }
                actions.push_back(m);
            }
        }while(next_permutation(perm.begin()+1,perm.end()));
    }while(next_permutation(order.begin(),order.end()));
    return actions;
}

// Three independent orbit seeds, used with multiplicities.
void fraction(const vector<Action>& acts,const unordered_map<Word,int>& index,
              const vector<Line>& lines,const Square& a){
    vector<int> w(lines.size());
    int pair_sum[144][144]={};
    for(string s:{"012679AB5834","03627B85A194","03726B9485A1"}){
        Line l{};
        for(int i=0;i<12;++i)l[i]=s[i]>='A'?s[i]-'A'+10:s[i]-'0';
        for(const auto& g:acts)
            w[index.at(index_of(map_line(l,g)))]+=(s[2]=='6'?3:1);
    }
    int size=0;
    for(int j=0;j<(int)lines.size();++j)if(w[j]){
        ++size;
        require(profile(lines[j])<=220,"wrong profile");
        for(int x=0;x<12;++x)for(int y=x+1;y<12;++y)
            pair_sum[point(lines[j],x)][point(lines[j],y)]+=w[j];
    }
    require(size==17280,"fractional support");
    for(int x=0;x<144;++x)for(int y=x+1;y<144;++y)
        require(pair_sum[x][y]==432*separate(a,x,y),"incorrect weight");
}

void abelian(int branch){
    Square a;
    for(int i=0;i<144;++i)a[i]=add(i/12,i%12);
    auto lines=transversals(a);
    require(lines.size()==198144,"wrong group count");
    auto actions=abelian_group();
    unordered_map<Word,int> index;
    for(int j=0;j<(int)lines.size();++j)
        require(index.emplace(index_of(lines[j]),j).second,"duplicate line");
    fraction(actions,index,lines,a);
    // Choice of a pair on each representative only affects the running time.
    const int select[][3]={
        {240,125,27},{253,27,0},{229,0,27},{2298,106,0},{2367,15,31},
        {220,98,0},{2304,0,15},{2285,0,15},{2349,0,15},{222,27,0},
        {2387,15,0},{219,107,0},{9,69,76},{46,0,13},{2284,0,71},
        {22,42,0},{2474,0,15},{1,112,125},{4,0,13},{0,0,13},
        {16,26,0},{565,29,0},{574,13,0},{4213,0,16}};
    require(branch>=0&&branch<24,"bad orbit");
    auto [u,p,q]=select[branch];
    vector<int> which(lines.size(),-1);
    vector<Action> stab;
    for(int i=0;i<24;++i){
        int seed=select[i][0];
        for(const Action& g:actions){
            int v=index.at(index_of(map_line(lines.at(seed),g)));
            require(which[v]<0||which[v]==i,"overlapping orbits");
            which[v]=i;
            if(i==branch&&v==u&&g[p]==p)stab.push_back(g);
        }
    }
    vector<bool> keep(lines.size());
    for(int j=0;j<(int)lines.size();++j){
        int t=which[j];
        require((t<0)==(profile(lines[j])==211),"orbit cover");
        if(t>=0)require((t>=19)==(profile(lines[j])==400),"orbit type");
        keep[j]=branch>=19||t<0||(t<19&&t>=branch);
    }
    require(p!=q&&contains(lines[u],p)&&contains(lines[u],q),"bad pair");
    Side left(a,lines,p,u,keep), right(a,lines,q,u,keep);
    Search visit(left,right,lines);
    int anchor=left.rare(left.universe,visit.lists[left.depth].data(),int(left.sets.size()));
    vector<int> inverse(lines.size(),-1);
    for(int i=0;i<(int)left.global.size();++i)inverse[left.global[i]]=i;
    for(int j=0;j<(int)left.global.size();++j)for(const Action& g:stab){
        Line image=map_line(lines[left.global[j]],g);
        int k=inverse[index.at(index_of(image))];
        require(k>=0,"image missing");
        if(left.sets[k]&bit(anchor))visit.bounds[j]=min(visit.bounds[j],k);
    }
    visit.run(anchor);
    cout<<"G "<<branch<<' '<<u<<' '<<profile(lines[u])<<' '<<count(which.begin(),which.end(),branch)
        <<' '<<stab.size()<<' '<<visit.pencils<<' '<<visit.available<<'\n';
}
// Binary rank of the 7,920 by (number of transversals) pair matrix.
// Reduce each incoming column in 4-bit chunks. A chunk's dictionary
// represents all sums of its pivots by their distinct 4-bit projections.
int binary(const Square& a, const vector<Line>& lines){
    constexpr int dim=7920, words=(dim+63)/64;
    using Vec=array<Word,words>;
    int id[144][144]={}, next=0;
    for(int i=0;i<144;++i)for(int j=i+1;j<144;++j)
        if(separate(a,i,j))id[i][j]=next++;
    require(next==dim,"number of uncovered pairs");
    struct Block{
        array<int,16> reduce{};
        array<int,16> index{};
        vector<int> sums{0};
    };
    vector<Block> table(dim/4);
    vector<Vec> span(1);
    int rank=0;
    auto insert=[&](Vec v)->bool{
        for(int j=0;j<dim/4;++j){
            int base=j/16, shift=4*(j%16);
            auto& b=table[j];
            int x=int((v[base]>>shift)&15);
            if(!x)continue;
            int reduce=b.reduce[x];
            if(reduce){
                const auto& d=span[b.index[reduce]];
                for(int k=base;k<words;++k)v[k]^=d[k];
                x^=reduce;
            }
            if(x==0)continue;
            int bit=x&-x;
            for(int i=0;i<16;++i)if((i^b.reduce[i])&bit)b.reduce[i]^=x;
            int n=int(b.sums.size());
            for(int i=0;i<n;++i){
                int y=b.sums[i]; Vec sum=v;
                for(int k=base;k<words;++k)sum[k]^=span[b.index[y]][k];
                b.index[x^y]=int(span.size());
                span.push_back(sum);
                b.sums.push_back(x^y);
            }
            return true;
        }
        return false;
    };
    for(auto& t:lines){
        Vec v{};
        for(int r=0;r<12;++r)for(int s=r+1;s<12;++s){
            int p=id[point(t,r)][point(t,s)];
            v[p/64] |= Word(1)<<(p%64);
        }
        rank+=insert(v);
    }
    Vec target{};
    for(int r=0;r<dim;++r)target[r/64]|=Word(1)<<(r%64);
    require(!insert(target),"inconsistent binary system");
    return rank;
}

// The 4--7 coordinate test outputs the sole nontrivial residual matrix
// to the Python driver for a separate uncompressed elimination.
void more(){
    array<array<int,7>,144> data;
    for(auto& r:data)for(int& x:r)
        require(bool(cin>>x) && x>=0 && x<12,"incomplete or malformed net");
    string extra;require(!(cin>>extra),"spurious tokens after net");
    for(int i=0;i<7;++i)for(int j=0;j<i;++j){
        bitset<144> seen;
        for(auto& r:data)seen.set(12*r[i]+r[j]);
        require(seen.all(),"coordinate pair");
    }
    int holes=0,full=0;
    for(int m=0;m<128;++m){
        if(__builtin_popcount(m)<4)continue;
        int f=__builtin_ctz(m);
        array<vector<int>,12> by_first;
        array<Bits,144> coord{};
        for(int i=0;i<144;++i){
            by_first[data[i][f]].push_back(i);
            for(int k=0;k<7;++k)if((m>>k)&1)coord[i]|=bit(12*k+data[i][k]);
        }
        vector<array<int,12>> candidates;
        array<int,12> line;
        auto dfs=[&](auto&& self,int j,Bits used)->void{
            if(j==12){ candidates.push_back(line);return; }
            for(int x:by_first[j])if(!(coord[x]&used)){
                line[j]=x;
                self(self,j+1,used|coord[x]);
            }
        };
        dfs(dfs,0,0);
        bool covered[144][144]={};
        for(const auto& t:candidates)for(int i:t)for(int j:t)covered[i][j]=true;
        bool hole=false;
        for(int i=0;i<144;++i)for(int j=0;j<i;++j)
            hole|=!(coord[i]&coord[j])&&!covered[i][j];
        if(hole){++holes;continue;}
        require(m==43 && candidates.size()==576,"unexpected pair cover");
        ++full;
        for(auto& v:candidates){
            for(int i:v)cout<<i<<' ';
            cout<<'\n';
        }
    }
    require(holes==63&&full==1,"unexpected classification");
}

void generic(const string& key){
    Square a{};
    for(int& x:a)require(bool(cin>>x),"missing table entry");
    string extra; require(!(cin>>extra),"extra table entries");
    auto lines=transversals(a);
    if(key=="rank"){ cout<<binary(a,lines)<<endl;return; }
    vector<bool> keep(lines.size(),true);
    Word total=0,choices=0;
    int jobs=0;
    auto check=[&](int p,int q,int u) {
        require(p!=q && ((u<0 && !separate(a,p,q))||
          (u>=0 && contains(lines.at(u),p) && contains(lines.at(u),q))),"bad pencil base");
        Side left(a,lines,p,u,keep), right(a,lines,q,u,keep);
        Search solver(left,right,lines);
        solver.run(-1);
        require(solver.pencils<=numeric_limits<Word>::max()-total &&
                solver.available<=numeric_limits<Word>::max()-choices,"overflow");
        total+=solver.pencils; choices+=solver.available; ++jobs;
    };
    if(key=="A4" || key=="D12") {
        int inv[12];
        for(int i=0;i<12;++i){
            require(a[12*i]==i && a[i]==i,"missing identity");
            for(int j=0;j<12;++j){
                if(!a[12*i+j])inv[i]=j;
                for(int k=0;k<12;++k)require(a[12*a[12*i+j]+k]==a[12*i+a[12*j+k]],"not associative");
            }
        }
        vector<Action> maps;
        for(int z=0;z<24;++z) {
            Action m{};
            for(int p=0;p<144;++p){
                int i=p/12,j=p%12;
                if(z==0)m[p]=12*j+inv[a[p]];
                if(z==1)m[p]=12*inv[j]+inv[i];
                if(z>=2&&z<=12)m[p]=12*a[(z-1)*12+i]+j;
                if(z>=13)m[p]=12*i+a[12*j+z-12];
            }
            bitset<144> seen;
            for(int p=0;p<144;++p){
                seen.set(m[p]);
                for(int q=0;q<p;++q)
                    require(separate(a,p,q)==separate(a,m[p],m[q]),"bad action");
            }
            require(seen.all(),"noninvertible action");
            maps.push_back(m);
        }
        unordered_map<Word,int> ids;
        for(int i=0;i<(int)lines.size();++i)ids.emplace(index_of(lines[i]),i);
        vector<bool> done(lines.size());
        for(int u=0;u<(int)lines.size();++u)if(!done[u]){
            vector<int> reached{u}; done[u]=true;
            for(size_t i=0;i<reached.size();++i)for(const auto& g:maps){
                int j=ids.at(index_of(map_line(lines[reached[i]],g)));
                if(!done[j]){reached.push_back(j); done[j]=true;}
            }
            check(point(lines[u],0),point(lines[u],1),u);
        }
    }else if(key=="135"){
        // Ternary sum modulo 3 of the three old symbols.
        int label[144], group[3][12]={};
        for(int v=0;v<144;++v){
            label[v]=((v/12)/4+(v%12)/4+a[v]/4)%3;
            require(label[v]<=1,"not bicoloured");
            group[0][v/12]+=label[v]; group[1][v%12]+=label[v]; group[2][a[v]]+=label[v];
        }
        for(auto& g:group)for(int n:g) require(n==6,"unbalanced old line");
        int mono=0;
        for(int i=0;i<(int)lines.size();++i){
            int n=0;
            for(int r=0;r<12;++r)n+=label[point(lines[i],r)];
            require(n==0||n==6||n==12,"bad colour profile");
            keep[i]=n==6; mono+=!keep[i];
        }
        require(mono==1296,"wrong number of monochromatic lines");
        unordered_map<Word,int> mono_ids;
        for(int j=0;j<(int)lines.size();++j)if(!keep[j])
            mono_ids.emplace(index_of(lines[j]),j);
        vector<bool> covered=keep;
        vector<Action> shifts;
        for(int s=0;s<12;++s)for(int t=0;t<12;++t){
            int sign=((s^t)&1)?2:1;
            auto move=[&](int d,int x){
                return (x%4 ^ d%4)+4*((sign*(x/4)+d/4)%3);
            };
            Action m;
            for(int v=0;v<144;++v)m[v]=12*move(s,v/12)+move(t,v%12);
            bitset<144> used;
            for(int v=0;v<144;++v){
                used.set(m[v]);
                for(int w=0;w<v;++w)require(separate(a,v,w)==separate(a,m[v],m[w]),"invalid shift");
            }
            require(used.all(),"nonpermutation");
            shifts.push_back(m);
        }
        for(int i=0;i<(int)lines.size();++i)if(!covered[i]){
            for(const auto& g:shifts)covered[mono_ids.at(index_of(map_line(lines[i],g)))]=true;
            check(point(lines[i],0),point(lines[i],1),i);
        }
    }else{
        array<int,144> load{};
        for(const auto& t:lines)for(int i=0;i<12;++i)++load[point(t,i)];
        int p=int(min_element(load.begin(),load.end())-load.begin());
        check(p,12*(p/12)+(p+1)%12,-1);
    }
    require(jobs>0,"no case visited");
    cout<<key<<' '<<lines.size()<<' '<<jobs<<' '<<total<<' '<<choices<<'\n';
}

void tests(){
    // Compare the small exact-cover kernel with an exhaustive pair test.
    array<vector<Bits>,11> scratch;
    for(int mask=0;mask<64;++mask){
        vector<Bits> sets;
        int k=0;
        for(int i=0;i<4;++i)for(int j=0;j<i;++j)
            if(mask&(1<<k++))sets.push_back(bit(i)|bit(j));
        bool found=false;
        for(Bits x:sets)for(Bits y:sets)if((x|y)==15)found=true;
        require(covers(sets.data(),int(sets.size()),15,2,scratch.data())==found,"small cover test");
    }
    Square cyclic{};
    for(int p=0;p<144;++p)cyclic[p]=(p/12+p%12)%12;
    require(transversals(cyclic).empty(),"cyclic square");
    cout<<"kernel OK\n";
}

int main(int argc,char** argv){
    try{
        require(argc==2,"one argument required");
        string key=argv[1];
        if(key[0]=='G')abelian(stoi(key.substr(1)));
        else if(key=="test")tests();
        else if(key=="more")more();
        else generic(key);
    }catch(const exception& e){
        cerr<<e.what()<<'\n';return 1;
    }
}
