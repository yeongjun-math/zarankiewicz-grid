// Complete the partial transversals through the origin in the cyclic square.
// Build with Clang or GCC and C++17. A positive argument chooses a single
// orbit (1-based). With no arguments print the orbit census only.
#include <array>
#include <algorithm>
#include <vector>
#include <iostream>
#include <stdexcept>
#include <set>
#include <cstdint>
#include <string>
using U = std::uint64_t;
using Board = __uint128_t;
using Map = std::array<int,11>;
void insist(bool ok) { if (!ok) throw std::runtime_error("failed combinatorial check"); }
int mod(int n){ return (n%11+11)%11; }
Board cell(int x, int y){ return Board(1)<<(11*x+y); }
std::string show(const Map& p) {
    std::string r;
    for (int x:p) r+="0123456789a"[x];
    return r;
}
std::vector<Map> maps;
void build(int delta, int xs, int ys, Map& p){
    // Insert the unique ordered pair with the prescribed difference.
    if (delta==11) { maps.push_back(p); return; }
    for (int x=1;x<=10;++x) {
        int y=mod(x+delta);
        if ((xs>>x&1)||(ys>>y&1)) continue;
        p[x]=y;
        build(delta+1,xs|(1<<x),ys|(1<<y),p);
    }
}
std::vector<std::pair<Map,int>> orbits(){
    Map p{};
    build(1,1,1,p);
    std::set<Map> pending(maps.begin(),maps.end());
    insist(pending.size()==3441 && maps.size()==3441);
    std::vector<std::pair<Map,int>> out;
    while (!pending.empty()){
        Map root=*pending.begin();
        std::set<Map> orbit;
        std::array<int,3> order{0,1,2};
        do {
            for (int a=1;a<=10;++a) {
                Map v{};
                for(int x=0;x<11;++x){
                    int t[]={0,x,root[x]};
                    int i=mod(a*(t[order[1]]-t[order[0]]));
                    v[i]=mod(a*(t[order[2]]-t[order[0]]));
                }
                orbit.insert(v);
            }
        } while(std::next_permutation(order.begin(),order.end()));
        for (auto v:orbit) insist(pending.erase(v)==1);
        out.emplace_back(root,static_cast<int>(orbit.size()));
    }
    insist(out.size()==63);
    return out;
}
constexpr int block=8, words=54, B=7;
using Pencil = std::array<U,words>;
using Domain = std::array<U,block>;
using Graph = std::array<Domain,10>;
using Table = std::array<Pencil,B>;
struct Row {
    Graph allowed{};
    Table tested{};
    Board points=0;
    int index=0;
};
std::array<std::vector<Row>,10> rows;
Pencil through[B][121]{};
Board outside[B][3441]{};
std::array<int,10> assignment;
// Crude bound per orbit 389^10 < 2^87. Each prefix yields at most one
// count per completed family. Check before narrowing the output.
std::array<Board,8> counts{};
Pencil outside_valid{};
Map h;
Graph prepare(){
    for(int j=0;j<3441;++j){
        U bit=U(1)<<(j%64);
        outside_valid[j/64]|=bit;
        for (int b=0;b<B;++b) for (int x=1;x<=10;++x) {
            int y=mod(maps[j][x]+b);
            through[b][11*x+y][j/64]|=bit;
            outside[b][j]|=cell(x,y);
        }
    }
    Graph init{};
    for (int i=0;i<10;++i){
        auto& group=rows[i];
        group.reserve(390);
        const int u=i+1;
        for(int j=0;j<3441;++j) if (maps[j][u]==h[u]){
            int k=static_cast<int>(group.size());
            insist(k<390);
            init[i][k/64]|=U(1)<<(k%64);
            group.emplace_back();
            Row &r=group.back();
            r.index=j;
            for (int x=1;x<=10;++x) if (x!=u) r.points|=cell(x,maps[j][x]);
            for(int b=0;b<B;++b) {
                Pencil once{},many{};
                for(int x=1;x<=10;++x) if(x!=u){
                    const auto& hit=through[b][11*x+maps[j][x]];
                    for(int w=0;w<words;++w) {
                        many[w]|=once[w]&hit[w];
                        once[w]|=hit[w];
                    }
                }
                const bool forbid=(h[u]==b || mod(h[u]-u)==b);
                for(int w=0;w<words;++w)
                    r.tested[b][w]=forbid?(outside_valid[w]&~once[w]):(once[w]&~many[w]);
            }
            for(int m=0;m<i;++m) {
                for(int l=0;l<static_cast<int>(rows[m].size());++l){
                    Row& other=rows[m][l];
                    if(r.points&other.points) continue;
                    r.allowed[m][l/64]|=U(1)<<(l%64);
                    other.allowed[i][k/64]|=U(1)<<(k%64);
                }
            }
        }
        insist(group.size()==379 || group.size()==389);
    }
    return init;
}
std::array<std::vector<Board>,B> choices;
bool pack(int b, Board used){
    if(b<0) return true;
    for(Board p:choices[b]) if(!(p&used) && pack(b-1,p|used)) return true;
    return false;
}
void completed(){
    ++counts[0];
    const Row* line[10];
    for (int j=0;j<10;++j) line[j]=&rows[j][assignment[j]];
    for (int b=0;b<B;++b){
        auto& avail=choices[b];
        avail.clear();
        Pencil mask=line[0]->tested[b];
        for(int i=1;i<10;++i) {
            const auto& other=line[i]->tested[b];
            for(int w=0;w<words;++w) mask[w]&=other[w];
        }
        for (int w=0;w<words;++w) for(U bits=mask[w];bits;bits&=bits-1)
            avail.push_back(outside[b][64*w+__builtin_ctzll(bits)]);
        if(!pack(b,0)) return;
        ++counts[b+1];
        if(b==5) {
            std::cout<<"final "<<show(h);
            for(auto r:line) std::cout<<' '<<show(maps[r->index]);
            std::cout<<'\n';
        }
    }
}
inline int narrow(Domain& dst,const Domain& a,const Domain& b){
    unsigned cnt=0;
    for(int w=0;w<block;++w) {
        U z=a[w]&b[w];
        cnt+=__builtin_popcountll(z);
        dst[w]=z;
    }
    return static_cast<int>(cnt);
}
template<int left>
void visit(const Graph& g, unsigned groups, int pivot){
    const unsigned other=groups^(1u<<pivot);
    const auto& list=g[pivot];
    for (int slot=0;slot<7;++slot) for(U m=list[slot];m;m&=m-1){
        const int k=64*slot+__builtin_ctzll(m);
        assignment[pivot]=k;
        if constexpr(left==1) completed();
        else {
            const auto& edges=rows[pivot][k].allowed;
            Graph next;
            int threshold=391, selected=-1;
            for(unsigned v=other;v;v&=v-1){
                int i=__builtin_ctz(v);
                int n=narrow(next[i],g[i],edges[i]);
                if(!n) {selected=-1; break;}
                if(n<threshold) {selected=i;threshold=n;}
            }
            if(selected>=0) visit<left-1>(next,other,selected);
        }
    }
}
int main(int argc, char** argv){
    auto data=orbits();
    if(argc==1){
        for(const auto& entry:data) std::cout<<show(entry.first)<<' '<<entry.second<<'\n';
        return 0;
    }
    insist(argc==2);
    int id=std::stoi(argv[1]);
    insist(1<=id && id<=63);
    h=data[id-1].first;
    auto g=prepare();
    int start=0;
    for(int i=1;i<10;++i) if(rows[i].size()<rows[start].size()) start=i;
    visit<10>(g,1023,start);
    std::cout<<"count "<<show(h)<<' '<<data[id-1].second;
    for(Board n:counts) {
        insist((n>>64)==0);
        std::cout<<' '<<static_cast<U>(n);
    }
    std::cout<<'\n';
    insist(counts[7]==0);
}
