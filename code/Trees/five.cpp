// Exact finite test for the five disjoint rectangles in the text.
// Every possible order is covered in one pass. There are no input files.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <tuple>
#include <utility>
#include <vector>

namespace {
using Axis = std::vector<int>;                  // label sets at successive vertices
using Shape = std::pair<Axis,Axis>;
using Five = std::array<int,5>;
using Match = std::array<std::array<int,2>,5>;
using U64 = std::uint64_t;
constexpr int t=5, limit=11;
int pop(int u) { return __builtin_popcount(static_cast<unsigned>(u)); }
void require(bool ok) { if (!ok) throw std::runtime_error("inconsistent endpoint data"); }

// Form set partitions of the ten endpoint slots. Each block is represented
// by its set of labels. Block numbers are assigned at first occurrence.
void place(int i, Axis& blocks, std::set<Axis>& found) {
    if (i==2*t) {
        Axis a=blocks;
        std::sort(a.begin(),a.end());
        for (int p=0;p<int(a.size());++p) for (int q=0;q<p;++q)
            if (pop(a[p]&a[q])>1) return;
        found.insert(a);
        return;
    }
    const int bit=1<<(i/2), n=int(blocks.size());
    for (int j=0;j<=n;++j) {
        if (j==n) blocks.push_back(0);
        if (!(blocks[j]&bit)) {
            blocks[j]+=bit;
            place(i+1,blocks,found);
            blocks[j]-=bit;
        }
        if (j==n) blocks.pop_back();
    }
}

bool allowed(const Axis& a,const Axis& b) {
    // Each common label forces a mark. Count the rectangles in this
    // forced submatrix and reject label collisions.
    int n=0;
    for (int i=0;i<int(a.size());++i) {
        for (int c:b) if (pop(c&a[i])>1) return false;
        for (int j=0;j<i;++j) {
            int both=0;
            for (int c:b) both+=bool(c&a[i]) && bool(c&a[j]);
            n+=both*(both-1)/2;
        }
    }
    return n==t;
}
int rename_mask(int a,const Five& f) {
    int v=0;
    for (int i=0;i<t;++i) if ((a>>i)&1) v|=1<<f[i];
    return v;
}
Axis rename_axis(const Axis& a,const Five& f) {
    Axis v;
    for (int z:a) v.push_back(rename_mask(z,f));
    std::sort(v.begin(),v.end());
    return v;
}
struct Symmetry { Five name; bool flip; };
Five reverse(const Five& arrows) {
    Five rev{};
    for (int i=0;i<t;++i) for (int j=0;j<t;++j)
        if ((arrows[i]>>j)&1) rev[j]|=1<<i;
    return rev;
}
Five related(const Five& arrows,const Symmetry& s) {
    Five z{};
    for (int i=0;i<t;++i) z[s.name[i]]=rename_mask(arrows[i],s.name);
    return s.flip ? reverse(z):z;
}
Match edges(const Axis& a) {
    Match e{};
    for (int i=0;i<t;++i) {
        int c=0;
        for (int j=0;j<int(a.size());++j) if ((a[j]>>i)&1) e[i].at(c++)=j;
        require(c==2);
    }
    return e;
}
struct Rules {
    Axis labels;
    Match ends;
    Five target{},miss{},outgoing;
    // A vertex in only[i][side] meets the indicated column of i, not
    // the other column. Vertex membership is recorded as a bit set.
    Match only{};
    bool possible=true;
    Rules(const Axis& a,const Axis& b,const Five& arrows) : labels(a),ends(edges(a)),outgoing(arrows) {
        Match dual=edges(b);
        for (int i=0;i<t;++i) {
            int u=a[ends[i][0]],v=a[ends[i][1]];
            int c=b[dual[i][0]],d=b[dual[i][1]];
            target[i]=5-pop(u)-pop(v)-pop(arrows[i]);
            for (int j=0;j<int(a.size());++j) if (!((a[j]>>i)&1)) {
                bool out=(a[j]&(u|v|arrows[i]))!=0;
                if (out) miss[i]|=1<<j;
                bool left=(a[j]&c)!=0,right=(a[j]&d)!=0;
                if (left) only[i][0]|=1<<j;
                if (right) only[i][1]|=1<<j;
                if ((left&&right) || (out&&(left||right))) possible=false;
            }
        }
    }
};
struct Vector {
    std::array<int,10> w{};
    Five slack{},avoids{};
    int sum=0,delta=1;
};
int budget(int a,int b) { return a+b+a*b; }
int sum_on(const Vector& x,int subset) {
    int n=0;
    for (int j=0;subset;++j,subset>>=1) if (subset&1) n+=x.w[j];
    return n;
}

// Keep nondecreasing weights on vertices of the same type. For a
// partially assigned pair, give its free endpoint all remaining budget.
void fill(const Rules& a,int index,Vector& x,std::vector<Vector>& out) {
    if (index==int(a.labels.size())) {
        for (int i=0;i<t;++i) {
            auto [p,q]=a.ends[i];
            x.slack[i]=budget(x.w[p],x.w[q])-a.target[i];
            x.avoids[i]=sum_on(x,a.miss[i]);
            require(x.slack[i]>=0);
        }
        out.push_back(x);
        return;
    }
    const int deg=pop(a.labels[index]);
    const int lo=(index && a.labels[index]==a.labels[index-1]) ? x.w[index-1] : 0;
    const int hi=std::min(limit-x.sum,18-2*deg);
    const int keep=x.delta;
    for (int w=lo;w<=hi;++w) {
        x.w[index]=w;
        x.sum+=w;
        x.delta=std::max({keep,x.sum,2*deg+w-7});
        bool ok=true;
        for (int i=0;i<t;++i) if ((a.labels[index]>>i)&1) {
            int j=a.ends[i][0]+a.ends[i][1]-index;
            if (budget(w,j<index ? x.w[j]:limit-x.sum)<a.target[i]) ok=false;
        }
        if (ok) fill(a,index+1,x,out);
        x.sum-=w;
    }
    x.delta=keep;
}
bool star(const Rules& a,const Vector& x,const Vector& y) {
    int delta=std::max(x.delta,y.delta);
    for (int j=0;j<int(a.labels.size());++j) {
        int m=a.labels[j],deg=pop(m);
        if (deg<2) continue;
        int cap=0;
        for (int i=0;i<t;++i) if ((m>>i)&1) cap+=y.slack[i];
        if (cap<(deg-1)*(delta-x.w[j])) return false;
    }
    return true;
}
bool disjoint(const Rules& a,const Rules& b,const Vector& x,const Vector& y) {
    for (int i=0;i<t;++i) for (int h=0;h<2;++h) {
        int col=b.ends[i][1-h],bound=x.avoids[i];
        int offset=y.w[col]+pop(b.labels[col]);
        int m=a.only[i][h];
        for (int j=0;m;++j,m>>=1) if (m&1)
            bound+=std::max(0,x.w[j]-offset);
        // Test each direction against the same slack. Never add the two bounds.
        if (bound>y.slack[i]) return false;
    }
    return true;
}

// For 64 assignments on the second side, screen all five inequalities
// simultaneously. Threshold s is tested against the exact opposite
// lower bound, in both directions. No floating-point operations.
struct Group {
    static constexpr int cap=12;
    U64 can[t][cap]{},need[t][cap]{};
    Group(const std::vector<Vector>& b,int l,int r) {
        for (int j=l;j<r;++j) for (int i=0;i<t;++i) {
            U64 bit=U64{1}<<(j-l);
            int budget=std::min(limit,b[j].slack[i]);
            can[i][budget]|=bit;
            need[i][b[j].avoids[i]]|=bit;
        }
        for (int i=0;i<t;++i) {
            for (int a=limit;a>0;--a) can[i][a-1]|=can[i][a];
            for (int a=0;a<limit;++a) need[i][a+1]|=need[i][a];
        }
    }
    U64 match(const Vector& x) const {
        U64 m=~U64{0};
        for (int i=0;i<t && m;++i) {
            m&=can[i][x.avoids[i]];
            m&=need[i][std::min(limit,x.slack[i])];
        }
        return m;
    }
};

struct Counts {
    U64 shapes=0,orientations=0,representatives=0,eligible=0,stars=0,final=0;
    void solve(const Rules& a,const Rules& b) {
        if (!a.possible || !b.possible) return;
        std::vector<Vector> x,y;
        Vector v;
        fill(a,0,v,x);
        if (x.empty()) return;
        fill(b,0,v,y);
        if (y.empty()) return;
        // Compress each list by comparing all linear combinations of
        // the ten slack tests with coefficients either zero or one
        // on each chosen pair of tests (one for each axis of a label).
        auto reduce=[](std::vector<Vector>& x,const std::vector<Vector>& y) {
            std::array<int,32> upper{};
            upper.fill(-1000);
            auto score=[](const Vector& v,int subset) {
                int s=0;
                for (int i=0;i<t;++i) if ((subset>>i)&1) s+=v.slack[i]-v.avoids[i];
                return s;
            };
            for (const auto& v:y) for (int m=1;m<32;++m)
                upper[m]=std::max(upper[m],score(v,m));
            x.erase(std::remove_if(x.begin(),x.end(),[&](const Vector& v) {
                for (int m=1;m<32;++m) if (score(v,m)+upper[m]<0) return true;
                return false;
            }),x.end());
        };
        for (int step=0;step<3 && !x.empty() && !y.empty();++step) {
            reduce(x,y);
            if (!x.empty()) reduce(y,x);
        }
        if (x.empty() || y.empty()) return;
        for (int j=0;j<int(y.size());j+=64) {
            Group table(y,j,std::min(j+64,int(y.size())));
            for (const auto& v:x) {
                for (U64 m=table.match(v);m;m&=m-1) {
                    ++eligible;
                    const auto& w=y.at(j+__builtin_ctzll(m));
                    if (!star(a,v,w) || !star(b,w,v)) continue;
                    ++stars;
                    for (int i=0;i<int(a.labels.size());++i)
                        std::cout<<a.labels[i]<<','<<v.w[i]<<' ';
                    std::cout<<"| ";
                    for (int i=0;i<int(b.labels.size());++i)
                        std::cout<<b.labels[i]<<','<<w.w[i]<<' ';
                    std::cout<<"|";
                    for (int u:a.outgoing) std::cout<<' '<<u;
                    std::cout<<'\n';
                    if (disjoint(a,b,v,w) && disjoint(b,a,w,v)) ++final;
                }
            }
        }
    }
    void process(const Shape& pair,const std::vector<Symmetry>& autos) {
        ++shapes;
        const auto& [a,b]=pair;
        Match ea=edges(a),eb=edges(b);
        std::vector<std::pair<int,int>> free;
        for (int i=0;i<t;++i) for (int j=0;j<i;++j) {
            bool shared=false;
            for (int x:ea[i]) for (int y:ea[j]) shared|=(x==y);
            for (int x:eb[i]) for (int y:eb[j]) shared|=(x==y);
            if (!shared) free.emplace_back(i,j);
        }
        for (int s=0;s<(1<<free.size());++s) {
            ++orientations;
            Five out{};
            for (int h=0;h<int(free.size());++h) {
                auto [p,q]=free[h];
                if ((s>>h)&1) std::swap(p,q);
                out[p]|=1<<q;
            }
            bool minimal=true;
            for (const auto& g:autos) if (related(out,g)<out) { minimal=false; break; }
            if (!minimal) continue;
            ++representatives;
            Rules X(a,b,out),Y(b,a,reverse(out));
            for (int i=0;i<t;++i) require(X.target[i]+Y.target[i]==2);
            solve(X,Y);
        }
    }
};
}
int main() {
    std::set<Axis> graphs;
    Axis blocks;
    place(0,blocks,graphs);
    std::set<Shape> seen;
    Counts count;
    for (const Axis& a:graphs) for (const Axis& b:graphs) {
        Shape p{a,b};
        if (seen.count(p) || !allowed(a,b)) continue;
        Five f{0,1,2,3,4};
        std::vector<Symmetry> autos;
        do {
            Shape q{rename_axis(a,f),rename_axis(b,f)};
            for (bool flip:{false,true}) {
                if (flip) std::swap(q.first,q.second);
                if (q==p) autos.push_back({f,flip});
                seen.insert(q);
            }
        } while (std::next_permutation(f.begin(),f.end()));
        count.process(p,autos);
    }
    std::cout<<"axis shapes orientations representatives pairs stars survivors\n"
             <<graphs.size()<<' '<<count.shapes<<' '<<count.orientations<<' '
             <<count.representatives<<' '<<count.eligible<<' '<<count.stars<<' '<<count.final<<'\n';
    return count.final==0 ? 0:1;
}
