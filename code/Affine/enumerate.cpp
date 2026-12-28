// Exhaustive front ends. All state is generated from the constants 3,6,12.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

namespace colors {
using Triple = std::array<int,3>;
using Table = std::array<Triple,3>;
std::ostream& operator<<(std::ostream& stream, const Table& t) {
    for (auto row: t) for (auto e: row) stream << e;
    return stream;
}
std::vector<Table> with_margins(Triple rows, Triple cols) {
    // Fill the NW square. Every remaining cell is now forced.
    std::vector<Table> out;
    for (int a = 0; a <= std::min(rows[0], cols[0]); ++a)
    for (int b = 0; b <= std::min(rows[0]-a, cols[1]); ++b)
    for (int c = 0; c <= std::min(rows[1], cols[0]-a); ++c)
    for (int d = 0; d <= std::min(rows[1]-c, cols[1]-b); ++d) {
        int e = rows[0]-a-b, f = rows[1]-c-d, g = cols[2]-e-f;
        if (g >= 0) out.push_back(Table{{{a,b,e},{c,d,f},{cols[0]-a-c, cols[1]-b-d,g}}});
    }
    return out;
}
bool neighbor(const Table& x, const Table& y,
              const Table& source, const Table& target, int i, int j) {
    for (int r=0; r<3; ++r) for (int s=0; s<3; ++s) {
        if (!source[r][s]) continue;
        if (target[r][s] + 6 < x[j][r] + y[j][s]) return false;
        for (int t=0; t<3; ++t) {
            if (t!=r && target[t][s] + x[i][t]>6) return false;
            if (t!=s && target[r][t] + y[i][t]>6) return false;
        }
    }
    return true;
}
bool pair_budget(const Table& x, const Table& y, const Table& a, const Table& b) {
    for (int r=0; r<3; ++r) for (int s=0; s<3; ++s) {
        int c=x[2][r], d=y[2][s], u=6*a[r][s], v=6*b[r][s];
        int ij=std::max({0,(6-d)*x[0][r]-u,(6-c)*y[1][s]-v});
        int ji=std::max({0,(6-c)*y[0][s]-u,(6-d)*x[1][r]-v});
        if (ij+ji+u+v+6*(c+d-12)>c*d) return false;
    }
    return true;
}
void enumerate() {
    std::vector<Table> shapes;
    const Triple full{12,12,12};
    for (const auto& t: with_margins(full,full)) {
        bool legal=true;
        for (auto row: t) for (int e: row) if (e<1 || e>6) legal=false;
        for (int i=1; i<3; ++i) {
            if (Triple{t[0][i],t[1][i],t[2][i]} < Triple{t[0][i-1],t[1][i-1],t[2][i-1]})
                legal=false;
        }
        if (legal) shapes.push_back(t);
    }
    std::int64_t pairs=0;
    for (const auto& x: shapes) for (const auto& y: shapes) {
        auto first=with_margins(x[0],y[0]), second=with_margins(x[1],y[1]);
        for (const auto& a: first) for (const auto& b: second) {
            ++pairs;
            if (neighbor(x,y,a,b,0,1) && neighbor(x,y,b,a,1,0) && pair_budget(x,y,a,b))
                std::cout << "P " << x << " " << y << " " << a << " " << b << "\n";
        }
    }
    std::cout << "C " << shapes.size() << " " << pairs << "\n";
}
}

namespace ternary {
using Row = std::array<int,7>;
using Matrix = std::array<Row,6>;
using Mask = std::uint32_t;
constexpr Mask bit(int v) {return Mask(1)<<v;}
// Every vector index a+3b+9c is in [0,26]. A quotient consists of cosets
// of a 1-space. Precompute the pairs of mutually opposite nonzero cosets.
int opposite[27];
struct Pair {Mask left, right;};
std::vector<Pair> quotient[27];
int add(int x, int y) {
    int value=0;
    for (int place: {1,3,9}) value += ((x/place + y/place)%3)*place;
    return value;
}
void prepare() {
    for (int v=0; v<27; ++v) opposite[v]=add(v,v);
    for (int u=1; u<27; ++u) {
        Mask seen=bit(0)|bit(u)|bit(opposite[u]);
        for (int v=1; v<27; ++v) if (!(seen & bit(v))) {
            Pair p{0,0};
            for (int t: {0,u,opposite[u]}) {
                p.left |= bit(add(v,t));
                p.right |= bit(add(opposite[v],t));
            }
            seen |= p.left | p.right;
            quotient[u].push_back(p);
        }
    }
}
// R is the systematic tail M. The projected first d columns are unit
// vectors or zero. Every three-column deletion from the identity block
// is tested upon reading the final retained row.
template<int D>
bool forces(const Matrix& R, int i, int j, int k) {
    Mask support=bit(1)|bit(3), inverse=bit(2)|bit(6);
    if (D==6) {support |= bit(9); inverse |= bit(18);}
    for (int l=0; l<12-D; ++l) {
        int v=R[i][l]+3*R[j][l]+(D==6 ? 9*R[k][l] : 0);
        if (v!=0) {support |= bit(v); inverse |= bit(opposite[v]);}
    }
    const Mask both=support & inverse;
    if (!both || D==5) return both!=0;
    // Test one opposite pair. This is only a sufficient reason to prune.
    int u=1;
    while (!(both & bit(u))) ++u;
    for (auto p: quotient[u]) if ((support & p.left) && (support & p.right)) return true;
    return false;
}
template<int D>
bool pruned(const Matrix& m,int last) {
    for (int i=0; i<last; ++i) {
        if constexpr (D==5) {
            if (forces<D>(m,i,last,0)) return true;
        } else {
            for (int j=i+1; j<last; ++j) if (forces<D>(m,i,j,last)) return true;
        }
    }
    return false;
}
template<int D>
struct Search {
    static constexpr int n=12-D;
    Matrix board{};
    std::int64_t passed=0;
    std::array<std::vector<Row>, 1<<(n-1)> options;
    void emit() {
        ++passed;
        if constexpr (D==6) {
            Matrix dual{};
            for (int i=0; i<6; ++i) for (int j=0; j<6; ++j)
                dual[i][j]=(3-board[j][i])%3;
            for (int i=2; i<6; ++i) if (pruned<6>(dual,i)) return;
        }
        std::cout<<"M "<<D;
        for (int i=0; i<D; ++i) {
            std::cout<<" ";
            for (int j=0; j<n; ++j) std::cout<<board[i][j];
        }
        std::cout<<"\n";
    }
    void visit(int depth, int ties, Row need) {
        const auto& choices=options[ties];
        auto it=depth ? std::lower_bound(choices.begin(),choices.end(),board[depth-1])
                      : choices.begin();
        if (depth==D-1) {
            if (!std::binary_search(it,choices.end(),need)) return;
            board[depth]=need;
            if (!pruned<D>(board,depth)) emit();
            return;
        }
        for (; it!=choices.end(); ++it) {
            board[depth]=*it;
            if (pruned<D>(board,depth)) continue;
            Row rest{};
            int next=ties;
            for (int j=0; j<n; ++j) {
                rest[j]=(need[j]+3-(*it)[j])%3;
                if (j && (*it)[j] != (*it)[j-1]) next &= ~(1<<(j-1));
            }
            visit(depth+1,next,rest);
        }
    }
    void enumerate() {
        for (int value=0; value<(D==5 ? 2187 : 729); ++value) {
            int t=value, sum=0, descent=0;
            Row row{};
            for (int j=n-1; j>=0; --j) {
                row[j]=t%3;
                t/=3;
                sum+=row[j];
                if (j+1<n && row[j]>row[j+1]) descent|=1<<j;
            }
            if (sum%3==2)
                for (int i=0; i<(1<<(n-1)); ++i)
                    if (!(descent&i)) options[i].push_back(row);
        }
        Row goal{};
        std::fill_n(goal.begin(),n,1);
        visit(0,(1<<(n-1))-1,goal);
        std::cout << "D " << D << " " << passed << "\n";
    }
};
}
int main() {
    colors::enumerate();
    ternary::prepare();
    ternary::Search<5>().enumerate();
    ternary::Search<6>().enumerate();
}
