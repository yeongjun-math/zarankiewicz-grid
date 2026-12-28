// Conditional check for a 58 by 58 board at 472 marks and 48 rectangles.
// The incidence reductions and lexicographic conventions agree with
// code/High/check.cpp. This standalone specialization uses 11-bit masks,
// checks the extra overlap bounds and visits graph realizations only
// outside the interval in the theorem. It reads no profiles.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using std::max;
using std::min;
using std::vector;
using std::pair;
using Count = std::uint64_t;
static_assert(std::numeric_limits<int>::digits >= 31);
constexpr int bound = 11;                 // maximum number of long rows or columns
constexpr int inf = 1000000;
using List = std::array<int,bound+1>;
using Parts = vector<pair<int,int>>;
struct Case {
    int D, T, p, maxLoss;
};
void check(bool condition) {
    if (!condition) throw std::runtime_error("failed invariant");
}
void increment(Count& amount) {
    check(amount < std::numeric_limits<Count>::max());
    ++amount;
}
int pos(int n) { return max(0,n); }
int C(int n) { return n < 2 ? 0 : n*(n-1)/2; } // binomial on the positive part
int g(int p,int k,int z,int a) {
    return max({0,p*z-2*a,p*z-C(z)-a,a+1-k-C(z)});
}
int wt[1<<bound];
struct Totals {
    Count bases=0, joins=0, pairs=0, leaves=0, records=0;
};

// Deletion of all deficient rows. Here n is the opposite long count.
struct Losses {
    Parts q;
    int total=0, weighted=0, price=0, remaining;
    List rectangles{}, error{};
    Losses(const Case& c,int n,const Parts& input):q(input) {
        const int k=int(q.size());
        remaining=c.T-7*c.D+29-k+C(k);
        int covered=0;
        for (int i=0;i<k;++i) {
            auto [u,b]=q[i];
            total+=u;
            weighted+=u*b;
            covered+=b;
            price+=C(u);
            for (int j=0;j<i;++j) remaining-=C(b+q[j].second-n);
            for (int d=0;d<=n;++d) {
                rectangles[d]+=C(d+b-n);
                error[d]+=C(d+b-n-1)+(d==0 && u+b==8);
            }
        }
        remaining-=7*total+pos(n-covered);
    }
};

// A nondecreasing word in the alphabet of (deficit, long neighbor count).
vector<Losses> catalogs(const Case& c,int n,int total) {
    vector<Losses> out;
    Parts alphabet,word;
    for (int u=1;u<=total;++u)
        for (int b=0;b<=min(n,8-u);++b) alphabet.emplace_back(u,b);
    auto extend=[&](auto&& go,int balance,int start)->void {
        if (balance==0) {
            Losses item(c,n,word);
            if (item.remaining>=0) out.push_back(item);
            return;
        }
        for (int a=start;a<int(alphabet.size()) && alphabet[a].first<=balance;++a) {
            word.push_back(alphabet[a]);
            go(go,balance-alphabet[a].first,a);
            word.pop_back();
        }
    };
    extend(extend,total,0);
    return out;
}

struct Sequence {
    List d{}, prefix{};                 // nonincreasing, prefix least reduced cost
    int error=0, wedges=0, positive=0;
};
using Table = std::array<vector<Sequence>,bound*bound+1>;

struct Axis {
    const Case& c;
    int m,n,r,w,shift,allow;
    const Losses &a,&b;
    List least{};                       // lower bound for g + 2 r_i d_i
    int reduced[bound+1][bound][5]{};

    Axis(const Case& param,int rows,int cols,int offset,const Losses& own,
         const Losses& opposite)
        :c(param),m(rows),n(cols),r(c.D+own.total-m),w(offset),
         shift(pos(c.p-4)),allow(m*shift-2*w),a(own),b(opposite) {
        check(m<=bound && n<=bound && r>=0 && r<bound && b.total<=4);
        least.fill(inf);
        for (int d=0;d<=n;++d) {
            for (int extra=0;extra<=r;++extra) for (int v=0;v<=b.total;++v) {
                int t=6+d+a.error[d]+7*extra-v;
                int value=g(c.p,m,d,t)+2*extra*d;
                least[d]=min(least[d],value);
                int cost=value+2*a.error[d]+shift-(c.p-4)*d;
                check(cost>=0);
                reduced[d][extra][v]=cost;
            }
        }
    }

    // When there are two deficient rows, retain any feasible intersection size.
    bool overlap(const Sequence& x) const {
        if (a.q.size()!=2) return true;
        int left=a.q[0].second, right=a.q[1].second;
        for (int z=pos(left+right-n);z<=min(left,right);++z) {
            int vacant=n-left-right+z;
            int charge=C(z)+vacant+b.price;
            for (int i=0;i<m;++i) {
                int visits=pos(x.d[i]-vacant);
                charge+=C(visits/2)+C((visits+1)/2);
            }
            if (charge<=c.T-7*c.D+29-7*a.total-1) return true;
        }
        return false;
    }

    void generate(Table& out) const {
        // DP kept separately for each prefix length. The state records totals
        // of the extra degrees and the deficits at incident deficient columns.
        int dp[bound+1][bound][29];
        check(b.weighted<=28);
        for (int j=0;j<=r;++j) for (int v=0;v<=b.weighted;++v) dp[0][j][v]=inf;
        dp[0][0][0]=0;
        Sequence x;
        auto visit=[&](auto&& next,int l,int h,int room)->void {
            if (room<0 || 2*h+w>C(m)+C(n)) return;
            if (l==m) {
                if (dp[l][r][b.weighted]>allow || !overlap(x)) return;
                x.prefix[m]=dp[m][r][b.weighted];
                x.error=x.positive=x.wedges=0;
                for (int i=0;i<m;++i) {
                    x.error+=a.error[x.d[i]];
                    x.positive+=x.d[i]>0;
                    x.wedges+=C(x.d[i]);
                }
                out[h].push_back(x);
                return;
            }
            for (int d=0;d<=(l==0?n:x.d[l-1]);++d) {
                if (room<a.rectangles[d]) continue;
                x.d[l]=d;
                int fee=inf;
                for (int j=0;j<=r;++j) for (int v=0;v<=b.weighted;++v) {
                    int best=inf;
                    for (int diff=0;diff<=j;++diff)
                        for (int tax=0;tax<=min(v,b.total);++tax)
                            best=min(best,dp[l][j-diff][v-tax]+reduced[d][diff][tax]);
                    dp[l+1][j][v]=best;
                    if (v+(m-l-1)*b.total>=b.weighted) fee=min(fee,best);
                }
                x.prefix[l+1]=fee;
                if (fee<=allow) next(next,l+1,h+d,room-a.rectangles[d]);
            }
        };
        visit(visit,0,0,a.remaining-b.price);
    }

    // Smallest degrees on this axis, all vertices on the other axis.
    bool suffixes(const Sequence& x,const Sequence& y,int h) const {
        int amount=0, wedge=0, count=0, err=0;
        int fixed=6*n+h+7*(c.D+b.total-n)-a.weighted+y.error-2*c.T;
        List small{};
        for (int i=m;i>=0;--i) {
            if (i<m) {
                int d=x.d[i];
                amount+=d;
                wedge+=C(d);
                count+=d>0;
                err+=a.error[d];
                for (int t=max(1,d);t<=c.p;++t) small[t]+=d;
            }
            int need=fixed+6*(m-i)+amount+err-min(b.weighted,(m-i)*b.total)
                     +r*(i?min(7,x.d[i-1]):7);
            int paths=0, capacity=0;
            for (int j=0;j<n;++j) {
                paths+=C(min(count,y.d[j]));
                capacity+=min(i,y.d[j]);
            }
            if (h-amount>capacity ||
                need>min(paths,C(count))+min(wedge,C(min(amount,y.positive)))) return false;
            int edge=0;
            for (int t=1;t<=c.p;++t) {
                int available=0;
                for (int j=0;j<n && y.d[j]>=c.p+2-t;++j)
                    available+=min(m-i,y.d[j]);
                edge+=pos(small[t]-available);
            }
            if (x.prefix[i]+edge+2*(err+y.error)+(m-i)*shift-(c.p-4)*amount>allow)
                return false;
        }
        return true;
    }
};

// Bits 0,1,... encode the columns in that order. The transpose is maintained
// at the same time. Coordinate permutations are confined to equal degrees.
struct GraphSide {
    const Axis& side;
    const Sequence& x;
    List bits{}, edge{};
    explicit GraphSide(const Axis& s,const Sequence& seq):side(s),x(seq) {}
    int need(int first,int otherMask) const {
        int value=-min(side.b.weighted,(side.m-first)*side.b.total);
        int coefficient=7;
        for (int i=0;i<first;++i)
            coefficient=min(coefficient,wt[bits[i]&otherMask]);
        for (int i=first;i<side.m;++i)
            value+=6+x.d[i]+side.a.error[x.d[i]];
        return value+side.r*coefficient;
    }
    int support(int first,int otherMask) const {
        int distinct=0;
        for (int i=first;i<side.m;++i) for (int j=first;j<i;++j)
            distinct+=bool(bits[i]&bits[j]&otherMask);
        return distinct;
    }
    int projected(int first,int oppFirst,const GraphSide& opp) const {
        int total=0;
        for (int i=first;i<side.m;++i) {
            int z=wt[bits[i]>>oppFirst];
            int base=6+x.d[i]+side.a.error[x.d[i]];
            int hi=base+7*side.r+opp.side.r, lo=base-side.b.total;
            int fee=0;
            for (int j=oppFirst;j<side.n;++j) if ((bits[i]>>j)&1)
                fee+=pos(side.c.p+2-z-wt[opp.bits[j]>>first]);
            total+=max({fee,side.c.p*z-2*hi,side.c.p*z-C(z)-hi,
                        lo+1-(side.m-first)-C(z)});
        }
        return total;
    }
};

struct Graphs {
    GraphSide row,col;
    const Case& c;
    Totals& out;
    int m,n,limit,allowError=0;
    List after{};
    Graphs(const Axis& a,const Axis& b,const Sequence& x,const Sequence& y,
           int h,Totals& result)
        :row(a,x),col(b,y),c(a.c),out(result),m(a.m),n(b.m),
         limit((c.p-4)*h-2*(a.w+x.error+y.error)) {
        allowError=x.wedges+y.wedges+2*c.T-3*(2*h+a.w);
        for (int i=m-1;i>=0;--i) after[i]=after[i+1]+a.least[x.d[i]];
    }

    void evaluate() {
        increment(out.leaves);
        for (int i=0;i<=m;++i) for (int j=0;j<=n;++j) {
            int A=(1<<m)-(1<<i), F=(1<<n)-(1<<j);
            int M=row.need(i,F)+col.need(j,A)-2*c.T;
            if (M>row.support(i,F)+col.support(j,A)) return;
            int h=0;
            for (int t=i;t<m;++t) h+=wt[row.bits[t]&F];
            int budget=c.p*h-2*M;
            if (row.projected(i,j,col)>budget || col.projected(j,i,row)>budget) return;
        }
        check(row.side.r==0 && col.side.r==0);
        for (auto side:{&row,&col})
            for (auto [u,b]:side->side.a.q) check(u==1 && b==6);
        int size=0;
        for (int i=0;i<m;++i) size+=wt[row.bits[i]];
        check((size==5 || size==6) && (row.x.d[0]==size || col.x.d[0]==size));
        increment(out.records);
        std::cout << m << ' ' << n << " | " << row.side.r << ' ' << col.side.r;
        for (auto side:{&row,&col}) {
            std::cout << " |";
            for (auto [u,b]:side->side.a.q) std::cout << ' ' << u << ' ' << b;
        }
        std::cout << " |";
        for (int i=0;i<m;++i) std::cout << ' ' << row.bits[i];
        std::cout << '\n';
    }

    void rows(int i,int budget) {
        // Common-neighbour counts cannot decrease. The terms on
        // already present long pairs are therefore lower bounds for W.
        int cap = allowError;
        for(int a=0;a<i;++a)for(int b=0;b<a;++b)
            cap-=3*C(wt[row.bits[a]&row.bits[b]]-1);
        for(int a=0;a<n;++a)for(int b=0;b<a;++b)
            cap-=3*C(wt[col.bits[a]&col.bits[b]]-1);
        if(cap<0) return;
        if (i==m) {
            int fee=0;
            for (int j=0;j<n;++j) {
                check(wt[col.bits[j]]==col.x.d[j]);
                fee+=max(col.edge[j],col.side.least[col.x.d[j]]);
            }
            if (fee<=limit) evaluate();
            return;
        }
        // Binary words, ordered with ones first in each block of columns
        // having equal degree and identical histories on earlier rows.
        int have=0,must=0,twins=0;
        for (int j=0;j<n;++j) {
            int cap=col.x.d[j]-wt[col.bits[j]];
            if (cap) have|=1<<j;
            if (cap==m-i) must|=1<<j;
            if (j && col.x.d[j]==col.x.d[j-1] && col.bits[j]==col.bits[j-1])
                twins|=1<<j;
        }
        const int d=row.x.d[i];
        if (wt[have]<d || wt[must]>d) return;
        const int freeBits=have^must;
        for (int sub=freeBits;sub>=0;sub=sub ? ((sub-1)&freeBits) : -1) {
            int mask=sub|must;
            if (wt[mask]==d && !(twins & mask & ~(mask<<1))) {
                if (i && d==row.x.d[i-1]) {
                    unsigned diff=unsigned(mask^row.bits[i-1]);
                    if (mask & (diff & -diff)) continue;
                }
                int fee=0;
                for (int j=0;j<n;++j) if (mask&(1<<j))
                    fee+=pos(c.p+2-d-col.x.d[j]);
                int left=budget-max(fee,row.side.least[d]);
                if (left<after[i+1]) continue;
                row.bits[i]=mask;
                for (int j=0;j<n;++j) if (mask&(1<<j)) {
                    col.bits[j]|=1<<i;
                    col.edge[j]+=pos(c.p+2-d-col.x.d[j]);
                }
                rows(i+1,left);
                for (int j=0;j<n;++j) if (mask&(1<<j)) {
                    col.bits[j]^=1<<i;
                    col.edge[j]-=pos(c.p+2-d-col.x.d[j]);
                }
            }
        }
    }
};

// A necessary deletion inequality on total visits. With three
// deficient rows the deletion budget vanishes, so their neighbour
// sets have pairwise intersection at most one and cover all columns.
bool passes_incidence_bound(const Sequence& x, const Sequence& y, int m, int n, const Losses& a, const Losses& b) {
    int k=(int)a.q.size();
    if (!k) return true;
    int maxTerms=0;
    for(auto p:a.q)maxTerms+=p.second;
    if (k==3) return maxTerms<=n+3 && x.d[0]<=3;
    int p=a.q[0].second,q=k==2?a.q[1].second:0;
    for(int z=pos(p+q-n);z<=min(p,q);++z){
        int room=20-7*a.total-C(z)-(n-p-q+z)-b.price;
        if(room<0) continue;
        // The union and the intersection count common visits exactly.
        // Replace their degree sums with independent least sums, then
        // distribute visits as evenly as possible over k*m pairs.
        int num=0;
        for(int j=0;j<z;++j) num+=y.d[n-1-j];
        for(int j=0;j<p+q-z;++j) num+=y.d[n-1-j];
        if(C(num/(k*m))*(k*m)+num/(k*m)*(num%(k*m))>room) continue;
        return true;
    }
    return false;
}
void combine(const Case& c,int m,int n,const Losses& a,const Losses& b,Totals& stats) {
    int w=6*(2*c.D+a.total+b.total)+(c.D+a.total-m)+(c.D+b.total-n)
          -a.weighted-b.weighted-2*c.T;
    if (2*w>pos(c.p-4)*min(m,n)) return;
    increment(stats.bases);
    Axis row(c,m,n,w,a,b), col(c,n,m,w,b,a);
    Table one,two;
    row.generate(one);
    col.generate(two);
    for (int h=0;h<=m*n;++h) for (const auto& x:one[h]) for (const auto& y:two[h]) {
        increment(stats.joins);
        if (h==0 || (h>=10 && h<=28 && a.total<=2 && b.total<=2)) continue;
        if (!row.suffixes(x,y,h) || !col.suffixes(y,x,h)) continue;
        if (!passes_incidence_bound(x,y,m,n,a,b) ||
            !passes_incidence_bound(y,x,n,m,b,a)) continue;
        check(a.total<=2&&b.total<=2);
        increment(stats.pairs);
        Graphs(row,col,x,y,h,stats).rows(0,(c.p-4)*h-2*(w+x.error+y.error));
    }
}

void run(const Case& c) {
    Totals stats;
    for (int U=0;U<=c.maxLoss;++U) for (int V=0;V<=U;++V)
        for (int m=1;m<=c.D+U;++m) for (int n=1;n<=c.D+V;++n) {
            auto rows=catalogs(c,n,U),cols=catalogs(c,m,V);
            for (const auto& a:rows) for (const auto& b:cols) combine(c,m,n,a,b,stats);
        }
    std::cout << "totals " << stats.bases << ' ' << stats.joins << ' '
              << stats.pairs << ' ' << stats.leaves << ' ' << stats.records << '\n';
}
}

int main(int argc, char**) {
    if (argc!=1) return 2;
    for (int i=1;i<1<<bound;++i) wt[i]=wt[i/2]+(i%2);
    run({8,48,5,3});
}
