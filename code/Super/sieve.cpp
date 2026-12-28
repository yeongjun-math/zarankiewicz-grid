// Profile exclusion at excess 7 or 8. All arithmetic is integral.
// Input is either a fixed stage name or a built-in small self-test.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
using Z = std::int64_t;

namespace {
Z pairs(Z n) { return n*(n-1)/2; }

struct Budget {
    Z points, deficit, cap;

    bool admits(Z count, Z least, Z sum) const {
        if (count == 0) return true;
        // Feasible multiplicities form an initial interval, by convexity.
        Z left = 0, right = std::min(count+1,cap);
        const Z mass = deficit + 2*points;
        while (right-left > 1) {
            const Z x = (right+left)/2;
            if (x*least - (x-1)*(cap+2-x) <= mass) left=x;
            else right=x;
        }
        if (!left) return false;
        const Z spare = deficit-points;
        const Z min_flags = (std::max<Z>(0,sum-left*spare)+2)/3;
        if (min_flags > points*left) return false;
        auto impossible = [min_flags](Z one, Z other) {
            return min_flags*(min_flags-one) > one*other*(other-1);
        };
        if (impossible(count,points) || impossible(points,count)) return false;
        // Compare the necessary slope against all endpoint slopes, clearing
        // only positive denominators. The zero slope always remains available.
        for (Z z : {2,3}) {
            const Z b=6-z, remainder=sum-b*points-z*pairs(count);
            if (remainder<=0) continue;
            bool covered=false;
            for (Z x=std::min(left,cap-2);x>=1;--x) {
                Z denom=cap-1-x, loss=b+z*pairs(x)-3*x;
                if ((spare*x-remainder)*denom >= spare*loss) {
                    covered=true;
                    break;
                }
            }
            if (!covered) return false;
        }
        return true;
    }
};

struct Band { Z weight, size; };

struct Stage {
    Z k, g;
    Z d=k-g, tau=(g==7?5:8);
    Z overlap=(g==7?11:17);
    Z guard=(g==7?25:36), cutoff=(g==7?33:49);

    // A selected pool is represented by at most three constant bands.
    // Remove the largest weights to underestimate the sum on surviving lines.
    bool pool(const Budget& B, std::array<Band,3> bands,
              Z removals, Z gap) const {
        Z size=0, sum=0;
        for (Z i=0; i<3; ++i) {
            if (!bands[i].size) continue;
            size+=bands[i].size;
            sum+=bands[i].weight*bands[i].size;
            Z drop=removals+B.points/(gap-i-tau);
            if (drop>=size) continue;
            auto ordered=bands;
            for (Z j=0;j<=i;++j)
                for (Z h=j+1;h<=i;++h)
                    if (ordered[h].weight > ordered[j].weight)
                        std::swap(ordered[h],ordered[j]);
            Z cost=sum, discard=drop;
            for (Z j=0;j<=i;++j) {
                Z n=std::min(ordered[j].size,discard);
                cost-=n*ordered[j].weight;
                discard-=n;
            }
            // Zero-size bands are removed when finding the minimum.
            Z j=i;
            while (!ordered[j].size) --j;
            if (!B.admits(size-drop,ordered[j].weight,cost)) return false;
        }
        return true;
    }

    Z count(Z index) const {
        // index is E at excess 7, ceil(E/2) at excess 8.
        const Z b=(g==7?(index+1)/2:index);
        const Z border=k-(g==7?12:25)+b;
        Z examined=0;
        for (Z r=d; 2*r>=border;--r) {
            const Z gap=k-r;
            const Z cap=(g==8 && gap<=10 ? k : r+tau-b);
            const Z single=k+g-4-tau-overlap-2-(d-r)/2;
            for (Z s=r;s>=1 && r+s>=border;--s) {
                const Budget B{s,d,cap};
                const Z fixed=(g==7?index:2*b+7);
                const Z missed=fixed+(g==7)+s/std::max<Z>(2,gap-tau);
                for (Z l=std::max<Z>(2*r-d,0);l<=r;++l) {
                    if (l>missed && !B.admits(l-missed,single,(l-missed)*single))
                        break;
                    if (gap<guard) throw std::logic_error("gap not excluded");
                    const Z u=d-2*r+l;
                    // If u>0 at least one row has deficit >=3.
                    for (Z m=(u>0);m<=u && m+l<=r;++m) {
                        ++examined;
                        const Z tail=u-m;
                        const Z cost3=12+tail;
                        const Z cost2=std::min(8+u,cost3);
                        const Z cost1=std::min(4+d-r,cost2);
                        const std::array<Band,3> bands{{
                            {k+g-4-tau-overlap-cost1/2,l},
                            {k+g-10-tau-2*(gap<cutoff)-cost2,r-l-m},
                            {k+g-30-3*(tau+tail)/2,std::max<Z>(0,m-tail)}
                        }};
                        if (pool(B,bands,fixed+(g==7 && l>0),gap))
                            throw std::logic_error("surviving profile");
                    }
                }
            }
        }
        return examined;
    }
};

void small() {
    // Exhaust every incidence pattern on three lines and three points.
    Z checked=0;
    for (Z mask=0;mask<512;++mask) {
        auto bit=[mask](int i,int j){return (mask>>(3*i+j))&1;};
        Z rows[3]={}, cols[3]={};
        bool linear=true;
        for (int j=0;j<3;++j)
            for (int i=0;i<3;++i) {
                cols[j]+=bit(i,j);
                for (int a=0;a<i;++a)
                    for (int b=0;b<j;++b)
                        if (bit(i,j)*bit(i,b)*bit(a,b)*bit(a,j)) linear=false;
            }
        if (!linear) continue;
        for (Z word=0;word<27;++word) {
            Z d=0,u=0,w=word;
            std::fill_n(rows,3,0);
            for (int j=0;j<3;++j,w/=3) {
                Z v=1+w%3;
                d+=v;
                u=std::max(u,v+cols[j]);
                for (int i=0;i<3;++i) rows[i]+=bit(i,j)*(v+2);
            }
            if (u<2) continue; // the sieve always has a positive multiplicity cap
            if (!Budget{3,d,u}.admits(3,*std::min_element(rows,rows+3),
                                      rows[0]+rows[1]+rows[2]))
                throw std::logic_error("feasible small incidence pattern rejected");
            ++checked;
        }
    }
    if (Budget{1,1,2}.admits(1,4,4) || Budget{1,1,2}.admits(2,3,6))
        throw std::logic_error("impossible samples accepted");
    std::cout<<"Small weighted incidence tests passed: "<<checked<<" feasible, 2 infeasible\n";
}
} // namespace
int main(int argc, char** argv) {
    if (argc!=2) return 2;
    const std::string arg=argv[1];
    if (arg=="test") { small(); return 0; }
    if (arg!="7" && arg!="8") return 2;
    const Z g=arg=="7"?7:8;
    for (Z k=(g==7?65:115); k<=(g==7?127:255); ++k) {
        const Stage s{k,g};
        std::cout<<k;
        for (Z part=0;part<=(g==7?10:8);++part)
            std::cout<<','<<s.count(part);
        std::cout<<",0\n";
    }
}
