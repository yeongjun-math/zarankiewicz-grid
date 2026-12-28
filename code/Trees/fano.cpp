// Enumerate borders of the seven-point plane. Record explicit witnesses
// for both minima, with no assumption that the two optima occur together.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Mask = unsigned int;
using Board = std::array<Mask,8>;
int bits(Mask m) { return __builtin_popcount(m); }
int choose2(int x) { return x*(x-1)/2; }
void check(bool ok) {
    if (!ok) throw std::runtime_error("inconsistent Fano enumeration");
}
struct Best {
    int value = 1000;
    Board witness{};
    void offer(const Board& b, int v) {
        if (v < value) { value = v; witness = b; }
    }
};
int main() {
    // Points are the nonzero vectors of F_2^3 indexed by their values minus one.
    Board plane{};
    int lines = 0;
    for (int a=1; a<8; ++a) for (int b=a+1; b<8; ++b) {
        int c = a^b;
        if (c>b) plane.at(lines++) = (1u<<(a-1)) | (1u<<(b-1)) | (1u<<(c-1));
    }
    check(lines==7);
    for (int i=0; i<7; ++i) for (int j=0; j<i; ++j) check(bits(plane[i]&plane[j])==1);
    std::array<Best,16> count, depth;
    std::uint64_t total = 0, positive = 0;
    for (Mask A=0; A<128; ++A) for (Mask B=0; B<128; ++B) {
        Board b = plane;
        struct Cell { int i,j; };
        std::vector<Cell> change;
        for (int i=0; i<7; ++i) if ((B>>i)&1u) {
            b[i] |= 128u;
            for (int j=0; j<7; ++j)
                if ((b[i]&A)&(1u<<j)) change.push_back({i,j});
        }
        check(change.size()<=21);
        int excess = bits(A)+bits(B);
        // Binary reflected Gray code, beginning with no deletions.
        for (Mask z=0; z<(1u<<change.size()); ++z) {
            if (z) {
                auto [i,j] = change.at(__builtin_ctz(z));
                b[i] ^= 1u<<j;
                excess += ((b[i]>>j)&1u) ? 1 : -1;
            }
            total += 2;
            if (excess < 0) continue;
            // In an old line L, pairs from A give rectangles on the
            // new row. The transposed count handles the new column.
            int a[7]{}, c[7]{}, join = 0, pairs = 0;
            for (int i=0; i<7; ++i) {
                a[i]=bits(b[i]&A);
                pairs += choose2(a[i]);
                if ((B>>i)&1u) {
                    join += a[i];
                    for (int j=0; j<7; ++j) c[j] += (b[i]>>j)&1u;
                }
            }
            for (int w:c) pairs += choose2(w);
            // Split every mark's load into a contribution independent
            // of the corner and one due to marking the corner.
            int borderP[7]{}, borderL[7]{}, old[2]{};
            for (int i=0; i<7; ++i) for (int j=0; j<7; ++j) if ((b[i]>>j)&1u) {
                int x = (A>>j)&1u, y = (B>>i)&1u;
                int s = x*(a[i]-1), r = y*(c[j]-1);
                borderP[j]+=s; borderL[i]+=r;
                old[x*y] = std::max(old[x*y], s+r);
            }
            for (int corner:{0,1}) {
                int u=excess+corner;
                if (u<1) continue;
                ++positive;
                int rho = std::max({corner*join, old[0], old[1]+(join>0 ? corner:0)});
                for (int i=0; i<7; ++i) {
                    if ((A>>i)&1u) rho=std::max(rho,borderP[i]+corner*c[i]);
                    if ((B>>i)&1u) rho=std::max(rho,borderL[i]+corner*a[i]);
                }
                b[7]=A|(static_cast<Mask>(corner)<<7);
                int t=pairs+corner*join;
                check(t>=(u-2)*(u-2)/4 && 2*rho+3>=u);
                count.at(u).offer(b,t);
                depth.at(u).offer(b,rho);
            }
        }
    }
    std::cout<<total<<' '<<positive<<'\n';
    for (int u=1; u<=15; ++u) {
        check(count[u].value<1000 && depth[u].value<1000);
        std::cout<<u<<' '<<count[u].value<<' '<<depth[u].value;
        for (const auto& w:{count[u].witness,depth[u].witness})
            for (Mask m:w) std::cout<<' '<<m;
        std::cout<<'\n';
    }
}
