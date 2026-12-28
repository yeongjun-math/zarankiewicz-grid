// Finite obstructions to two types of ternary relations on four directions.
// C++17. There is no instance file. Every choice is generated below.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using Word = uint64_t;
using V4 = array<int,4>;
using Signed = array<int,24>;
using Tri = array<int,3>;
using Blocks = array<Tri,16>;
using Palette = array<array<int,6>,4>;

void check(bool ok) {
    if (!ok) throw runtime_error("failed invariant or unexcluded configuration");
}
int mod(int a) { return (a % 3 + 3) % 3; }
int add(int a,int b) { return mod(a/3+b/3)*3+mod(a+b); }
int sub(int a,int b) { return mod(a/3-b/3)*3+mod(a-b); }
int form(int d,int v) {
    int x=v/3, y=v%3;
    return V4{x,y,mod(x-y),mod(-x-y)}[d];
}
// Signed line IDs 0..23 in four groups of six. The other 24 have sign zero.
int dir(int a) { return (a%24)/6; }
int line(int d,int sign,int partner) {
    check(d!=partner);
    return 6*d+3*(sign-1)+partner-(partner>d);
}
int signof(int id) { return id>=24 ? 0 : 1+(id%6)/3; }
int missing(Tri t) { return 6-dir(t[0])-dir(t[1])-dir(t[2]); }
int sortkey(Word m) { return __builtin_popcountll(m); }
vector<V4> quartets, crossPairs; // latter entries: +, -, missing direction, missing direction
vector<Blocks> partitions;

void split(array<Word,24> left,Blocks &part,int depth) {
    int v=0;
    while(v<24 && !left[v]) ++v;
    if(v==24) {
        check(depth==16);
        partitions.push_back(part);
        return;
    }
    check(depth<16);
    int w=__builtin_ctzll(left[v]);
    for(Word pool=left[v]&left[w];pool;pool&=pool-1) {
        Tri tri{v,w,__builtin_ctzll(pool)};
        auto next=left;
        for(int i:tri) for(int j:tri) next[i]&=~(Word(1)<<j);
        part[depth]=tri;
        split(next,part,depth+1);
    }
}

void geometry() {
    bool paired[24][24]{};
    for(int i=0;i<4;i++) for(int j=i+1;j<4;j++) {
        int k=0,l=3;
        while(k==i || k==j) k++;
        while(l==i || l==j) l--;
        V4 q{line(i,1,j),line(j,1,i),line(k,2,l),line(l,2,k)};
        for(int a:q) for(int b:q) paired[a][b]=true;
        quartets.push_back(q);
    }
    array<Word,24> left{};
    int total=0;
    for(int i=0;i<24;i++) for(int j=0;j<24;j++)
        if(signof(i)==1 && dir(i)!=dir(j) && !paired[i][j]) {
            if(signof(j)==1) { left[i]|=Word(1)<<j; ++total; }
            else {
                int a=0,b=3;
                while(a==dir(i)||a==dir(j)) a++;
                while(b==dir(i)||b==dir(j)) b--;
                crossPairs.push_back({i,j,a,b});
            }
        }
    check(total==96 && crossPairs.size()==84 && quartets.size()==6);
    Blocks part{};
    split(left,part,0);
    check(partitions.size()==40);
}
Tri shift(Tri t,int delta) { for(int &v:t) v+=delta; return t; }

struct Event {
    Tri signedIds;       // -1 as a third ID denotes just two signed lines
    int dirA,dirB,want;  // dirB=-1 for a triple, want is the sum of the remaining labels
};
using Events = array<Event,116>;
struct Option { int a,b; }; // b=-1 for one zero line

// Disjoint pair sets. A point uses every pair between its zero lines and
// its signed lines, and the pair of zero lines when there are two.
struct Pairs {
    array<Word,48> neighbors{};
    bool free(int a,int b) const { return !(neighbors[a]&(Word(1)<<b)); }
    void toggle(int a,int b) {
        neighbors[a]^=Word(1)<<b;
        neighbors[b]^=Word(1)<<a;
    }
    bool possible(const Event& e, Option q) const {
        Word m=Word(1)<<q.a;
        if(q.b>=0) {
            if(!free(q.a,q.b)) return false;
            m|=Word(1)<<q.b;
        }
        for(int x:e.signedIds) if(x>=0 && (neighbors[x]&m)) return false;
        return true;
    }
    void update(const Event& e,Option q) {
        if(q.b>=0) toggle(q.a,q.b);
        for(int x:e.signedIds) if(x>=0) {
            toggle(x,q.a);
            if(q.b>=0) toggle(x,q.b);
        }
    }
};

// Try assigning actual zero lines. A complete assignment of the 116
// points still need not extend over the all-zero points.
struct Realization {
    Pairs used;
    array<vector<Option>,116> domain;
    array<int,116> order;
    const Events &events;
    const Palette &zero;
    uint64_t nodes=0,complete=0;
    Realization(const Events &e,const Palette &z):events(e),zero(z) {}
    void prepare(bool anchor) {
        // With both residual values prescribed, equal-label zero lines may
        // be numbered by where they meet the first signed line in the next group.
        int seen[4][9]{};
        for(int i=0;i<116;i++) {
            order[i]=i;
            auto e=events[i];
            int x=e.dirA,y=e.dirB;
            auto choices=[&](int d,int value) {
                vector<int> ids;
                for(int j=0;j<6;j++)
                    if(value<0 || zero[d][j]==value) ids.push_back(24+6*d+j);
                if(anchor && value>=0) {
                    for(int v:e.signedIds) if(v==6*((d+1)%4)) {
                        int rank=seen[d][value]++;
                        if(rank>=int(ids.size())) return vector<int>{};
                        return vector<int>{ids[rank]};
                    }
                }
                return ids;
            };
            if(y<0) {
                for(int a:choices(x,e.want)) domain[i].push_back({a,-1});
            } else {
                // For anchored calls the two values have been packed into want.
                auto left=choices(x,anchor?e.want/3:-1);
                auto right=choices(y,anchor?e.want%3:-1);
                for(int a:left) for(int b:right)
                        if(anchor || add(zero[x][a%6],zero[y][b%6])==e.want)
                            domain[i].push_back({a,b});
            }
        }
    }
    bool test(int start) {
        ++nodes;
        if(start==116) { ++complete; return true; }
        int best=99, where=start;
        for(int k=start;k<116;k++) {
            int i=order[k],n=0;
            for(auto q:domain[i]) if(used.possible(events[i],q) && ++n>=best) break;
            if(!n) return false;
            if(n<best) { best=n; where=k; if(n==1) break; }
        }
        swap(order[start],order[where]);
        int i=order[start];
        for(auto q:domain[i]) if(used.possible(events[i],q)) {
            used.update(events[i],q);
            if(test(start+1)) return true;
            used.update(events[i],q);
        }
        return false;
    }
};

// Cover every pair from two different groups of twelve exactly once.
// Each possible point contributes six columns. The traversal retains an
// explicit list of live choices per column via reversible deletion counts.
struct Exact {
    using Row=array<int,6>;
    vector<Row> rows;
    vector<vector<int>> bucket;
    vector<int> blocked,left,open;
    uint64_t visits=0;
    Exact():bucket(48*48),left(48*48) {
        for(int i=0;i<48;i++) for(int j=i+1;j<48;j++)
            if(dir(i)!=dir(j)) open.push_back(i*48+j);
        check(open.size()==864);
    }
    void append(V4 v) {
        sort(v.begin(),v.end());
        Row row{};
        int k=0;
        for(int i=0;i<4;i++) for(int j=i+1;j<4;j++) {
            check(dir(v[i])!=dir(v[j]));
            row[k]=48*v[i]+v[j];
            ++left[row[k]];
            bucket[row[k++]].push_back(int(rows.size()));
        }
        rows.push_back(row);
        blocked.push_back(0);
    }
    void prepare(const Realization &r) {
        for(auto q:quartets) append(q);
        for(int i=0;i<116;i++) for(auto o:r.domain[i]) {
            Tri t=r.events[i].signedIds;
            append({t[0],t[1],t[2]<0 ? o.b:t[2],o.a});
        }
        for(int i=0;i<6;i++) for(int j=0;j<6;j++)
        for(int a=0;a<6;a++) for(int b=0;b<6;b++) {
           if((r.zero[0][i]+r.zero[1][j]+r.zero[2][a]+r.zero[3][b])%3==0)
               append({24+i,30+j,36+a,42+b});
        }
    }
    bool search(int depth=0) {
        ++visits;
        if(depth==144) return true;
        int best=-1;
        for(int col:open) if(left[col]>=0) {
            if(left[col]==0) return false;
            if(best<0 || left[col]<left[best]) best=col;
            if(left[best]==1) break;
        }
        check(best>=0);
        for(int choice:bucket[best]) if(!blocked[choice]) {
            // No newly blocked row intersects a previously covered column.
            for(int col:rows[choice]) for(int r:bucket[col]) if(++blocked[r]==1)
                for(int c:rows[r]) --left[c];
            for(int col:rows[choice]) {check(!left[col]); left[col]=-1;}
            if(search(depth+1)) return true;
            for(int col:rows[choice]) left[col]=0;
            for(int col:rows[choice]) for(int r:bucket[col]) if(--blocked[r]==0)
                for(int c:rows[r]) ++left[c];
        }
        return false;
    }
};
using TripleSet=array<vector<Tri>,4>;
vector<Signed> assign(const TripleSet &perms,int sign) {
    vector<Signed> out;
    for(auto a:perms[0]) for(auto b:perms[1]) for(auto c:perms[2]) for(auto d:perms[3]) {
        Signed x{};
        int i=3*(sign-1);
        for(auto p:{a,b,c,d}) { for(int j=0;j<3;j++) x[i+j]=p[j]; i+=6; }
        out.push_back(x);
    }
    return out;
}
vector<Tri> variants(Tri a,bool fixZero=false) {
    sort(a.begin(),a.end());
    vector<Tri> out;
    do {
        if(!fixZero || !a[0]) out.push_back(a);
    } while(next_permutation(a.begin(),a.end()));
    return out;
}
void fillEvents(Events &ev,const Signed &label,int t,
                const Blocks &pos,const Blocks &neg) {
    int i=0;
    for(int s=0;s<2;s++) for(Tri tri:(s?neg:pos)) {
        tri=shift(tri,3*s);
        int val=t;
        for(int v:tri) val=sub(val,label[v]);
        ev[i++]={tri,missing(tri),-1,val};
    }
    for(auto p:crossPairs)
        ev[i++]={{p[0],p[1],-1},p[2],p[3],sub(sub(t,label[p[0]]),label[p[1]])};
    check(i==116);
}
Tri fiber(int i,int a) {
    Tri t{}; int n=0;
    for(int x=0;x<9;x++) if(form(i,x)==a) {check(n<3);t[n++]=x;}
    check(n==3);
    return t;
}

struct Mixed {
    uint64_t signedCount=0, compatible=0, trials=0, nodes=0;
    void run() {
        for(int u=0;u<3;u++) for(int v=0;v<3;v++) {
            V4 c{0,0,u,v};
            TripleSet plus,minus;
            for(int i=0;i<4;i++) {
                plus[i]=variants(fiber(i,c[i]),i<2);
                minus[i]=variants(fiber(i,mod(-c[i])));
            }
            auto pp=assign(plus,1), mm=assign(minus,2);
            check(pp.size()==144 && mm.size()==1296);
            // Enumerate both permutations directly. The six sums must agree.
            for(auto a:pp) for(auto b:mm) {
                int t=-1;
                bool ok=true;
                for(auto q:quartets) {
                    int r=add(add(a[q[0]],a[q[1]]),add(b[q[2]],b[q[3]]));
                    if(t>=0 && t!=r) {ok=false; break;}
                    t=r;
                }
                if(!ok) continue;
                ++signedCount;
                Signed label=a;
                for(int w=0;w<24;w++) label[w]+=b[w];
                for(auto &p:partitions) for(auto &n:partitions) {
                    Events ev;
                    fillEvents(ev,label,t,p,n);
                    V4 need{};
                    for(int k=0;k<32;k++)
                        need[ev[k].dirA]|=1<<form(ev[k].dirA,ev[k].want);
                    if(*max_element(need.begin(),need.end())==7) continue;
                    ++compatible;
                    Palette z{};
                    auto extend=[&](auto &self,int i)->void {
                        if(i==4) {
                            ++trials;
                            Realization test(ev,z);
                            test.prepare(false);
                            check(!test.test(0));
                            nodes+=test.nodes;
                            return;
                        }
                        for(int x=0;x<3;x++) for(int y=x;y<3;y++) {
                            if(need[i]&~((1<<x)|(1<<y))) continue;
                            for(int a=0;a<3;a++) {
                                z[i][a]=fiber(i,x)[a];
                                z[i][3+a]=fiber(i,y)[a];
                            }
                            self(self,i+1);
                        }
                    };
                    extend(extend,0);
                }
            }
        }
        cout<<"mixed "<<signedCount<<" "<<compatible<<" "<<trials<<" "<<nodes<<"\n";
    }
};

// A point projects to a quartet when the four normalized entries are nonzero.
// There are 16 mask positions per projection for the set of plus directions.
// Three further flags record the projections on each incident signed line.
constexpr Word mask48=(Word(1)<<48)-1;
constexpr Word borrow=0x888888888888ULL;
Word cost(int i,int b) { return Word(1)<<(4*(3*i+b)); }
struct Record {
    Word global=0, local[24]{}, stock[24]{};
    bool allowed(int u,Word amount,Word marks) const {
        return !((global|local[u])&marks) && !((stock[u]-amount)&borrow);
    }
    void use(int u,Word amount,Word marks) {
        stock[u]-=amount;
        local[u]|=marks&~mask48;
    }
};
struct Both { Word amount,marks; int code; };
struct Double {
    uint64_t profiles=0,signedCount=0,patterns=0,branches=0,lifts=0,nodes=0;
    V4 m;                 // each entry encodes the two modes as 3*r+s
    Palette zero;
    Signed y;
    Events ev{};
    array<array<Both,3>,84> opt;
    array<int,84> order;
    array<array<int,7>,24> on{};
    using Choices = array<int,84>;
    int count(int i,int a,int b) const {
        return (a==0)+(b==0)+(mod(a-b)==m[i]/3)+(mod(-a-b)==m[i]%3);
    }
    Word mark(V4 a,V4 b) const {
        Word flags=0;
        for(int p=0;p<3;p++) {
            int plus=0;
            for(int i=0;i<4;i++) {
                int r=p==0?b[i]:p==1?mod(a[i]-b[i]-m[i]/3):mod(-a[i]-b[i]-m[i]%3);
                if(!r) { plus=-1;break; }
                if(r==1) plus|=1<<i;
            }
            if(plus>=0) {
                check(sortkey(plus)==2);
                flags|=(Word(1)<<(16*p+plus))|(Word(1)<<(48+p));
            }
        }
        return flags;
    }
    bool update(Record &r, V4 ids) const {
        V4 a{},b{};
        int sum=0;
        Word amount=0;
        for(int u:ids) if(u>=0) {
            a[dir(u)]=signof(u); b[dir(u)]=y[u]; sum+=y[u];
        }
        if(ids[3]<0) {
            int i=missing({ids[0],ids[1],ids[2]});
            b[i]=mod(-sum); amount=cost(i,b[i]);
        } else check(sum%3==0);
        Word f=mark(a,b);
        for(int u:ids) if(u>=0) {
            if(!r.allowed(u,amount,f)) return false;
            r.use(u,amount,f);
        }
        r.global|=f&mask48;
        return true;
    }
    bool piece(Record &r,const Blocks &p,int delta) const {
        for(auto a:p) if(!update(r,{a[0]+delta,a[1]+delta,a[2]+delta,-1})) return false;
        return true;
    }
    // Each signed line has exactly seven still undecided intersections. Test
    // whether its quotas can be met, without assigning the other lines.
    bool local(const Record &r,int u,Choices &choices) const {
        array<int,7> support{},picked{},edges=on[u];
        auto visit=[&](auto &self,int depth,Word left,Word flags)->void {
            if(depth==7) {
                for(int i=0;i<7;i++) support[i]|=picked[i];
                return;
            }
            int e=edges[depth];
            for(int bits=choices[e];bits;bits&=bits-1) {
                int k=__builtin_ctz(unsigned(bits));
                auto option=opt[e][k];
                if((flags&option.marks) || ((left-option.amount)&borrow)) continue;
                picked[depth]=1<<k;
                self(self,depth+1,left-option.amount,flags|option.marks);
            }
        };
        visit(visit,0,r.stock[u],r.local[u]|r.global);
        if(!support[0]) return false;
        for(int i=0;i<7;i++) choices[edges[i]]=support[i];
        return true;
    }
    // Search by the most restricted individual crossing. Quotas and marks
    // are consumed when each crossing is chosen, with no fixed-point pruning.
    void branch(int depth,Record &r,const Choices &choices) {
        if(depth==84) {
            ++lifts;
            Realization test(ev,zero);
            test.prepare(true);
            Exact cover; cover.prepare(test);
            check(!cover.search());
            nodes+=cover.visits;
            return;
        }
        int where=-1,best=4,chosen=0;
        for(int j=depth;j<84;j++) {
            int e=order[j],a=crossPairs[e][0],b=crossPairs[e][1],bits=0;
            for(int k=0;k<3;k++) if(choices[e]&(1<<k)) {
                auto p=opt[e][k];
                if(r.allowed(a,p.amount,p.marks) && r.allowed(b,p.amount,p.marks)) bits|=1<<k;
            }
            if(!bits) return;
            if(sortkey(bits)<best) { best=sortkey(bits);where=j;chosen=bits; }
            if(best==1) break;
        }
        if(best>1) ++branches;
        swap(order[depth],order[where]);
        int e=order[depth],a=crossPairs[e][0],b=crossPairs[e][1];
        for(int bits=chosen;bits;bits&=bits-1) {
            auto p=opt[e][__builtin_ctz(unsigned(bits))];
            Record next=r;
            next.global|=p.marks&mask48;
            next.use(a,p.amount,p.marks); next.use(b,p.amount,p.marks);
            ev[32+e].want=p.code;
            branch(depth+1,next,choices);
        }
    }
    void continuePattern(Record &r,const Blocks &pos,const Blocks &neg) {
        ++patterns;
        Choices choices{};
        for(int e=0;e<84;e++) {
            auto [u,v,i,j]=crossPairs[e];
            V4 a{},b{}; a[dir(u)]=1; a[dir(v)]=2;
            b[dir(u)]=y[u]; b[dir(v)]=y[v];
            for(int t=0;t<3;t++) {
                b[i]=t; b[j]=mod(-y[u]-y[v]-t);
                Word amount=cost(i,t)+cost(j,b[j]);
                if(((r.stock[u]-amount)|(r.stock[v]-amount))&borrow) continue;
                Word flag=mark(a,b);
                if((r.global|r.local[u]|r.local[v])&flag) continue;
                opt[e][t]={amount,flag,3*t+b[j]};
                choices[e]|=1<<t;
            }
            if(!choices[e]) return;
            order[e]=e;
        }
        for(int u=0;u<24;u++) if(!local(r,u,choices)) return;
        fillEvents(ev,y,0,pos,neg);
        branch(0,r,choices);
    }
    void fixedModes() {
        ++profiles;
        Word total=0;
        TripleSet perm[2];
        for(int d=0;d<4;d++) for(int a=0;a<3;a++) {
            int index=0;
            Tri seq{};
            for(int b=0;b<3;b++) for(int k=0;k<count(d,a,b);k++) {
                if(a==0) {
                    check(index<6); zero[d][index++]=b; total+=cost(d,b);
                } else { check(index<3); seq[index++]=b; }
            }
            check(index==(a==0?6:3));
            if(a) perm[a-1][d]=variants(seq);
        }
        auto pos=assign(perm[0],1),neg=assign(perm[1],2);
        for(auto &p:pos) for(auto &n:neg) {
            bool good=true;
            for(auto &q:quartets)
                if((p[q[0]]+p[q[1]]+n[q[2]]+n[q[3]])%3) {good=false;break;}
            if(!good) continue;
            ++signedCount;
            for(int j=0;j<24;j++) y[j]=p[j]+n[j];
            Record init;
            for(auto &x:init.stock) x=total;
            for(auto &q:quartets) if(!update(init,q)) {good=false;break;}
            if(!good) continue;
            for(auto &a:partitions) {
                Record r=init;
                if(!piece(r,a,0)) continue;
                for(auto &b:partitions) {
                    Record s=r;
                    if(piece(s,b,3)) continuePattern(s,a,b);
                }
            }
        }
    }
    void run() {
        Signed sizes{};
        for(int e=0;e<84;e++) for(int v:{crossPairs[e][0],crossPairs[e][1]}) {
            check(sizes[v]<7); on[v][sizes[v]++]=e;
        }
        for(int n:sizes) check(n==7);
        for(int a=0;a<9;a++) for(int b=a;b<9;b++) for(int c=b;c<9;c++) {
            int d=sub(0,add(a,add(b,c)));
            if(d<c) continue;
            m={a,b,c,d};
            auto before=array<uint64_t,5>{signedCount,patterns,branches,lifts,nodes};
            fixedModes();
            cout<<"profile "<<a<<b<<c<<d<<" "<<signedCount-before[0]<<" "<<patterns-before[1]
                <<" "<<branches-before[2]<<" "<<lifts-before[3]<<" "<<nodes-before[4]<<"\n";
        }
        cout<<"double "<<profiles<<" "<<signedCount<<" "<<patterns<<" "
            <<branches<<" "<<lifts<<" "<<nodes<<"\n";
    }
};

// A small positive control for the exact-cover kernel. The direct product
// of the fields of orders 3 and 4 gives two orthogonal Latin squares.
void controls() {
    for(int a=0;a<9;a++) for(int b=0;b<9;b++) check(sub(add(a,b),b)==a);
    for(int x=0;x<12;x++) for(int y=0;y<12;y++) if(x!=y)
        for(int a=0;a<=4;a++) for(int b=0;b<=4;b++) {
            Word i=Word(1)<<(4*x), j=Word(1)<<(4*y);
            check(bool((i*a+j*b-i-j)&borrow)==(!a || !b));
        }
    auto id=[](int i,int x) { return 6*i+(x%6)+(x>=6?24:0); };
    Exact good,bad;
    for(int x=0;x<12;x++) for(int y=0;y<12;y++) {
        int c=mod(x/4+y/4)*4+((x%4)^(y%4));
        int d=mod(x/4-y/4)*4+((x%4)^V4{0,2,3,1}[y%4]);
        V4 row{id(0,x),id(1,y),id(2,c),id(3,d)};
        good.append(row);
        if(x||y) bad.append(row);
    }
    check(good.search() && !bad.search());
    Pairs p;
    Event e{{0,6,-1},2,3,0};
    Option q{36,42};
    check(p.possible(e,q));
    p.update(e,q);
    check(!p.possible(e,q));
    p.update(e,q);
    check(p.possible(e,q));
}
int main(int argc,char **argv) {
    if(argc!=2 || (string(argv[1])!="control" && string(argv[1])!="enumerate")) return 2;
    geometry();
    controls();
    cout<<"triangles "<<partitions.size()<<"\n";
    if(string(argv[1])=="enumerate") {
        Mixed mixed; mixed.run();
        Double both; both.run();
        cout<<"survivors 0 0\n";
    }
}
