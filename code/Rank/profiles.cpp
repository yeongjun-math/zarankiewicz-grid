// Six-direction consistency check for two ternary difference spaces.
// Complete search. No external input, randomness, or floating-point arithmetic.
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

using Counts = array<int,9>;
using Map = Counts;
using Costs = array<Counts,3>;
using Ids = vector<int>;

// Coordinates (u,v) are encoded by 3u+v.
int dot(int a, int b) { return (a/3*(b/3)+a%3*(b%3))%3; }
int det(int a, int b) { return (a/3*(b%3)-a%3*(b/3)+6)%3; }

vector<Map> maps() {
    vector<Map> result;
    for (int i=1;i<=8;++i) for (int j=1;j<=8;++j) if (det(i,j)) {
        Map g{};
        for (int t=0;t<9;++t) g[t]=3*dot(i,t)+dot(j,t);
        result.push_back(g);
    }
    return result;
}

Map transpose_map(const Map& g) {
    Map h{};
    for (int i=0;i<9;++i) h[i]=3*dot(g[3],i)+dot(g[1],i);
    return h;
}

string inverse_image(string w, const Map& g) {
    for (char& b:w) {
        auto it=find(g.begin(),g.end(),b-'0');
        if (it==g.end()) throw logic_error("noninvertible map");
        b=char('0'+(it-g.begin()));
    }
    return w;
}

// Nondecreasing words, one least representative per linear orbit.
vector<string> representatives(int n, const vector<Map>& gl) {
    vector<string> result;
    auto rec=[&](auto&& self,string s,int a,int b)->void {
        if (int(s.size())<n) {
            for (int i=s.empty()?1:s.back()-'0';i<=8;++i) {
                auto opposite=[i](char j){return i!=j-'0'&&!det(i,j-'0');};
                if (n>2&&any_of(s.begin(),s.end(),opposite)) continue;
                self(self,s+char(i+'0'),a+i/3,b+i%3);
            }
            return;
        }
        if (a%3||b%3) return;
        for (const Map& g:gl) {
            string y;
            for (char i:s) y+=char('0'+g[i-'0']);
            sort(y.begin(),y.end());
            if (y<s) return;
        }
        if (n>2&&s.front()==s.back()) return;
        if (n>=5&&count(s.begin(),s.end(),s.front())>=n-2) return;
        result.push_back(s);
    };
    rec(rec,"",0,0);
    return result;
}

struct Profile {
    Counts x{},bound{};
    Ids present,rep; // Nonzero labels and repeated nonzero labels
    int budget=0;
};
using Family=vector<Profile>;

// Exact weak compositions of 12 after excluding impossible labels.
Family profiles(const string& word) {
    int n=int(word.size());
    Family result;
    Profile p;
    int minimum[9][8]{};
    for (int i=0;i<9;++i) {
        int sum=0,twos=0;
        for (int k=0;k<n;++k) {
            int value=(1+dot(i,word[k]-'0'))%3;
            minimum[i][k]=value;
            sum+=value;
            twos+=(value==2);
        }
        if (sum>n||(sum==n&&twos==0&&i)) p.bound[i]=-1;
        else {
            if ((n-sum)%3) throw logic_error("word does not sum to zero");
            int q=(n-sum)/3;
            p.bound[i]=24+3*q*q+6*(n==8&&sum==2&&twos==1);
        }
    }
    auto rec=[&](auto&& self,int i,int left,int a,int b)->void {
        if (i<9) {
            int limit=p.bound[i]<0?0:(i?left:min(left,12-n));
            for (int k=0;k<=limit;++k) {
                p.x[i]=k;
                self(self,i+1,left-k,a+k*(i/3),b+k*(i%3));
            }
            return;
        }
        if (left||a%3||b%3) return;
        for (int k=0;k<n;++k) {
            int total=0;
            bool all_one=true;
            for (int j=0;j<9;++j) if (p.x[j]) {
                total+=p.x[j]*minimum[j][k];
                all_one&=minimum[j][k]==1;
            }
            if (total>12||all_one) return;
        }
        if (p.x[0]) {
            if (n==2) return; // No shared outer line for a two-row change
            for (int u=1;u<=8;++u) for (int t=1;t<u;++t)
                if (!det(t,u)&&p.x[t]&&p.x[u]) return;
            int m=12-p.x[0];
            int high=*max_element(p.x.begin()+1,p.x.end());
            if (high==m||(m>=5&&high>=m-2)) return;
        }
        Profile t=p;
        for (int j=1;j<9;++j) if (p.x[j]) {
            t.present.push_back(j);
            if (p.x[j]>1) {
                t.rep.push_back(j);
                t.budget+=p.bound[j];
            }
        }
        result.push_back(t);
    };
    rec(rec,0,12,0,0);
    return result;
}

// Entry [opposing profile][constant][line label]. The sentinel 99
// excludes an additional transverse class for a noncommon line.
vector<Costs> costs(const Family& p,const Map& g) {
    vector<Costs> result;
    for (const Profile& v:p) {
        Costs c{};
        for (int i=1;i<=8;++i) for (int h=0;h<3;++h) {
            int t=0;
            bool all_one=true;
            for (int j=0;j<9;++j) if (v.x[j]) {
                int val=(h+dot(g[i],j))%3;
                t+=v.x[j]*val;
                all_one&=val==1;
            }
            c[h][i]=all_one?99:t;
        }
        result.push_back(c);
    }
    return result;
}

bool compatible(const Profile& x,const Profile& y,
                const Counts& a,const Counts& b,int h) {
    if ((h==0&&x.x[0]!=y.x[0])||(h==2&&(x.x[0]||y.x[0]))) return false;
    for (int i:x.present) if (a[i]>12) return false;
    for (int j:y.present) if (b[j]>12) return false;
    return true;
}

struct Side {
    const Family& p;
    Ids active;
    vector<Costs> cost; // Costs incurred by lines on the OTHER side
    Side(const Family& a, const Map& g): p(a),active(a.size()),cost(costs(a,g)) {
        iota(active.begin(),active.end(),0);
    }
    bool prune(const Side& other);
    bool joint(const Side& other,const string& row,const string& actual);
};

bool Side::prune(const Side& other) {
    Ids keep;
    for (int i:active) {
        const auto& x=p[i];
        Costs mn;
        for (int h=0;h<3;++h) {
            mn[h].fill(1000); // Empty choice, exceeds every budget
            for (int j:other.active) {
                const auto& a=other.cost[j][h];
                if (!compatible(x,other.p[j],a,cost[i][h],h)) continue;
                int t=0;
                for (int k:x.rep) {
                    mn[h][k]=min(mn[h][k],a[k]);
                    t+=a[k];
                }
                mn[h][0]=min(mn[h][0],t); // Joint minimum for all repeats
            }
        }
        auto good=[&](int z,int o,int t) {
            auto sum=[&](int l){return z*mn[0][l]+o*mn[1][l]+t*mn[2][l];};
            if (sum(0)>x.budget) return false;
            for (int l:x.rep) if (sum(l)>x.bound[l]) return false;
            return true;
        };
        if (good(1,5,0)||(!x.x[0]&&(good(1,2,3)||good(4,2,0)))) keep.push_back(i);
    }
    active.swap(keep);
    return active.size()!=keep.size();
}

// Decide if one opposing direction admits a pattern against a fixed
// sextuple. Each recursion uses one of the still available symbols.
bool admits(const Profile& y, const array<int,6>& masks,
            const vector<Costs>& cost, const Ids& six) {
    Counts sum{};
    auto rec=[&](auto&& self,int t,int zeros,int ones,int twos)->bool {
        if (t==6) return true;
        for (int h=0;h<3;++h) {
            if (!(masks[t]>>h&1)||!(h==0?zeros:h==1?ones:twos)) continue;
            bool good=true;
            for (int b:y.rep) {
                sum[b]+=cost[six[t]][h][b];
                if (sum[b]>y.bound[b]) good=false;
            }
            if (good&&self(self,t+1,zeros-(h==0),ones-(h==1),twos-(h==2)))
                return true;
            for (int b:y.rep) sum[b]-=cost[six[t]][h][b];
        }
        return false;
    };
    return rec(rec,0,1,5,0)||rec(rec,0,1,2,3)||rec(rec,0,4,2,0);
}

// row uses the opposing seventh word. actual is our own seventh word
// in the same coordinates as our outer profiles.
bool Side::joint(const Side& other,const string& row,const string& actual) {
    int n=int(row.size());
    vector<bool> used(p.size());
    vector<vector<int>> flags(p.size());
    for (int i:active) {
        flags[i].resize(other.p.size());
        for (int j:other.active) for (int h=0;h<3;++h)
            if (compatible(p[i],other.p[j],other.cost[j][h],cost[i][h],h))
                flags[i][j]|=1<<h;
    }
    Ids six;
    Counts w{};
    vector<int> repeated;
    for (int k=1;k<=8;++k)
        if (count(row.begin(),row.end(),char('0'+k))>=2) repeated.push_back(k);
    auto rec=[&](auto&& self,size_t start)->void {
        if (six.size()<6) {
            for (size_t t=start;t<active.size();++t) {
                int i=active[t];
                const auto& x=p[i];
                bool pass=true;
                for (int j:x.present) if (w[j]&&x.x[j]>6) pass=false;
                for (int r:six) for (int j:p[r].present)
                    if (x.x[j]&&p[r].x[j]>6) pass=false;
                if (!pass) continue;
                for (int j=0;j<9;++j) w[j]+=x.x[j];
                six.push_back(i);
                self(self,t); // t also allowed again
                six.pop_back();
                for (int j=0;j<9;++j) w[j]-=x.x[j];
            }
            return;
        }
        for (int k:repeated) {
            int t=0;
            for (int b=0;b<9;++b) t+=w[b]*((1+dot(k,b))%3);
            if (6*t>144+9*n+54) return;
        }
        if (row=="138"&&w[8]<26) return;
        if (row=="113388"&&w[8]<36) return;
        for (int a:{1,3,4}) {
            int t=0;
            for (int b=1;b<9;++b) t+=w[b]*dot(a,b)*dot(a,b);
            for (char b:actual) t+=dot(a,b-'0')*dot(a,b-'0');
            if (t%3) return;
        }
        // A matched direction requires its own possible partner.
        array<bool,6> match{};
        bool unmatched=false;
        for (int j:other.active) {
            const auto& y=other.p[j];
            array<int,6> m{};
            bool pass=true;
            for (int i=0;i<6;++i) {
                m[i]=flags[six[i]][j];
                if (!m[i]) pass=false;
            }
            if (!pass) continue;
            if (!y.x[0]) {
                if (!unmatched) unmatched=admits(y,m,cost,six);
                continue;
            }
            for (int z=0;z<6;++z) if (m[z]&1) {
                bool yes=true;
                for (int i=0;i<6;++i) if (i!=z&&!(m[i]&2)) yes=false;
                for (int b:y.rep) {
                    int sum=0;
                    for (int i=0;i<6;++i) sum+=cost[six[i]][i!=z][b];
                    if (sum>y.bound[b]) yes=false;
                }
                if (yes) match[z]=true;
            }
        }
        for (int i=0;i<6;++i) if (p[six[i]].x[0]?!match[i]:!unmatched) return;
        for (int i:six) used[i]=true;
    };
    rec(rec,0);
    Ids keep;
    for (int i:active) if (used[i]) keep.push_back(i);
    active.swap(keep);
    return active.size()!=keep.size();
}

int main(int argc,char** argv) {
    if (argc!=2||string(argv[1]).size()!=1||argv[1][0]<'2'||argv[1][0]>'8')
        return 2;
    int n=argv[1][0]-'0';
    auto gl=maps();
    if (gl.size()!=48) return 3;
    auto words=representatives(n,gl);
    for (auto x:words) for (auto y:words) if (x<=y) {
        auto p=profiles(y),q=profiles(x);
        for (const Map& g:gl) {
            auto h=transpose_map(g);
            string t=inverse_image(x,g),u=inverse_image(y,h);
            if (n==2&&dot(t[0]-'0',y[0]-'0')) continue;
            Side A(p,h),B(q,g);
            int rounds=0,joint_rounds=0;
            while (!A.active.empty()&&!B.active.empty()) {
                ++rounds;
                bool ca=A.prune(B);
                bool cb=B.prune(A);
                if (!(ca||cb)) {
                    ++joint_rounds;
                    ca=A.joint(B,y,t);
                    cb=B.joint(A,x,u);
                }
                if (!(ca||cb)) {
                    cerr<<"Surviving case "<<x<<" "<<y<<" "<<g[3]<<g[1]<<'\n';
                    return 4;
                }
            }
            cout<<x<<" "<<y<<" "<<g[3]<<g[1]<<" "<<p.size()<<" "<<q.size()
                <<" "<<rounds<<" "<<joint_rounds<<'\n';
        }
    }
}
