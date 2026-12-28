"""Finite checks on both triangle squares. Use 'full' for the 63-orbit search."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import os
import subprocess
import sys
import tempfile

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from groups import verify_groups

CERT=HERE.parents[1]/"certificates"/"Cyclic"
VALUES=range(11)
NZ=range(1,11)
DIGITS="0123456789a"


def require(ok,why):
    if not ok:
        raise ValueError(why)


def maps(q):
    # Enumerate by ascending input, independently of the C++ difference order.
    def generate(row,seen,used):
        x=len(row)
        if x==q:
            yield row
        else:
            for y in range(1,q):
                z=(y-x)%q
                if y not in seen and z not in used:
                    yield from generate(row+(y,),seen|{y},used|{z})
    return set(generate((0,),{0},{0}))


def encode(p):
    return "".join(DIGITS[y] for y in p)


def representatives(space):
    # Two coordinate transpositions on (0,x,y), followed by re-centring,
    # and multiplication by 2 generate all relabellings used in the search.
    unseen=set(space)
    require({pow(2,j,11) for j in range(10)}==set(NZ),"scalar generator")
    out={}
    while unseen:
        root=min(unseen)
        current=[root]
        found={root}
        while current:
            p=current.pop()
            for perm in (tuple(p.index(i) for i in VALUES),
                         tuple((p[-i]+i)%11 for i in VALUES),
                         tuple(2*p[6*i%11]%11 for i in VALUES)):
                require(perm in unseen,"orbit closure")
                if perm not in found:
                    found.add(perm)
                    current.append(perm)
        unseen-=found
        out[encode(root)]=len(found)
    return out


def counts(text,reps):
    rows=[s.split() for s in text.splitlines()]
    require(len(rows)==len(reps)==63,"missing or extra count")
    for row,(key,n) in zip(rows,reps.items(),strict=True):
        require(len(row)==10 and row[0]==key and int(row[1])==n,"wrong orbit")
        nums=list(map(int,row[2:]))
        require(nums==sorted(nums,reverse=True) and nums[-1]==0,"prefix counts")
    total=[sum(int(row[k]) for row in rows) for k in range(2,10)]
    require(total==[104452666,42570461,12089120,1491890,77632,1366,6,0],"totals")
    require(sum(int(r[1])*int(r[2]) for r in rows)==5700790200,"weighted total")
    return rows


def follow(record,space):
    require(len(record)==11 and all(x in space for x in record),"bad family")
    h,*family=[space[x] for x in record]
    parts=[]
    for i,r in enumerate(family,1):
        require(r[i]==h[i],"incorrect hole")
        part={(x,r[x]) for x in NZ if x!=i}
        require(all(part.isdisjoint(old) for old in parts),"overlap at origin")
        parts.append(part)
    require(len(set.union(*parts))==90,"missing grid cell")
    ways=[set()]
    individual=[]
    for b in range(7):
        targets=[int(b not in (h[i],(h[i]-i)%11)) for i in NZ]
        options=[]
        for r in space.values():
            line={(x,(b+r[x])%11) for x in NZ}
            if all(len(line & part)==goal for part,goal in zip(parts,targets)):
                options.append(line)
        individual.append(len(options))
        ways=[u|v for u in ways for v in options if u.isdisjoint(v)]
        if b==5:
            require(len(ways)==1,"nonunique six-line extension")
    require(not ways,"surviving seventh line")
    return individual[-1]


def read_rules(text):
    rows=[list(map(int,s.split())) for s in text.splitlines()]
    require(len(rows)==31,"wrong number of cuts")
    for row in rows:
        require(len(row)==77 and min(row)>=-10**8 and max(row)<=10**8,"invalid cut")
        require(row[0]>0 and row[1]>=0,"invalid right-hand side")


def examples():
    for q,n in [(3,1),(5,3),(7,19)]:
        require(len(maps(q))==n,"small orthomorphism count")
    valid=(CERT/"rules.txt").read_text()
    read_rules(valid)
    for text in (valid+"\n","0 "+valid.split(maxsplit=1)[1],valid[:-5]):
        try:
            read_rules(text)
        except ValueError:
            continue
        raise RuntimeError("malformed cut accepted")
    print("Small orders and invalid certificates checked.")


def verify():
    universe=maps(11)
    require(len(universe)==3441,"orthomorphism count")
    reps=representatives(universe)
    require(Counter(reps.values())=={3:1,6:3,30:4,60:55},"orbit distribution")
    data=counts((CERT/"counts.txt").read_text(),reps)
    index={encode(m):m for m in universe}
    hits=[s.split() for s in (CERT/"stars.txt").read_text().splitlines()]
    require([r[0] for r in hits]==[r[0] for r in data for _ in range(int(r[8]))],
            "incomplete list at length six")
    require([follow(r,index) for r in hits]==[0,0,2,0,0,2],"seventh-line choices")
    print("Checked 3441 maps, 63 recorded counts and all six terminal families.")
    verify_groups()
    return data,hits


def compile_program(name,tmp):
    target=Path(tmp)/name
    subprocess.run([os.environ.get("CXX","c++"),"-O3","-std=c++17",str(HERE/(name+".cpp")),
                    "-o",str(target)],check=True)
    return target


def replay(opts,data,hits):
    with tempfile.TemporaryDirectory() as tmp:
        binary=compile_program("distance",tmp)
        raw=(CERT/"rules.txt").read_text()
        read_rules(raw)
        observed=subprocess.check_output([binary],input=raw,text=True)
        require(observed==(CERT/"distance.txt").read_text(),"distance replay")
        print(observed,end="")
        binary=compile_program("stars",tmp)
        census=subprocess.check_output([binary],text=True)
        require(census=="".join(f"{r[0]} {r[1]}\n" for r in data),"C++ orbits")
        if opts.mode!="full":
            print("Distance search complete. Use full for a fresh star search.")
            return
        require(1<=opts.first<=opts.last<=63 and opts.jobs>=1,"invalid search range")
        # A checkpoint is a successful past run, never a proof of a fresh run.
        key=sha256((HERE/"stars.cpp").read_bytes()).hexdigest()
        folder=opts.cache/key
        folder.mkdir(parents=True,exist_ok=True)
        def one(i):
            row=data[i-1]
            expected="".join("final "+" ".join(r)+"\n" for r in hits if r[0]==row[0])
            expected+="count "+" ".join(row)+"\n"
            path=folder/f"{i:02}.txt"
            if path.exists() and not opts.fresh and path.read_text()==expected:
                return f"Orbit {i} resumed from checkpoint"
            output=subprocess.check_output([binary,str(i)],text=True)
            require(output==expected,f"orbit {i} mismatch")
            with tempfile.NamedTemporaryFile(mode="w",dir=folder,delete=False) as tmpfile:
                tmpfile.write(output)
            os.replace(tmpfile.name,path)
            return f"Orbit {i} recomputed"
        with ThreadPoolExecutor(opts.jobs) as pool:
            for line in pool.map(one,range(opts.first,opts.last+1)):
                print(line,flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode",choices=("test","verify","reproduce","full"))
    parser.add_argument("--first",type=int,default=1)
    parser.add_argument("--last",type=int,default=63)
    parser.add_argument("--jobs",type=int,default=1)
    parser.add_argument("--cache",type=Path,default=Path("build")/"cyclic")
    parser.add_argument("--fresh",action="store_true")
    args=parser.parse_args()
    if args.mode=="test":
        examples()
    else:
        raw_data,records=verify()
        if args.mode!="verify":
            replay(args,raw_data,records)
