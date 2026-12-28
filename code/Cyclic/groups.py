"""Check the two larger proper transitive group cases by direct multiplication."""


def require(v):
    if not v:
        raise ValueError("group or cover check failed")


E=tuple(range(11))
SHIFT=tuple((x+1)%11 for x in E)
SMALL=(1,5,2,9,3,0,6,8,10,4,7)
LARGE=(0,1,6,9,5,3,10,2,8,4,7)


def times(p,q):
    return tuple(p[k] for k in q)


def inverse(p):
    return tuple(p.index(j) for j in E)


def generated(g,size):
    require(sorted(g)==list(E))
    seen={E}
    active=[E]
    while active:
        h=active.pop()
        for a in [SHIFT,g]:
            x=times(h,a)
            if x not in seen:
                seen.add(x)
                active.append(x)
                require(len(seen)<=size)
    require(len(seen)==size and {p[0] for p in seen}==set(E))
    return seen


def orbit_and_covers(group):
    # Conjugation and inversion preserve pairwise graph disjointness.
    def disjoint(a,b):
        return all(a[i]!=b[i] for i in E)
    deranged={g for g in group if disjoint(g,E)}
    unseen=set(deranged)
    data=[]
    while unseen:
        p=min(unseen)
        orbit={times(g,times(p,inverse(g))) for g in group}
        orbit.update([inverse(q) for q in orbit])
        require(orbit<=unseen)
        unseen-=orbit
        possible=sorted(g for g in deranged if disjoint(g,p))
        # A triangle table chooses one permutation at each remaining image of 0.
        images={v:0 for v in E if v and v!=p[0]}
        cells=[[0]*11 for i in E]
        for index,g in enumerate(possible):
            images[g[0]] |= 1<<index
            for i in E:
                cells[i][g[i]] |= 1<<index
        collisions=[]
        for g in possible:
            bits=0
            for i in E: bits |= cells[i][g[i]]
            collisions.append(bits)
        def solutions(todo,live):
            if not todo: return 1
            v=min(todo,key=lambda key:(live&images[key]).bit_count())
            avail=live&images[v]
            result=0
            while avail:
                k=avail.bit_length()-1
                avail^=1<<k
                result+=solutions(todo-{v},live&~collisions[k])
            return result
        length=1
        q=p
        while q!=E:
            length+=1
            require(length<=len(group))
            q=times(q,p)
        count=solutions(set(images),(1<<len(possible))-1)
        require(count==int(length==11))
        data.append((length,len(orbit),len(possible),count))
    return sorted(data)


def verify_groups():
    small=generated(SMALL,660)
    large=generated(LARGE,7920)
    require(small<large)
    require(orbit_and_covers(small)==[(6,110,72,0),(11,120,75,1)])
    require(orbit_and_covers(large)==[(6,1320,867,0),(11,1440,867,1)])
    print("Permutation groups of orders 660 and 7920 checked.")


if __name__=="__main__":
    verify_groups()
