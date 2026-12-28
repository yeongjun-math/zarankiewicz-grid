"""Check the obstruction to five compatible partitions into triples."""
from itertools import combinations, permutations, product
from pathlib import Path
import sys
import json

CERT = Path(__file__).resolve().parents[2] / 'certificates/Early/partitions.json'
POINTS = [(r,c) for r in range(4) for c in range(4) if r != c]
IDS = set(range(12))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def assignments():
    # Name the four triples by their respective missing rows.
    parts = []
    for mapping in product(*(permutations(set(range(4))-{r}) for r in range(4))):
        piles = [[] for _ in range(4)]
        for r, labels in enumerate(mapping):
            for i, label in enumerate(labels):
                piles[label].append(3*r+i)
        if all(len({POINTS[p][1] for p in t}) == 3 for t in piles):
            parts.append(sorted(piles))
    return sorted(parts)


def covers():
    # Second method using every four-element subset of nonattacking triples.
    triples = [list(t) for t in combinations(range(12), 3)
               if all(len({POINTS[p][a] for p in t}) == 3 for a in (0,1))]
    return [list(c) for c in combinations(triples, 4) if set().union(*c) == IDS]


def audit(data):
    require(type(data) is list, 'not a list')
    edgesets = []
    for part in data:
        require(type(part) is list and len(part) == 4, 'bad partition size')
        seen = set()
        for t in part:
            require(type(t) is list and len(t) == 3, 'bad block size')
            require(all(type(p) is int and p in IDS for p in t), 'bad point label')
            require(not seen.intersection(t) and sorted(t)==t, 'repeated or unordered point')
            seen.update(t)
            for a in (0,1):
                require(len({POINTS[p][a] for p in t}) == 3, 'attacking cells')
        require(seen == IDS and sorted(part)==part, 'bad cover')
        edgesets.append({e for t in part for e in combinations(t, 2)})
    require(data == assignments(), 'missing, repeated or misordered partition')
    adj = [set() for _ in data]
    for i,j in combinations(range(len(data)), 2):
        if edgesets[i].isdisjoint(edgesets[j]):
            adj[i].add(j)
            adj[j].add(i)
    edges = sum(map(len, adj))//2
    triangles = sum(len(adj[i]&adj[j]) for i in range(len(data)) for j in adj[i])//6
    require((len(data), edges, triangles) == (56, 41, 0), 'wrong graph')
    return len(data), edges, triangles


def tests(parts):
    for bad in (parts[1:], parts + [parts[0]], [[[0, 1, 2]] * 4],
                [[[True, 2, 6]] * 4], [[[0, 6, 12]] * 4],
                [[parts[0][0]] * 4], [parts[0][:-1]]):
        try:
            audit(bad)
        except ValueError:
            continue
        raise RuntimeError('accepted malformed input')
    print('rejected seven malformed, incomplete or duplicated inputs')


if __name__ == '__main__':
    if len(sys.argv) != 2 or sys.argv[1] not in ('test','verify','reproduce'):
        raise SystemExit('expected test, verify or reproduce')
    parts = json.loads(CERT.read_text(encoding='utf-8'))
    print('partitions %d, edges %d, triangles %d' % audit(parts))
    if sys.argv[1] == 'test':
        tests(parts)
    if sys.argv[1] == 'reproduce':
        require(covers() == parts, 'independent exact-cover enumeration disagrees')
        print('independent enumeration confirmed every partition')
