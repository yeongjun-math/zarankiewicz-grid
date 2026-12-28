# Twelve-point triple systems

The rank-78 argument for triangle coordinates leads to five pairwise compatible partitions into triples. Label the points by the off-diagonal cells of a four by four array in row-major order, numbered 0 through 11. The first two partitions give the rows and columns. Each later partition has four unordered triples with distinct rows and columns. Its triples omit each row exactly once, since a row accounts for three cells.

The certificate in `certificates/Early/partitions.json` lists all such partitions in lexicographic order, with each triple and each partition sorted. In each row there are six bijections between its three cells and the three permissible omitted-row labels. The checker tries all 1,296 assignments to the four rows and tests column uniqueness. Each partition is reached exactly once. Compatibility means disjoint sets of unordered pairs. The 56 vertices span 41 edges, and no three form a triangle.

Run from the package root with Python 3.10 or later.

```sh
python3 code/Early/run.py test
python3 code/Early/run.py verify
python3 code/Early/run.py reproduce
```

All modes repeat the assignment check. Tests also reject omissions, duplicates, bad dimensions, repeated points, row conflicts, noninteger labels and out-of-range labels. Full reproduction independently takes every four-element subset of the nonattacking triples, requiring it to cover all twelve points. The graph calculation counts common neighbors of oriented edges, so each triangle contributes six. Only finite loops and exact Python integer and set operations are used. There are no third-party dependencies or external inputs.
