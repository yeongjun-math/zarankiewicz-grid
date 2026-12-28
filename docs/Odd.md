# Exclusion of the nonabelian action of order 21

The section “Odd order actions on signable biplanes” gives the mathematical reduction. The computation applies to type-preserving actions on a symmetric 2-(154,18,2) design that admits an orthogonal signing. The given action need not preserve a particular signing. The invariant signing used in the reduction is obtained by summing incidence bits over the odd order group.

## Running the check

From the repository root run the following commands with Python 3.10 or newer.

```sh
python3 code/Odd/run.py test
python3 code/Odd/run.py verify
python3 code/Odd/run.py reproduce
```

The program needs only the standard library. The small tests cover a disjoint selection and a collision, the affine action on pairs, fixed triples, the norm recursion and invalid signed counts. Both full modes generate all cases from scratch. There is no input file, solver, random seed or stored search tree. A failed check gives a nonzero exit status. Both full runs were tested with CPython 3.15.3 on macOS arm64. Each took about 12 seconds and used about 42 MiB peak resident memory in that environment. Restarting a full run requires only repeating the command.

The full output is

```text
Small positive and negative tests passed.
Triples, unsigned, signable at orbit level, signed, projections: 116 40 6 280 22
Fixed-block tables: 3172
Tables admitting the selected long row: 0
```

## Scope of the enumeration

1. `top_data` generates the three short-row profiles proved in the report. Every possible position of a size increase is tried. The six long columns are ordered by prefixes. `canonical` compares all 24 simultaneous permutations of the fixed labels. Dual data are matched by the transpose of the short square without taking a second quotient by these permutations.
2. `bottom` completes six rows with prescribed norms and scalar products. In unsigned mode `nonnegative` decrements the remaining length, trying every integer through the integer square root of the residual norm. It rejects impossible sums by the lower and upper bounds on the squared sum. At length zero only sum and norm zero remain. Row and column sorting applies only within ties in the already chosen borders. In signed mode the entry ranges have step two and include both endpoints. `conference` and `signed_border` perform only the whole-orbit switches justified in the proof. The six surviving unsigned matrices admit signed orbit sums. A signing on actual flags requires further conditions.
3. `projections` retains the four short rows and one long row with maximal short-orbit incidence count, breaking ties by the first such row. Duplicates are compared as complete tuples. No full configuration is lost when identical restrictions are tested once.
4. `fixed_tables` enumerates subsets with their signs. For long point orbits the whole column of four seeds is transformed together. After minimizing a largest seed, the remaining comparisons use only its stabilizer. `top_options` distinguishes all seven translations and both products for each of six pairs of fixed blocks. A repeated bit indicates a repeated sign product at the same intersection. The test omits some other necessary conditions, so it can only enlarge the surviving family.
5. `self_options` computes all 40 slots for intersections of the selected long block with its 20 nonidentity images. In particular, equal positions on short point orbits are included when fixed by a nonidentity element. `long_options` adds 56 slots for intersections with the translated fixed blocks. The point encoding is `7*t+x` for fibre `t` and coordinate `x`. All coordinate operations use residues modulo 3 or 7. The first short orbit of size-two intersection is used to normalize the representative of the long block. Only identical sets of occupied slots are merged.
6. `possible` chooses a remaining orbit with fewest allowed sets, tries every set disjoint from those already used and filters the other choices by disjointness. Each level removes one orbit. Reaching zero remaining orbits is success. There are ten orbits, and both this recursion and the fixed-table recursion have depth at most ten. All arithmetic uses Python integers with no fixed word-size bound. No floating-point comparison enters the computation.

The histogram of assignments to the four fixed blocks has eight projections with 40 assignments, eight with 64, two with 190, two with 260 and two with 720. The checked total is 3,172. None extends to the selected long block. This excludes the specified action. It does not decide the existence of the underlying design, the signing or an action of any remaining prime order. These normalized counts are not counts of isomorphism classes.
