# Distances and lists of labelled completions

The report gives counting proofs. This implementation illustrates two list algorithms, checks numerical inequalities, and tests examples independently of the proofs. No certificate file or external data is required.

From the repository root run the following commands with Python 3.10 or later and its standard library.

```sh
python3 code/Dist/run.py test
python3 code/Dist/run.py verify
python3 code/Dist/run.py reproduce
```

The test uses a cyclic board of side 14 and degree 4, malformed entries, excess degree, a rectangle, an unsupported input and all 512 bipartite graphs on two labelled triples. A permutation score computes the matching oracle since any partial matching extends to a bijection when missing edges are allowed with score zero.

Verification adds a projective plane of prime order 7. The program constructs affine graphs of linear functions, verticals and a line at infinity with the indicated directions, then checks degree and pairwise intersections. It tests three deletion patterns on a pencil yielding 2, 6 and 24 completions, a simultaneous row and column swap of one-sided distance 24, and a candidate created by erasing the middle marks of all paths. It also checks the two uniform recovery estimates through degree 2000, the factorial majorant through degree 180, and the optimised distance bounds 23, 41, 83, 640, 1687, 2839, 12007 and 87058 at degrees 12, 18, 32, 64, 100, 125, 216 and 512. These checks use integer comparisons, integer square roots and factorials. No rounded floating-point number enters a decision.

Full reproduction adds the order 11 plane, with the same pencil lengths and a mixed distance of 40. For 24 seeded samples of five erased marks in the order 7 plane, an independent recursion fills a deficient row in every possible way consistent with column capacities and pair intersections. Processing the next row after each choice enumerates every completion and terminates after the finite sequence of rows. Both list algorithms must give exactly these sets, without repetitions. A running time of about two seconds and peak memory below 30 MiB were observed for the built-in examples using Python 3.15.3 on arm64 macOS. No time limit is used.

## Supplying a board

Use JSON containing a list of rows. Each row is a list of distinct, zero-based column numbers. For example, to reconstruct a cyclic board with one erased mark, run

```sh
python3 -c 'import json; print(json.dumps([[ (i+j)%14 for j in (0,1,4,6) if i or j ] for i in range(14)]))' | python3 code/Dist/run.py list --k 4
```

Output is one labelled completion per line. The side must be either k(k−1)+1 or k(k−1)+2. Malformed input raises an error. For a supported instance, a successful empty listing means no completion. Failure of a sufficient condition raises an exception and leaves the question undecided.

- The default mode attempts the simultaneous path test with the undiscounted erasure budget, then uses branching if needed.
- With `--mode simultaneous` the program tests all thresholds with positive right side and chooses the feasible option with the fewest hidden vertices. It removes false cells simultaneously using bipartite matching in the original candidate set.
- With `--mode branch` the deficit cutoff is the ceiling of k/4. Each rectangle is partitioned by the first false corner. Earlier corners are required in later branches, and the pair-of-erasures bound limits the depth.
- Each surviving restriction determines the hidden vertex groups by triangles. The code tries all assignments of hidden labels and verifies degree, admissibility and containment. This labelling step may take factorial time for large inputs. No general-purpose exhaustive fallback is implemented outside the sufficient conditions.

The example of degree 4 tests the algorithms only. The four uniform maximum-list ranges have their own lower bounds on the degree.
