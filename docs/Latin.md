# Latin squares and prescribed affine directions

The proof is in the report section *Three prescribed directions in order twelve*. The finite test exhausts all branches in that section. The counts in [the record](../certificates/Latin/counts.json) serve to compare runs. They do not prove infeasibility by themselves.

From the root, use Python 3.10 or later with a C++17 compiler supporting unsigned 128-bit integers and the GCC/Clang trailing-zero and population-count builtins. The driver compiles in a fresh temporary directory with `c++ -O3 -std=c++17`. Set CXX to a different compiler executable if needed. There are no other dependencies.

~~~sh
python3 code/Latin/run.py test
python3 code/Latin/run.py verify
python3 code/Latin/run.py reproduce
~~~

* The test checks a 4-point exact-cover kernel against all 64 subsets of the six possible pairs, the cyclic table of order twelve, and a small McKay case. All modes reject truncated, constant and overlong input tables.
* Verification audits the summary counts, checks one full abelian branch G17 including the fractional cover, the 64 larger subsets, one binary rank and selected nonextension cases. This is a partial replay.
* Reproduction recomputes all 57 jobs and raises an error on any compatible pair of pencils, rank error or count discrepancy. The full run with three workers took 344 seconds on a shared Apple arm64 machine using Python 3.15.3 and Apple Clang 21.0.0. Allow several minutes and 256 MiB per worker as a conservative budget. The default is two workers.

A long run can save one receipt per completed job under a directory of your choice. Rerun exactly the same command after interruption. The receipt directory is keyed by the hashes of the three source files and the expected record. Use only your own trusted receipts. Omit the option to require a fresh calculation. To recheck an individual branch, use the final command with its name from the JSON record.

~~~sh
python3 code/Latin/run.py reproduce --workers 3 --resume build/latin
python3 code/Latin/run.py reproduce --only G22 135 rank135
~~~

## Input and output conventions

* The `nets.py` generator recovers a difference matrix from an affine action of order three. It verifies bijectivity on all pairs of coordinates. The five developed squares were compared against [SageMath 10.10](https://raw.githubusercontent.com/sagemath/sage/10.10/src/sage/combinat/designs/database.py), function MOLS_12_5, which credits Brendan McKay. The hash in the driver uses the 12 data rows with no leading whitespace, one space between words, lowercase alphabet a through l, and a single LF after each row. The generator uses no Sage code or table file.
* Each G record gives the branch number, zero-based lexicographic transversal index, colour profile, orbit size, stabilizer size, first partition count and sum of second-list sizes over the first partitions. Run G19 through G23 logically before G0 through G18. All jobs can execute independently since the latter jobs only test the case without monochromatic lines. Within a branch, the selected points used to speed up the search are checked for incidence. They do not have to be optimal.
* A4, D12 and the twenty three-digit records give the key, number of transversals, number of tests, first partition count and second-list sum. A4 uses even permutations. D12 uses the dihedral group of order twelve. In case 135 the program verifies 144 point permutations preserving free pairs, then covers all 1,296 monochromatic lines by images of 18 selected lines. The other nineteen triples each use a single pair of points on an old line.
* A rank record is the binary rank on free pairs. Each rank job also verifies that the all-ones target lies in the span. The larger subset check reports 63 cases with at least one uncovered pair, the exceptional subset, its transversal count and rank, and four solution weights.
* Inputs and probes use integer operations throughout. The number of 12-point transversals is at most 12 factorial and is checked below one million on each input. The working lists contain at most that many entries. The solver represents each line by a 48-bit key and each pencil ground set by at most 110 bits. Pair multiplicities in the fractional example are bounded by 51,840. The binary elimination dictionary contains at most 15 nonzero sums per group of four rows. Accumulated search counts use checked unsigned 64-bit additions. The multiplication tables and all incidence data are generated before searching.
