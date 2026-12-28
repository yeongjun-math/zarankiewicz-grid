# Determination from six classes and three chosen lines

The section *Determining an affine plane of order twelve* contains two finite proofs. Its four-row lemma excludes three simultaneous replacements. The three-line theorem uses the lemma when no exceptional row pair exists. The cases with exceptional pairs, the seven-direction theorem, the bound with nine additional lines and the restrictions on other common directions have proofs by hand.

Use Python 3.10 or later with the standard library. Reproduction also requires a C++17 compiler. From the repository root run

~~~sh
python3 code/Affine/run.py test
python3 code/Affine/run.py verify
python3 code/Affine/run.py reproduce
~~~

The first mode checks the data format, damaged inputs, all 6,561 evaluations of vectors against functionals in ternary dimension four, and 1,320 closures against a second implementation using Gaussian elimination. The second mode checks the saved candidate file and performs all joint-coloring, ternary closure and binary exclusion steps. To check the exhaustiveness of the initial enumeration, use the third mode. It compiles a temporary program, generates the candidates from scratch and compares them with the file before the final checks. The compiler command is equivalent to the following, with a temporary output directory.

~~~sh
c++ -std=c++17 -O3 code/Affine/enumerate.cpp -o enumerate
~~~

Set CXX to another compiler executable if needed. Every check raises an error on disagreement. The certificate file serves as a checkpoint. A failed verification can be repeated without rebuilding the enumerator. On an Apple silicon test system with Python 3.15.3 and Apple clang 21.0.0, the three modes took about 0.4, 4 and 8 seconds respectively. Peak process memory measured over the runs was about 106 MiB including compilation. Actual times depend on system load.

## Reading the candidate file

The file [frontier.txt](../certificates/Affine/frontier.txt) contains one record per line, with no external data or random input. The Python checker rejects a digest mismatch, duplicate or malformed records, broken margins and incorrect order or totals. Its integrity check alone says nothing about mathematical coverage.

- P records each give four row-major three-by-three arrays. The first two record three color populations on each of three rows, with two rows in common. The last two record the joint color populations on those common rows. C gives the 63 sorted sizes and 16,813,258 comparisons. The 131 retained records describe 53 shape pairs. After both shared-row orders are checked, three shapes remain.
- M records start with the smaller ternary rank, followed by the rows of the systematic tail. Arithmetic is modulo three. D records give the rank and count after projecting on the first side only. For rank five all 75 tables remain at this stage. For rank six the dual test retains 843 out of 25,060.
- The number of records counts labelled data subject to the displayed sorting conventions. Isomorphic tables can still occur. The code makes no assumption that every surviving table is realized geometrically.

## Independent ways to audit the reduction

The four-row proof derives its three point inequalities and a pair inequality before enumerating. The C++ implementation fills a two-by-two corner and computes the five remaining cells from the margins. For the joint count, Python tries all three-color permutations on a line, and fills the three-dimensional joint table by slices. Tied color orders are retained in the uniform case. The resulting counts before the neighbor test are 1,438 for PPP, 32 for each ordering of PPR and 144 for QQQ. Only three PPP tables and 144 QQQ tables survive the test. The incidence bound in the proof eliminates these.

For each rank the C++ generator extends all sorted ternary prefixes whose row sums equal two. Column ties are tracked only until broken. The last row is forced by column sums. Sorting acts independently on the basis and nonbasis columns. The projected test uses only already available rows, and tries the quotient by one forced opposite pair in dimension three. More forced pairs can only allow further rejections. The search depth is at most six, each row has at most 2,187 options and at most 36 entries are chosen. Even the unrestricted table count is at most 3^36, within a signed 64-bit counter. Color table counts are at most 63^2 times 7^8 by the two free corners. Their cell operations are on numbers below 1,000 in absolute value. A ternary vector of length at most three has index at most 26, within the unsigned 32-bit bit mask.

The Python closure step stores the two nonzero level sets of each column evaluated by all ternary linear functionals. An integer mask uses at most 3^7 bits. Restricting to the common annihilator of the secured columns tests dependence and opposite pairs without a basis choice. Repeat after each increase of the secured set. There are only twelve positions. Results for all 220 seeds in each orientation leave 10 and 154 tables. The four-row test uses distinct residual triples and leaves zero and ten tables, respectively. On both sides of the ten remaining matrices, every one of 66 binary two-term relations and 225 balanced four-term relations gives a contradiction. The 5,820 exclusions leave 36 distinct pair sums in a space of at most 32 elements, as proved in the report. No floating-point operations enter these predicates.

The computations do not construct or enumerate affine planes. The selection of three lines can depend on the given plane and split. For reducing the full classes to ten lines each see [the omission checks](Omit.md).
