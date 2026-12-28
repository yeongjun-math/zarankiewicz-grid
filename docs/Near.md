# Full-column extension at P + 2

The report proves the missing-column theorem, the intersection and edit classifications, the concentration argument, and the order 36 extension by counting. The calculations here test arithmetic within those proofs. They are independent of the existence question for planes and regular designs.

Use Python 3.10 or later with its standard library from the package root.

```sh
python3 code/Near/run.py test
python3 code/Near/run.py verify
python3 code/Near/run.py reproduce
```

The quick tests generate the complete table in memory, reject a truncated table, a duplicate, a zero gap and a noninteger field, and enumerate the three-letter words of length seven recording first, middle and last erasures. The four labelled counts per added cell at degree eight are 1,491 for full-column preservation, 399 for columns only, 1,092 for both sides and 1,890 for at least one side.

## What the certificate covers

The table `certificates/Near/propagation.csv` gives the integer checks for the second propagation in the order 36 theorem. The report derives all bounds on the variables before using them. The table consists of parameter triples and their consequences. Its size gives no count of actual boards.

* The integer variables v, t, m are the starting row deficit, center deficit and number of full columns at the center meeting the starting column. The column e is the cost cutoff in the proof and n is the lower bound on the propagated column deficit.
* The candidate triples satisfy 0 ≤ v ≤ 11, 0 ≤ t ≤ 16, v + t ≤ 17 and 16 − v − e ≤ m ≤ 35 − t. Exhausting this integer box gives 3,577 triples. No symmetry reduction is used.
* The test retains exactly the 710 triples satisfying m(n − t) ≤ 35 − t and either t ≤ 10 or m ≤ 5. For v = 11, t ≤ 6 already holds. Proving the case v = 11 first permits use of the bound for t ≥ 11 in the remaining cases.
* The fields f, p, Q and b0 follow the second propagation in the proof. A feasible row would require b0 = 0 or b0 Q ≤ 17 + v + t. The last field is the difference b0 Q − (17 + v + t). All b0 are positive and the least gap is three.

Verification checks the exact key set, uniqueness, the floor division by product inequalities, and all other fields. Full reproduction regenerates each sorted row and compares it to the table. It also tests the earlier large-deficit and final missing-column bounds, and independently sums multinomial coefficients for the four preservation counts for every integer degree from 8 through 94. All arithmetic uses Python integers. Every loop has finite explicit bounds. A full run took under one second and about 20 MiB of peak memory with CPython 3.15.3 on arm64 macOS. Each mode is a single short calculation that can be restarted in full.
