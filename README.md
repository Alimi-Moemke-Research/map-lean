# A 3/2-Approximation for Matching Augmentation Relative to the Cut LP

Morteza Alimi and Tobias Mömke

**A deterministic polynomial-time algorithm takes the graph alone and returns a feasible augmentation of cost at most $3/2$ times the value of every feasible solution of the cut LP.** Lean verifies the cost bound and the running time for the same algorithm.

[Theorem statements](Challenge.lean) · [Proofs](Solution.lean) · [Palomar metadata](formalization.yaml) · [Local verification](Verification.log) · [Citation](CITATION.cff)

## Results

In matching augmentation, the free edges form a possibly empty matching. Each paid link costs one. A purchase is feasible if every nontrivial cut has at least two crossing edges after adding the purchased links to the matching. The cut LP assigns a value in $[0,1]$ to each paid link. Every free edge contributes one to each cut it crosses.

The [comparison](comparator.json) selects six theorems in the namespace `MAPRegistry`.

| Declaration | Result | Proof |
| --- | --- | --- |
| `three_halves_polytime` | One purchase satisfies the $3/2$ bound simultaneously for all feasible real LP vectors. | [Graph algorithm](Algorithms/Solver.lean) |
| `exact_family` | For each integer $k\ge 2$, a simple graph with $10k-4$ vertices and a perfect free matching has integral optimum $7k-3$ and LP optimum $31k/6-19/9+(-1/2)^k/9$. The LP optimizer is unique and has least common denominator $2^k$. | [Exact optima](MAP/RevLowerBound.lean) |
| `gap_witness` | Every factor below $42/31$ fails on arbitrarily large simple instances with a perfect free matching. | [Gap lower bound](MAP/RevLowerBound.lean) |
| `half_polytime` | For arbitrary mandatory edges, round a supplied feasible half-integral vector with $u$ ones and $b$ halves to at most $u+\lfloor 2b/3\rfloor$ links. The purchase contains all unit links and lies in the support. | [Rounding](Algorithms/RevisedRounding.lean) |
| `sharp_gap` | The integrality gap on instances admitting a half-integral optimum is exactly $4/3$. The [prism](MAP/Prism.lean) of Bamas, Drygala and Svensson attains it. | [Sharp bound](MAP/HalfBound.lean) |
| `Twins.optimal_expansion_polytime` | For a connected simple graph, compute a factor-critical expansion by adding the fewest possible true twins. That number equals the minimum number of even ears after doubling every adjacency, for every starting vertex. | [Optimal expansion](Algorithms/RevisedSolver.lean) |

## Algorithms and encodings

The [input tables](Algorithms/Input.lean) describe labelled loopless multigraphs. Parallel links have distinct labels. The graph-only guarantee assumes at least two vertices and feasibility when all links are available. The [half-integral algorithm](Algorithms/HalfSolver.lean) receives two additional lists identifying the ones and halves. Both algorithms return distinct paid labels.

In the expansion, each original vertex becomes a nonempty clique. Two different cliques are joined completely exactly when the original vertices were adjacent. Deleting any one vertex leaves a perfect matching. The algorithm returns the expanded graph, a list giving the original vertex of each copy and the number of additions. The proof establishes the existence of optimal ear decompositions for every root.

All three algorithms have polynomial time and space bounds in the encoded input length on deterministic multitape Turing machines. The predicate `MAPRegistry.Poly` fixes the input and output encodings and uses CSLib's machine semantics. The [Challenge](Challenge.lean) imports only CSLib and Mathlib. The implementation uses CSLib Frontier. The [additional results](MAP/Extensions.lean) are outside the six-theorem comparison.

## Verification

With Git, Elan, Bash, Python 3 and `sha256sum` available, run these commands from the repository root. The [toolchain](lean-toolchain) and [dependency revisions](lake-manifest.json) are pinned.

```bash
sha256sum --quiet -c SHA256SUMS
lake build
lake env sh Checks/check.sh
MAP_NANODA=1 bash verify.sh
```

The default build includes the proofs. The [project checks](Checks/check.sh) audit every proof and implementation module, including private declarations, trace selected proof dependencies and run 69 examples. The [verification script](verify.sh) builds the two comparison modules separately, exports their declarations, compares them with Con-Ron in verified mode and runs Lean4Lean. The flag above also runs NanoDa.

The six `sorry` warnings in `Challenge.lean` mark the six statements to be proved. The solution is independent of that file and contains no proof holes. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

On Linux with Bubblewrap, set `MAP_COMPARATOR=1` to add Lake Comparator to the script. To run Lake's own sandboxed build and comparison, use `lake comparator --config comparator.json` in a separate fresh checkout before creating a `.lake` directory. The [local log](Verification.log) records the checks performed on this proof and the isolation available during the run.

## Attribution and license

The [metadata](formalization.yaml) records the mathematical sources and the use of AI agents in developing and checking the Lean proofs. The [citation file](CITATION.cff) describes this software artifact.

The formalization is licensed under the [Apache License 2.0](LICENSE). Lake fetches [third-party dependencies](DEPENDENCIES.md) separately under their own licenses.
