# Lean proofs for *A fractional cover bound for sumsets*

This is the Lean 4 formalization of the two results in the [research note](../note.pdf). Start with [Paper.lean](MMT/Paper.lean), [Comparison.lean](MMT/Comparison.lean) and [Four.lean](MMT/Four.lean). All three are imported by [MMT.lean](MMT.lean). The numerical script in the parent directory is independent of Lean.

## Reproduction

Install [elan](https://github.com/leanprover/elan) and run the following in this directory. [lean-toolchain](lean-toolchain) selects Lean 4.33.1. [lake-manifest.json](lake-manifest.json) pins mathlib and its dependencies.

```sh
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --verbose MMT
```

For a smaller download, replace the first command with the following in Bash in a Git checkout. This is the cache selection used by [CI](../.github/workflows/check.yml).

```bash
mapfile -t modules < <(git grep -h '^import Mathlib\.' -- '*.lean' | cut -d' ' -f2 | sort -u)
lake exe cache get "${modules[@]}"
```

[Audit.lean](Audit.lean) prints the axiom dependencies of the main theorems. It also traverses declarations in all imported `MMT` modules, rejects new axioms and fails if any transitive axiom falls outside `propext`, `Classical.choice` and `Quot.sound`. This excludes `sorryAx`. The kernel replay checks project declarations again against their imports using the same Lean kernel.

## What the statements mean

All names below are in the `MMT` namespace. The [definitions](MMT/Defs.lean) use finite sets. The ambient abelian group need not be finite in the general results. The index set is a finite type. The paper's indices 1 through 4 correspond to `0, 1, 2, 3` in `Fin 4`.

* `rate A B I` is the ratio of the size of the partial sumset to the size of the **original** set A. The empty sum is the singleton containing zero.
* `mu A B` minimizes the full growth rate over nonempty subsets of A. [`mu_min`](MMT/Minima.lean) proves attainment.
* `IsCover w` allows all nonnegative real weights with coverage at least one. The empty block has weight zero, which removes a redundant parameter. `fractionalBound` is F.
* `IsGrouping P` requires nonempty blocks and exactly one group containing each index. The layer of size `l` uses every union of `l` groups with weight `1 / ((P.card - 1).choose (l - 1))`. The full layer is included. `groupedBound` is G.
* The implementation optimizes logarithms and exponentiates. [`fractionalBound_isLeast` and `groupedBound_isLeast`](MMT/Comparison.lean) identify the results as the least **products** in the note. Positivity of the rates follows from nonempty inputs. There is no assumption that an infimum over weights has an optimizer.

## Statement map

| Paper | Lean declarations | What is checked |
| --- | --- | --- |
| Theorem 1, (1) | [`theorem_1`](MMT/Paper.lean), [`conjecture_3_8` and `common_witness`](MMT/Main.lean) | The minimum is attained by a single subset working for every cover. The indexed version allows repeated blocks and also handles empty summands. |
| Section 1, reduction | [`exact_partition_uniform`](MMT/Reduction.lean), [`optimal_partition`](MMT/Paper.lean) | Surplus can be removed without increasing any normalized monotone cost. An exact fractional partition attains F. |
| Section 1, (2) | [`hall_weights`](MMT/Hall.lean), [`hall_gain`](MMT/Conclusion.lean), [`entropy_gain`](MMT/Paper.lean) | Hall matching gives a uniform start on all of A and entropy gain at least log μ. |
| Section 2, (3) and (4) | [`endpoint_estimate` and `endpoint_identity`](MMT/Endpoint.lean) | For arbitrary feasible endpoint marginals one law works simultaneously for all equal-coverage weights. The cut identity holds at an entropy maximizer. |
| Proposition 2, general | [`comparison`](MMT/Comparison.lean), [`layer_partition`](MMT/Layers.lean), [`grouped_mixture`](MMT/Mixtures.lean) | μ ≤ F ≤ G. Every grouped layer gives an exact cover. Finite convex mixtures cannot improve G. |
| Proposition 2, small cases | [`comparison_small`](MMT/Comparison.lean), [`small_bound`](MMT/Small.lean) | F = G for each of one, two and three summands. |
| Section 4, geometry | [`Example.rate_eq` and `Example.mu_eq`](MMT/Example.lean) | Explicit sets realize the complete cost table. The zero-label slice attains the minimum 5, with a lower bound for every nonempty subset. |
| Section 4, grouped layers | [`grouped_lower` and `grouped_strict`](MMT/Grouped.lean) | The full layer minimizes the cost. Every proper layer costs strictly more. |
| Section 4, arbitrary covers | [`star_apply`, `star_min` and `star_unique`](MMT/Optimal.lean), [`Example.exact_values` and `Example.unique_optimum`](MMT/Four.lean) | Exact values, the unique optimal weights on nonempty blocks and a strict improvement. |
| Proposition 2, unbounded ratio | [`rate_boxPow`](MMT/ExamplePower.lean), [`bounds_boxPow`, `Example.ratio_tendsto` and `comparison_four`](MMT/Four.lean) | Both optimizations commute with Cartesian powers. For every real threshold there are four nonempty summands and a nonempty starting set in a finite abelian group with G/F above that threshold. |

## How the formal arguments work

The proofs share several ingredients with the note but use different arguments in places.

1. [Maximum entropy](MMT/Max.lean) is attained on a compact set of laws with both prescribed marginals. [Recombination](MMT/Gluing.lean) and [submodularity](MMT/Cover.lean) control all cuts. The [greedy argument](MMT/Greedy.lean) constructs a modular lower bound tight on the full set. This yields the weighted estimate and handles surplus coverage in [the general proof](MMT/Theorem.lean). The exact-coverage reduction is also proved separately.
2. The small cases use a dual certificate for monotone costs. [SmallDual.lean](MMT/SmallDual.lean) also records the two- and three-coordinate convex decompositions.
3. [The geometry](MMT/ExampleGeometry.lean) is proved using the lines and coordinate axes in products of `ZMod 5` with labels in `ZMod 6`. To bound every proper grouped layer, [Grouped.lean](MMT/Grouped.lean) assigns scores 5, 6, 8, 12 and 14 to the five types of proper nonempty block in table order. Each score times the full log cost is strictly below eighteen times the block's log cost. Two affine lower bounds for their sum suffice by the layer degree identities. The comparisons use exact powers of rational numbers.
4. For `t = 625/63` the verified values are μ = 5, F = t(5t)^(2/3) and G = 15t. The optimum places weight 1/3 on each pair through index 0 and 2/3 on the triple excluding index 0. The strict separation compares two direct upper bounds on the original A. It does not compare them with procedures that first restrict A, split the ambient group or iterate other results.

## Attribution and scope

The endpoint estimate is credited to OpenAI Codex and [Cinna Davis](https://itsdavis.com/), [*Solved conjectures in combinatorics and number theory*, supplement Section 2, equation (3)](https://github.com/1337isnot1337/solved-conjectures/blob/992f96bdf2eb95abe811874b520ef8d03a323e9c/results/bulinski-rectangular-density/ROWS.md#L50-L72). The formalization proves the estimate internally. See the [main README](../README.md) and [bibliography](../note.pdf#page=5) for Madiman, Marcus and Tetali, the recombination and magnification arguments, the grouped bound, the known balanced collection and the original citation instructions.

Arksine used OpenAI Codex to develop the formalization. The research note remains unrefereed. Kernel checking concerns the formal statements and their proofs. Readers can compare the quantifiers, definitions and scope with the text using the links above.
