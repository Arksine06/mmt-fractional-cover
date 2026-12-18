# A fractional cover bound for sumsets

**Arksine** · Research note v1.0.0 · 19 December 2026

[Read the five-page note](note.pdf) · [LaTeX source](note.tex) · [Lean proofs](lean/README.md) · [Exact checks](verify.py) · [Citation](CITATION.cff)

This note derives [Madiman–Marcus–Tetali Conjecture 3.8](https://arxiv.org/pdf/0901.0055v3#page=17) from an entropy estimate in a different problem. It also asks when arbitrary overlapping blocks give a better numerical bound than grouping summands and applying a complete-layer inequality once.

The key estimate is due to the **OpenAI Codex and [Cinna Davis](https://itsdavis.com/) project**, [*Solved conjectures in combinatorics and number theory*](https://github.com/1337isnot1337/solved-conjectures). See the [exact argument in the supplement, §2, equation (3)](https://github.com/1337isnot1337/solved-conjectures/blob/992f96bdf2eb95abe811874b520ef8d03a323e9c/results/bulinski-rectangular-density/ROWS.md#L50-L72) and the [catalogue](https://itsdavis.com/solved-conjectures/). That project studies [Kamil Bulinski's rectangular density questions](https://doi.org/10.37236/6221). Its [main proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bulinski-rectangular-density/PROOF.md) gives the background. We use only the supplement's general entropy estimate.

## The statement

For $k\ge 1$, let $A,B_1,\ldots,B_k$ be finite nonempty subsets of an abelian group. Let $K=\{1,\ldots,k\}$ and write $B_I=\sum_{i\in I}B_i$. For nonnegative real weights on nonempty blocks with $\sum_{I\ni i}\lambda_I\ge 1$ for every $i$, we have

```math
\min_{\varnothing\ne T\subseteq A}\frac{|T+B_K|}{|T|}
\ \le\ \prod_{\varnothing\ne I\subseteq K}
 \left(\frac{|A+B_I|}{|A|}\right)^{\lambda_I}.
```

The left side allows a subset. Every factor on the right uses **all of the original set** $A$. A single minimizer works for every cover.

### Why the endpoint estimate suffices

1. Moving surplus weight from $I$ to $I\setminus\{i\}$ preserves all other coverages. It cannot increase the bound since the smaller sumset translates into the larger one. This reduces the problem to exact unit coverage.
2. Write the minimum as $\mu=a/b$. In the addition graph make $a$ copies of each starting vertex and $b$ of each endpoint. Hall's theorem gives a matching covering all starting copies. A uniform matched edge has a uniform start $X$ and an endpoint $Y$ with every atom at most $1/(\mu|A|)$. Thus $H(Y)-H(X)\ge\log\mu$.
3. Put $c=\sum_I\lambda_I$, $w_I=\lambda_I/c$ and $q=1/c$. These are exactly the weights and inclusion probability required by the endpoint estimate. At its common coupling, the partial sum $Z_I$ lies in $A+B_I$. Hence

```math
\log\mu\ \le\ H(Y)-H(X)
\ \le\ \sum_I\lambda_I\bigl(H(Z_I)-H(X)\bigr)
\ \le\ \sum_I\lambda_I\log\frac{|A+B_I|}{|A|}.
```

The note proves the endpoint estimate again, including how a single maximum-entropy law handles all cuts. The recombination method comes from [Nair, Namayandeh and Zhu, Theorem 2.1](https://arxiv.org/pdf/2610.11614v1#page=2). The matching step supplies the direction we need of [Lau and Nair's magnification ratio theorem](https://arxiv.org/pdf/2312.11017v3#page=9).

## How much can overlaps help?

Fix the original $A$. Compare all fractional covers with all ways of splitting the indices into disjoint groups and applying [Gyarmati, Matolcsi and Ruzsa, Theorem 1.3](https://arxiv.org/pdf/0810.1488v1#page=2) once to a complete layer of these groups. Include the trivial full-set bound. With at most three summands the two best bounds agree.

For four summands, the note constructs actual sumsets where only the blocks $12,13,14,234$ receive positive weight at the optimum. Their weights $1/3,1/3,1/3,2/3$ are a [known balanced collection](https://arxiv.org/pdf/2507.05898v1#page=4). Writing $t=625/63$, the example gives

| Quantity | Exact value | Approximation |
| --- | --- | ---: |
| Best grouped layer bound | $15t$ | 148.81 |
| Best fractional cover bound | $t(5t)^{2/3}$ | 133.93 |
| Actual minimum growth | $5$ | 5.00 |

Cartesian powers make the ratio of the two upper bounds unbounded while keeping four summands. This comparison does not cover changing the starting set, decomposing the ambient product or iterating other theorems. In fact a suitable slice of the example immediately attains the actual minimum.

## Machine-checked proofs

The [Lean 4 project](lean/README.md) proves Theorem 1 and all three assertions of Proposition 2. The [four-summand proof](lean/MMT/Four.lean) starts with explicit sets in a finite abelian group, computes both optima and the true minimum growth, proves uniqueness of the optimal cover, and makes the ratio arbitrarily large using Cartesian powers.

To check the proofs with [elan](https://github.com/leanprover/elan) installed, run the following commands from the repository root.

```sh
cd lean
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker MMT
```

The [proof guide](lean/README.md) maps the displayed equations to Lean declarations and explains where the formal proofs take a different route. The [audit](lean/Audit.lean) checks transitive axiom dependencies. These checks concern the formal statements. They do not certify priority or constitute peer review.

## Reproduce the finite checks

Run from the repository root with Python 3.12 and its standard library.

```sh
python -B verify.py
```

The script checks the fractional partition vertices for one to three summands. It then computes all 15 nonempty block costs, tests 37 layer choices across 15 partitions and verifies the certificate of unique optimality. It uses integers and rational numbers throughout. These finite checks concern the comparison in Sections 3–4. The general inequality has a written proof in Sections 1–2.

To rebuild the PDF with Tectonic, run `tectonic note.tex`. The first build may need network access for TeX packages.

## Citation and scope

This is an unrefereed, AI-assisted research note. Arksine used OpenAI Codex for mathematical exploration, literature checking, writing, the verification script and the Lean formalization. No priority claim is made. For the original results please cite the authors and specific sources listed on [page 5](note.pdf#page=5), including the [upstream citation instructions](https://github.com/1337isnot1337/solved-conjectures/blob/main/CITATION.cff).

To refer to this particular deduction and example, cite Arksine, *A fractional cover bound for sumsets*, research note v1.0.0 (2026), and the revision used. [Citation metadata](CITATION.cff) is included.
