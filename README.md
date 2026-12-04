# Graffiti WOWII 255 and 256 in Lean 4 — Minimum Counterexample Orders 11 and 14, Sharp Total-Domination Coefficient 1

English · [简体中文](README.zh-CN.md)

Lean 4 certificates determine the minimum counterexample orders, **11 for Problem 255** and **14 for Problem 256**, and the **sharp universal coefficient $`1`$** for both inequalities. This repository records the formal verification and credits the earlier counterexamples and proofs. [Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

**中文概览。** WOWII 第 255、256 题分别有 11 点、14 点最小反例，两题的最大普适系数均为 1。[中文介绍](README.zh-CN.md)

## Statements and proof ideas

For a finite connected simple graph with at least two vertices, write $`\gamma_t`$ for the total domination number and $`M`$ for the maximum of $`|N(u)\cup N(v)|`$ over edges $`uv`$. Both conjectures asserted $`\gamma_t M\ge2|X|`$, with different target sets $`X`$.

| Problem | Target set $`X`$ | Smallest counterexample | Sharp coefficient |
| --- | --- | --- | --- |
| 255 | Vertices of minimum eccentricity, the graph center | $`11`$ vertices, with $`(\lvert X\rvert,M,\gamma_t)=(11,7,3)`$ | $`1`$ |
| 256 | Union of open neighborhoods of the minimum-degree vertices | $`14`$ vertices, with $`(\lvert X\rvert,M,\gamma_t)=(14,9,3)`$ | $`1`$, also sharp among connected bipartite graphs |

For Problem 255, degree constraints and neighborhood covers from a minimum total dominating set prove the bound on graphs of order at most ten. For Problem 256, the proof of the bound through order thirteen analyzes the adjacency patterns inside small total dominating sets. The two explicit graph witnesses give the matching upper bounds on the minimum orders. [255 small-order proof](WOWII255MinimumLower.lean) · [256 small-order proof](WOWII256Minimum.lean)

For the universal coefficient, open neighborhoods of a total dominating set cover all vertices, with each neighborhood of size at most $`M`$. This gives $`\gamma_tM\ge|V|\ge|X|`$. Parameterized incidence graphs make $`\gamma_tM/|X|`$ approach $`1`$. Problem 255 uses ordered pairs as points. Problem 256 uses a connected bipartite family with batches and a common hub. [255 family](WOWII255PairFamily.lean) · [256 family](WOWII256Family.lean)

## Attribution

Derek Blair published an isomorphic 11-vertex witness for Problem 255, and a separate public source gives an infinite family of counterexamples. The official notes credit Tony Newton with the 14-vertex witness and its minimality for Problem 256. An earlier public paper also proves the coefficient $`1`$ for general connected graphs in Problem 256. The combined preprint was withdrawn from the current release on 27 November 2026. [Blair](https://github.com/derekblair/math-proofs/blob/af6904cc3fa537b5c4dcea9561b24b69177c6ee1/research/lean-verified-2026-11-25/graffiti-255/PROOF255.md) · [Earlier family](https://github.com/f8bsd9yqgp-maker/Solved-conjectures-/blob/9a49179c1217e4e260e24b9d5d506432d1b328eb/proofs/graffiti-pc-255/README.md) · [Official notes](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/comments.json) · [Earlier coefficient proof](https://github.com/srikant07-dev/graffiti-pc-conjecture-256/blob/314f74a234703f3860327586054c9fa9e08e45e7/paper.pdf)

## Lean 4 verification

| Verified statement | Lean source |
| --- | --- |
| Problem 255 counterexamples and minimum order | [`WOWII255.lean`](WOWII255.lean) · [`WOWII255Minimum.lean`](WOWII255Minimum.lean) |
| Problem 255 sharp coefficient | [`WOWII255Sharp.lean`](WOWII255Sharp.lean) |
| Problem 256 counterexamples and minimum order | [`WOWII256.lean`](WOWII256.lean) · [`WOWII256Small.lean`](WOWII256Small.lean) · [`WOWII256Minimum.lean`](WOWII256Minimum.lean) |
| Problem 256 sharp coefficients for connected and connected bipartite graphs | [`WOWII256Sharp.lean`](WOWII256Sharp.lean) |

The script checks the main theorem axioms and replays the kernel on the modules. It uses Lean 4.33.1 and the Mathlib dependency pinned by Formal Conjectures. The main declarations use `propext`, `Classical.choice` and `Quot.sound`. [Verifier](Verify.ps1) · [Pinned dependency](https://github.com/google-deepmind/formal-conjectures/commit/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

~~~powershell
git clone https://github.com/google-deepmind/formal-conjectures.git
git -C formal-conjectures checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
Push-Location formal-conjectures
lake exe cache get
lake build FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination
Pop-Location
pwsh -File ./Verify.ps1 -Repository ./formal-conjectures
~~~

The construction, proof development and formal verification used AI assistance.
