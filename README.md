# Disproof of Problem 15 (A. Kostochka) from the Julius Petersen Graph Theory Conference (1992)

[![unsolved-science PR #4875](https://img.shields.io/badge/unsolved--science-PR%20%234875-blue)](https://github.com/Okidoki9903/unsolved-science/pull/4875)
[![Verify Lean 4](https://github.com/sntntHb/kostochka-problem15-disproof-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/kostochka-problem15-disproof-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25075990.svg)](https://doi.org/10.5281/zenodo.25075990)

## Source Problem

From **J. Bang-Jensen and B. Toft**, *"Unsolved problems presented at the Julius Petersen Graph Theory Conference"*, *Discrete Mathematics* 101 (1992), 351–360, page 355 (DOI: `10.1016/0012-365X(92)90616-N`):

> **Problem 15 (A. Kostochka).**
>
> **Conjecture.** If $G$ is a $2k$-edge-connected graph with $\delta(G) \ge 2k+1$ then there exists a partition $\mathcal{P}$ of $E(G)$ into paths of length at least $2k+1$.

(The editors' comment notes that Kostochka remarked the conjecture is true for $k = 1$.)

## Resolution (`SOLVED_COMPLETE` for Problem 15 — Disproved for all $k \ge 2$)

We disprove Kostochka's Conjecture for **every** integer $k \ge 2$.

For any $k \ge 2$ and any integer $m$ with $2 \le m \le k$, let $G_{k,m} = K_{2k+3} - M_m$ be the simple graph obtained from the complete graph $K_{2k+3}$ on $n = 2k+3$ vertices by deleting a matching $M_m$ of $m$ pairwise vertex-disjoint edges $\{2i, 2i+1\}$ ($0 \le i < m$). Then:

1. **Minimum degree:** $\delta(G_{k,m}) = 2k + 1$.
2. **Edge-connectivity:** $G_{k,m}$ is $(2k+1)$-edge-connected, and in particular $2k$-edge-connected.
3. **Edge count:** $|E(G_{k,m})| = \binom{2k+3}{2} - m = 2k^2 + 5k + 3 - m$.
4. **No path partition:** Every simple path in $G_{k,m}$ visits at most $2k+3$ distinct vertices and therefore has length at most $2k+2$. If $E(G_{k,m})$ were partitioned into $p$ simple paths each of length at least $2k+1$, then
   $$p(2k+1) \le 2k^2 + 5k + 3 - m \le p(2k+2).$$
   Because $2 \le m \le k$, we have
   $$(k+1)(2k+2) = 2k^2 + 4k + 2 < 2k^2 + 5k + 3 - m < 2k^2 + 5k + 2 = (k+2)(2k+1),$$
   which forces $k + 2 \le p \le k + 1$, a contradiction.

The smallest counterexample is $G_{2,2} = K_7 - \{\{0,1\},\{2,3\}\}$ ($k = 2$, $n = 7$, $|E| = 19$, $\delta = 5$, $\lambda = 5 \ge 4$), where $19$ cannot be written as a sum of integers in $\{5, 6\}$.

## Deliverables & Verification

- `KostochkaProblem15Disproof.lean` — Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports) formalization proving all claims above from first principles.
- `verify_all.py` — Portable Python 3 standard-library verification script checking $G_{2,2}$, the family $G_{k,m}$ for $2 \le k \le 15$, exhaustive cut connectivity for $k \in \{2,3,4\}$, and why $k = 1$ escapes the obstruction.
- `REPORT.md` — Full mathematical report, literature audit through December 2026, and formalization summary.

### Reproducing Verification

```bash
elan run leanprover/lean4:v4.36.0 lean KostochkaProblem15Disproof.lean
python3 verify_all.py
```
