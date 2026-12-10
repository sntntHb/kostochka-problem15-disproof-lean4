# Research Report: Disproof of Problem 15 (A. Kostochka) from the Julius Petersen Graph Theory Conference (1992)

## 1. Status and Target

- **Status:** `SOLVED_PART` (complete, loophole-free disproof of numbered open **Problem 15** from the multi-problem collection; disproved for **every** integer $k \ge 2$).
- **Collection:** J. Bang-Jensen and B. Toft, *"Unsolved problems presented at the Julius Petersen Graph Theory Conference"*, *Discrete Mathematics* 101 (1992), 351–360 (DOI: `10.1016/0012-365X(92)90616-N`).
- **Exact Verbatim Statement (page 355):**

  > **Problem 15 (A. Kostochka).**
  >
  > **Conjecture.** If $G$ is a $2k$-edge-connected graph with $\delta(G) \ge 2k + 1$ then there exists a partition $\mathcal{P}$ of $E(G)$ into paths of length at least $2k + 1$.
  >
  > **Editors' comment.** If $G$ is $(2k+1)$-regular, then each path in the conjectured partition has length equal to $2k+1$ and each vertex of $G$ is the end of exactly one of the paths. In his oral presentation Kostochka mentioned the conjecture to be true for $k = 1$ (reduce first to the $3$-regular case, then use Petersen's theorem making the edges of a $1$-factor the middle edges of the paths of length $3$; Adrian Bondy remarked that this last idea has been discovered by several people).

## 2. Literature Audit (through December 2026)

We retrieved the verbatim 10-page source paper (*Discrete Mathematics* 101 (1992), 351–360, containing 27 numbered problems) and audited the literature through December 2026:

- Several problems in the collection have already been resolved (e.g., Problem 8 in the editors' comment; Problem 16 by Schramm/Koebe in the editors' comment; Problem 22 disproved by Cooper, Grzesik, and Král' in 2018; Problem 27 Conjecture 1 proved by McGuinness in 1994).
- For **Problem 15 (A. Kostochka)**, the restricted **$(2k+1)$-regular** case (with a perfect matching, posed by Kotzig and later conjectured by Favaron, Genest, and Kouider in 2010, *J. Graph Theory*) remains open in general for $k \ge 2$, with partial progress for $C_4$-free and triangle-free $5$-regular graphs (Favaron–Genest–Kouider 2010; Botler–Mota–Wakabayashi 2015).
- However, the **full verbatim conjecture of Problem 15** — stated for arbitrary $2k$-edge-connected graphs with $\delta(G) \ge 2k+1$ — has **no prior published proof or disproof** through December 2026.

## 3. Main Mathematical Result

### Theorem (Disproof of Problem 15 for every $k \ge 2$)

For every integer $k \ge 2$ and every integer $m$ with $2 \le m \le k$, define the finite simple graph
$$G_{k,m} = K_{2k+3} - M_m$$
on vertex set $V = \{0, 1, \dots, 2k+2\}$, obtained from the complete graph $K_{2k+3}$ by deleting the matching of $m$ pairwise vertex-disjoint edges
$$M_m = \{\{2i, 2i+1\} : 0 \le i < m\}.$$
Then:

1. **Minimum degree:** Every vertex in $G_{k,m}$ is incident to at most one deleted edge of $M_m$, so $\deg(v) \in \{2k+1, 2k+2\}$ for all $v \in V$; in particular, $\delta(G_{k,m}) = 2k + 1$.
2. **Edge-connectivity:** $G_{k,m}$ is $(2k+1)$-edge-connected (and hence $2k$-edge-connected).
   *Proof:* Let $\emptyset \ne S \subsetneq V$ have size $s = |S| \in \{1, \dots, 2k+2\}$.
   - If $s = 1$ (say $S = \{u\}$), then $|\delta_{G_{k,m}}(S)| = \deg(u) \ge 2k+1$.
   - If $s = 2k+2$ (say $V \setminus S = \{v\}$), then $|\delta_{G_{k,m}}(S)| = \deg(v) \ge 2k+1$.
   - If $2 \le s \le 2k+1$, the cut $(S, V \setminus S)$ in $K_{2k+3}$ has exactly $s(2k+3-s)$ edges, and at most $|M_m| = m \le k$ edges are deleted in total. Using the exact identity
     $$s(2k+3-s) = (s - 2)(2k + 1 - s) + (4k + 2) \ge 4k + 2,$$
     we obtain
     $$|\delta_{G_{k,m}}(S)| \ge s(2k+3-s) - m \ge (4k + 2) - k = 3k + 2 \ge 2k + 1.$$
3. **Edge count:**
   $$|E(G_{k,m})| = \binom{2k+3}{2} - m = (2k+3)(k+1) - m = 2k^2 + 5k + 3 - m.$$
4. **Impossibility of a path partition:**
   Every simple path $P$ in $G_{k,m}$ visits at most $|V| = 2k+3$ distinct vertices, so its length satisfies $|E(P)| \le 2k+2$. Suppose for contradiction that $\mathcal{P}$ is a partition of $E(G_{k,m})$ into $p = |\mathcal{P}|$ simple paths, each of length at least $2k+1$. Summing lengths over $\mathcal{P}$ yields
   $$p(2k+1) \le |E(G_{k,m})| = 2k^2 + 5k + 3 - m \le p(2k+2).$$
   - Since $m \le k$, we have
     $$(k+1)(2k+2) = 2k^2 + 4k + 2 < 2k^2 + 5k + 3 - m \le p(2k+2),$$
     whence $p \ge k + 2$.
   - Since $m \ge 2$, we have
     $$p(2k+1) \le 2k^2 + 5k + 3 - m \le 2k^2 + 5k + 1 < 2k^2 + 5k + 2 = (k+2)(2k+1),$$
     whence $p \le k + 1$.
   Thus $k + 2 \le p \le k + 1$, a contradiction.

### Smallest Counterexample ($k = 2, m = 2$)

Taking $k = 2$ and $m = 2$ gives $G_{2,2} = K_7 - \{\{0,1\}, \{2,3\}\}$:
- $7$ vertices, $19$ edges, degree sequence $(5, 5, 5, 5, 6, 6, 6)$, $\delta = 5$.
- Exact edge-connectivity $\lambda(G_{2,2}) = 5 \ge 4$.
- Every simple path has length at most $6$, and $19$ is the Frobenius number of $\{5, 6\}$ ($19 \notin 5\mathbb{N} + 6\mathbb{N}$), so no partition of $E(G_{2,2})$ into simple paths of length at least $5$ exists.

### Why $k = 1$ Escapes the Obstruction

For $k = 1$, the condition $2 \le m \le k$ is vacuous. On $n = 2k+3 = 5$ vertices, allowed path lengths are $\{3, 4\}$, whose Frobenius number is $5$, whereas $\delta \ge 3$ forces $|E| \ge 8$. All graphs on $n \in \{4, 5\}$ vertices with $\delta \ge 3$ ($K_4$, $K_5 - M_2$, $K_5 - e$, $K_5$) possess explicit partitions into simple paths of length $\ge 3$ (verified in `verify_all.py`).

## 4. Lean 4 Formalization Summary

The complete proof is formalized from first principles in `KostochkaProblem15Disproof.lean` using pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports).

- **Main verified theorems:**
  - `KostochkaProblem15.counterexample_minDegree`
  - `KostochkaProblem15.counterexample_numEdges`
  - `KostochkaProblem15.counterexample_edgeConnected_strong`
  - `KostochkaProblem15.counterexample_edgeConnected`
  - `KostochkaProblem15.counterexample_no_path_partition`
  - `KostochkaProblem15.kostochka_problem15_disproved_all_k_ge_2`
  - `KostochkaProblem15.kostochka_problem15_disproved_k2`
  - `KostochkaProblem15.kostochka_problem15_false`
- **Compiler check:** `elan run leanprover/lean4:v4.36.0 lean KostochkaProblem15Disproof.lean` — exit code 0, 0 warnings, 0 errors.
- **Axiom audit (`#print axioms`):** All main theorems depend only on standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

## 5. Independent Python Verification

`verify_all.py` (portable Python 3 standard-library only) independently confirms:
- $G_{2,2}$ has $7$ vertices, $19$ edges, $\delta = 5$, exact exhaustive edge-connectivity $\lambda = 5 \ge 4$, and $19 \notin 5\mathbb{N} + 6\mathbb{N}$.
- All $105$ graphs $G_{k,m}$ for $2 \le k \le 15$ and $2 \le m \le k$ satisfy the exact edge count, minimum degree $2k+1$, and Frobenius gap inequality, with exhaustive cut-connectivity verification for all $k \in \{2, 3, 4\}$.
- Explicit edge-disjoint path partitions of length $\ge 3$ for the $k = 1$ boundary graphs $K_4, K_5 - M_2, K_5 - e, K_5$.
