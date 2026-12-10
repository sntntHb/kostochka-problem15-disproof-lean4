#!/usr/bin/env python3
"""
Independent stdlib-only verification of the disproof of Problem 15 (A. Kostochka)
from J. Bang-Jensen and B. Toft, "Unsolved problems presented at the Julius
Petersen Graph Theory Conference", Discrete Mathematics 101 (1992), 351-360, p. 355.

Problem 15 (A. Kostochka):
  Conjecture. If G is a 2k-edge-connected graph with delta(G) >= 2k + 1 then
  there exists a partition P of E(G) into paths of length at least 2k + 1.

Disproof for every integer k >= 2:
  For any k >= 2 and 2 <= m <= k, let G_{k,m} = K_{2k+3} - M_m, where M_m is a
  matching of m pairwise vertex-disjoint edges {2i, 2i+1} (0 <= i < m).
  Then G_{k,m} is a (2k+1)-edge-connected simple graph with delta(G_{k,m}) = 2k+1,
  yet E(G_{k,m}) cannot be partitioned into simple paths of length >= 2k+1.
"""

from itertools import combinations


def build_counterexample(k: int, m: int):
    """Build G_{k,m} = K_{2k+3} - M_m as (n, edges_set, adj_list)."""
    assert k >= 2 and 2 <= m <= k
    n = 2 * k + 3
    removed = {(2 * i, 2 * i + 1) for i in range(m)}
    edges = set()
    adj = [set() for _ in range(n)]
    for u in range(n):
        for v in range(u + 1, n):
            if (u, v) not in removed:
                edges.add((u, v))
                adj[u].add(v)
                adj[v].add(u)
    return n, edges, adj


def exact_edge_connectivity(n: int, edges: set) -> int:
    """Exhaustively compute the exact edge-connectivity over all nonempty proper cuts."""
    min_cut = len(edges) + 1
    for r in range(1, n // 2 + 1):
        for S in combinations(range(n), r):
            S_set = set(S)
            cut = sum(1 for (u, v) in edges if (u in S_set) != (v in S_set))
            if cut < min_cut:
                min_cut = cut
    return min_cut


def can_partition_lengths(num_edges: int, lo: int, hi: int) -> bool:
    """Return True iff num_edges is a sum of nonnegative-count integers in [lo, hi]."""
    for p in range(num_edges // lo + 2):
        if p * lo <= num_edges <= p * hi:
            return True
    return False


def verify_partition(n: int, edges: set, paths: list, min_len: int) -> None:
    """Check that `paths` is a valid edge-partition of `edges` into simple paths of length >= min_len."""
    covered = set()
    for P in paths:
        assert len(P) == len(set(P)), f"Path {P} repeats a vertex"
        assert len(P) - 1 >= min_len, f"Path {P} shorter than {min_len}"
        for a, b in zip(P, P[1:]):
            e = (a, b) if a < b else (b, a)
            assert e in edges, f"Edge {e} not in graph"
            assert e not in covered, f"Edge {e} covered twice"
            covered.add(e)
    assert covered == edges, f"Uncovered edges: {edges - covered}"


def main() -> None:
    # 1. Detailed check on the smallest counterexample G_{2,2} = K_7 - {{0,1},{2,3}}
    n, edges, adj = build_counterexample(2, 2)
    degs = [len(adj[v]) for v in range(n)]
    assert n == 7
    assert len(edges) == 19
    assert degs == [5, 5, 5, 5, 6, 6, 6]
    assert min(degs) == 5
    lam = exact_edge_connectivity(n, edges)
    assert lam == 5, f"Expected edge-connectivity 5, got {lam}"
    assert not can_partition_lengths(len(edges), 5, 6)
    print(f"[PASS] Smallest counterexample G_{{2,2}} = K_7 - M_2: n={n}, |E|={len(edges)}, "
          f"delta={min(degs)}, lambda={lam} >= 4, 19 not in <5,6>")

    # 2. General family G_{k,m} for k = 2..15, 2 <= m <= k
    checked_pairs = 0
    for k in range(2, 16):
        for m in range(2, k + 1):
            n, edges, adj = build_counterexample(k, m)
            degs = [len(adj[v]) for v in range(n)]
            expected_edges = 2 * k * k + 5 * k + 3 - m
            assert len(edges) == expected_edges
            assert min(degs) == 2 * k + 1
            assert max(degs) == 2 * k + 2
            # Verify Frobenius gap inequality: (k+1)(2k+2) < |E| < (k+2)(2k+1)
            assert (k + 1) * (2 * k + 2) < expected_edges < (k + 2) * (2 * k + 1)
            assert not can_partition_lengths(expected_edges, 2 * k + 1, 2 * k + 2)
            # Exhaustive cut check for k <= 4 (up to n = 11)
            if k <= 4:
                lam = exact_edge_connectivity(n, edges)
                assert lam == 2 * k + 1, f"k={k}, m={m}: expected lambda={2*k+1}, got {lam}"
            checked_pairs += 1
    print(f"[PASS] Verified {checked_pairs} counterexamples G_{{k,m}} (k=2..15, 2<=m<=k); "
          f"exhaustive cut connectivity verified for all k in {{2,3,4}}")

    # 3. Sanity check: why k = 1 escapes the Frobenius gap on n = 4, 5
    # K_4 (6 = 3 + 3)
    k4_edges = {(u, v) for u in range(4) for v in range(u + 1, 4)}
    verify_partition(4, k4_edges, [[0, 1, 2, 3], [1, 3, 0, 2]], min_len=3)
    # K_5 - M_2 (8 = 4 + 4)
    k5_m2_edges = {(u, v) for u in range(5) for v in range(u + 1, 5)} - {(0, 1), (2, 3)}
    verify_partition(5, k5_m2_edges, [[0, 2, 1, 4, 3], [1, 3, 0, 4, 2]], min_len=3)
    # K_5 - e (9 = 3 + 3 + 3)
    k5_e_edges = {(u, v) for u in range(5) for v in range(u + 1, 5)} - {(0, 1)}
    verify_partition(5, k5_e_edges, [[0, 2, 3, 1], [0, 3, 4, 1], [1, 2, 4, 0]], min_len=3)
    # K_5 (10 = 4 + 3 + 3)
    k5_edges = {(u, v) for u in range(5) for v in range(u + 1, 5)}
    verify_partition(5, k5_edges, [[0, 1, 2, 3, 4], [0, 2, 4, 1], [4, 0, 3, 1]], min_len=3)
    print("[PASS] Verified k=1 small graphs K_4, K_5-M_2, K_5-e, K_5 all have path partitions of length >= 3")
    print("ALL VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
