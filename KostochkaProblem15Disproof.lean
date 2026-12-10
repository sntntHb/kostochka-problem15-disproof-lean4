/-
  Disproof of Problem 15 (A. Kostochka) from:
  J. Bang-Jensen and B. Toft,
  "Unsolved problems presented at the Julius Petersen Graph Theory Conference",
  Discrete Mathematics 101 (1992), 351-360, page 355.

  Verbatim Conjecture (Problem 15, A. Kostochka):
    "If G is a 2k-edge-connected graph with delta(G) >= 2k + 1 then there
     exists a partition P of E(G) into paths of length at least 2k + 1."

  Main Results (formalized from first principles in pure Lean 4 Init):
  1. For every integer k >= 2 and every m with 2 <= m <= k, the simple graph
     G_{k,m} = K_{2k+3} - M_m (deleting m pairwise vertex-disjoint edges from
     the complete graph on 2k + 3 vertices) satisfies:
       - delta(G_{k,m}) >= 2k + 1  (in fact delta = 2k + 1),
       - G_{k,m} is (2k + 1)-edge-connected (hence 2k-edge-connected),
       - |E(G_{k,m})| = 2k^2 + 5k + 3 - m,
       - G_{k,m} has NO partition of E(G_{k,m}) into simple paths of
         length at least 2k + 1.
  2. Explicit smallest counterexample (k = 2, m = 2):
     G_{2,2} = K_7 - {{0,1}, {2,3}} on 7 vertices and 19 edges, which is
     5-edge-connected (hence 4-edge-connected) with delta = 5, yet has no
     partition of its 19 edges into simple paths of length at least 5.
-/

namespace KostochkaProblem15

-- ============================================================================
-- Section 1: Basic List and Counting Lemmas
-- ============================================================================

private theorem mem_erase_of_ne_local {α : Type} [BEq α] [LawfulBEq α]
    {a x : α} {l : List α} (hmem : x ∈ l) (hne : x ≠ a) : x ∈ l.erase a := by
  induction l with
  | nil => cases hmem
  | cons y ys ih =>
    simp only [List.erase_cons]
    cases hmem with
    | head =>
      have hbeq : (x == a) = false := beq_false_of_ne hne
      simp [hbeq]
    | tail _ htail =>
      by_cases hy : (y == a) = true
      · simp only [hy, ↓reduceIte]
        exact htail
      · have hyf : (y == a) = false := by cases h : (y == a) <;> simp_all
        simp only [hyf, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        exact Or.inr (ih htail)

private theorem length_erase_of_mem_local {α : Type} [BEq α] [LawfulBEq α]
    {a : α} {l : List α} (hmem : a ∈ l) : (l.erase a).length + 1 = l.length := by
  induction l with
  | nil => cases hmem
  | cons y ys ih =>
    simp only [List.erase_cons]
    by_cases hy : (y == a) = true
    · simp [hy]
    · have hyf : (y == a) = false := by cases h : (y == a) <;> simp_all
      have hne : a ≠ y := by
        intro heq
        subst heq
        simp at hy
      cases hmem with
      | head => exact absurd rfl hne
      | tail _ htail =>
        simp [hyf]
        have := ih htail
        omega

private theorem nodup_length_le_of_subset {α : Type} [BEq α] [LawfulBEq α]
    {l u : List α} (hnd : l.Nodup) (hsub : ∀ x, x ∈ l → x ∈ u) :
    l.length ≤ u.length := by
  induction l generalizing u with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ u := hsub a (List.Mem.head t)
    have hsub' : ∀ x, x ∈ t → x ∈ u.erase a := by
      intro x hx
      have hne : x ≠ a := by
        intro heq
        subst heq
        exact hnd.1 hx
      exact mem_erase_of_ne_local (hsub x (List.Mem.tail a hx)) hne
    have hlen := ih hnd.2 hsub'
    have herase := length_erase_of_mem_local ha
    simp only [List.length_cons]
    omega

private theorem length_filter_eq_countP_local {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = l.countP p := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.countP_cons]
    cases p x <;> simp [ih]

private theorem countP_add_not {α : Type} (l : List α) (p : α → Bool) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega

private theorem countP_mono_local {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x, x ∈ l → p x = true → q x = true) :
    l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    have ih' := ih (fun y hy => h y (List.Mem.tail x hy))
    cases hp : p x
    · simp; omega
    · have hq : q x = true := h x (List.Mem.head xs) hp
      simp [hq]; omega

private theorem countP_and_not_ge {α : Type} (l : List α) (p q : α → Bool) :
    l.countP p ≤ l.countP (fun x => p x && !q x) + l.countP q := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    cases p x <;> cases q x <;> simp <;> omega

private theorem countP_filter_eq {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter p).countP q = l.countP (fun x => p x && q x) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.countP_cons]
    cases hp : p x
    · simp [ih]
    · simp only [↓reduceIte, List.countP_cons, Bool.true_and, ih]

private theorem countP_flatMap {α β : Type} (l : List α) (f : α → List β) (p : β → Bool) :
    (l.flatMap f).countP p = (l.map (fun x => (f x).countP p)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp [List.flatMap_cons, List.countP_append, ih]

private theorem flatMap_length_eq_sum {α β : Type} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map (fun x => (f x).length)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp [List.flatMap_cons, List.length_append, ih]

private theorem sum_map_bounds {α : Type} {l : List α} {f : α → Nat} {lo hi : Nat}
    (hlo : ∀ x, x ∈ l → lo ≤ f x) (hhi : ∀ x, x ∈ l → f x ≤ hi) :
    l.length * lo ≤ (l.map f).sum ∧ (l.map f).sum ≤ l.length * hi := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have h1 := hlo x (List.Mem.head xs)
    have h2 := hhi x (List.Mem.head xs)
    have ⟨hlo', hhi'⟩ := ih (fun y hy => hlo y (List.Mem.tail x hy))
                            (fun y hy => hhi y (List.Mem.tail x hy))
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
    constructor <;> omega

private theorem countP_eq_of_eq_on {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x, x ∈ l → p x = q x) : l.countP p = l.countP q := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, h x (List.Mem.head xs),
               ih (fun y hy => h y (List.Mem.tail x hy))]

private theorem nodup_map_of_inj {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x y, f x = f y → x = y) (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, hfy⟩
    have := hinj y x hfy
    subst this
    exact hnd.1 hy

private theorem nodup_flatMap_local {α β : Type} {l : List α} {f : α → List β}
    (hnd : l.Nodup)
    (hf : ∀ x, x ∈ l → (f x).Nodup)
    (hdisj : ∀ x y, x ∈ l → y ∈ l → x ≠ y → ∀ b, b ∈ f x → b ∉ f y) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf x (List.Mem.head xs),
            ih hnd.2
              (fun y hy => hf y (List.Mem.tail x hy))
              (fun a b ha hb hne => hdisj a b (List.Mem.tail x ha) (List.Mem.tail x hb) hne),
            ?_⟩
    intro a ha b hb heq
    subst heq
    rw [List.mem_flatMap] at hb
    rcases hb with ⟨y, hy, hay⟩
    have hne : x ≠ y := fun h => hnd.1 (h ▸ hy)
    exact hdisj x y (List.Mem.head xs) (List.Mem.tail x hy) hne a ha hay

private theorem countP_finRange_eq_unique {n : Nat} (a : Fin n) :
    (List.finRange n).countP (fun u => u == a) = 1 := by
  have h1 : ∀ l : List (Fin n), l.Nodup → a ∈ l → l.countP (fun u => u == a) = 1 := by
    intro l hnd hm
    induction l with
    | nil => cases hm
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.countP_cons]
      cases hm with
      | head =>
        have hzero : xs.countP (fun u => u == a) = 0 := by
          rw [List.countP_eq_zero]
          intro y hy
          simp only [beq_iff_eq]
          intro heq
          subst heq
          exact hnd.1 hy
        simp [hzero]
      | tail _ htail =>
        have hne : (x == a) = false := by
          apply beq_false_of_ne
          intro heq
          subst heq
          exact hnd.1 htail
        simp [hne, ih hnd.2 htail]
  exact h1 (List.finRange n) (List.nodup_finRange n) (List.mem_finRange a)

private theorem countP_finRange_le_one_of_unique {n : Nat} (p : Fin n → Bool)
    (huniq : ∀ u v : Fin n, p u = true → p v = true → u = v) :
    (List.finRange n).countP p ≤ 1 := by
  by_cases hex : ∃ a : Fin n, p a = true
  · rcases hex with ⟨a, ha⟩
    have hle : (List.finRange n).countP p ≤ (List.finRange n).countP (fun u => u == a) := by
      apply countP_mono_local
      intro u _ hu
      simp only [beq_iff_eq]
      exact huniq u a hu ha
    rw [countP_finRange_eq_unique a] at hle
    exact hle
  · have hzero : (List.finRange n).countP p = 0 := by
      rw [List.countP_eq_zero]
      intro u _ hu
      exact hex ⟨u, hu⟩
    omega

private theorem countP_finRange_eq_one_of_unique {n : Nat} (p : Fin n → Bool) (a : Fin n)
    (ha : p a = true) (huniq : ∀ u : Fin n, p u = true → u = a) :
    (List.finRange n).countP p = 1 := by
  have heq : (List.finRange n).countP p = (List.finRange n).countP (fun u => u == a) := by
    apply countP_eq_of_eq_on
    intro u _
    cases hpu : p u
    · symm
      apply beq_false_of_ne
      intro heq
      subst heq
      rw [ha] at hpu
      cases hpu
    · symm
      simp only [beq_iff_eq]
      exact huniq u hpu
  rw [heq, countP_finRange_eq_unique a]

-- ============================================================================
-- Section 2: Finite Simple Graphs, Edge-Connectivity, Paths, and Partitions
-- ============================================================================

/-- A finite simple undirected graph on vertex set `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- Canonical ordered representation of an undirected edge `{u, v}`. -/
def canonEdge {n : Nat} (u v : Fin n) : Fin n × Fin n :=
  if u.val ≤ v.val then (u, v) else (v, u)

/-- All unordered pairs `(u, v)` with `u.val < v.val` on `Fin n`. -/
def allPairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun u =>
    ((List.finRange n).filter fun v => decide (u.val < v.val)).map fun v => (u, v)

/-- The canonical list of all undirected edges of `G`. -/
def allEdges {n : Nat} (G : SimpleGraph n) : List (Fin n × Fin n) :=
  (allPairs n).filter fun e => G.adj e.1 e.2

/-- Degree of vertex `v` in `G`. -/
def deg {n : Nat} (G : SimpleGraph n) (v : Fin n) : Nat :=
  (List.finRange n).countP fun u => G.adj v u

/-- Minimum degree at least `d`. -/
def MinDegreeAtLeast {n : Nat} (G : SimpleGraph n) (d : Nat) : Prop :=
  ∀ v : Fin n, d ≤ deg G v

/-- Number of edges of `G` crossing the cut `(S, V \ S)`. -/
def cutSize {n : Nat} (G : SimpleGraph n) (S : Fin n → Bool) : Nat :=
  (allEdges G).countP fun e => S e.1 != S e.2

/-- `G` is `c`-edge-connected: every nonempty proper cut has at least `c` edges. -/
def EdgeConnected {n : Nat} (G : SimpleGraph n) (c : Nat) : Prop :=
  ∀ S : Fin n → Bool, (∃ u, S u = true) → (∃ v, S v = false) → c ≤ cutSize G S

/-- List of canonical edges along a vertex sequence. -/
def pathEdges {n : Nat} : List (Fin n) → List (Fin n × Fin n)
  | [] => []
  | [_] => []
  | u :: v :: rest => canonEdge u v :: pathEdges (v :: rest)

/-- A simple path in `G`: nonempty, duplicate-free vertex sequence whose
    consecutive vertices are adjacent in `G`. -/
structure SimplePath {n : Nat} (G : SimpleGraph n) where
  verts : List (Fin n)
  nonempty : verts ≠ []
  nodup : verts.Nodup
  isWalk : ∀ e, e ∈ pathEdges verts → G.adj e.1 e.2 = true

/-- Length (number of edges) of a simple path. -/
def pathLen {n : Nat} {G : SimpleGraph n} (P : SimplePath G) : Nat :=
  (pathEdges P.verts).length

/-- A partition of `E(G)` into simple paths of length at least `minLen`. -/
structure PathPartition {n : Nat} (G : SimpleGraph n) (minLen : Nat) where
  paths : List (SimplePath G)
  lenGe : ∀ P, P ∈ paths → minLen ≤ pathLen P
  disjoint : (paths.flatMap fun P => pathEdges P.verts).Nodup
  covers : ∀ e, e ∈ allEdges G → e ∈ paths.flatMap fun P => pathEdges P.verts

-- ============================================================================
-- Section 3: Properties of `allPairs`, `allEdges`, `SimplePath`, `PathPartition`
-- ============================================================================

private theorem mem_allPairs {n : Nat} (e : Fin n × Fin n) :
    e ∈ allPairs n ↔ e.1.val < e.2.val := by
  simp only [allPairs, List.mem_flatMap, List.mem_map, List.mem_filter,
             List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨u, v, huv, heq⟩
    cases heq
    exact huv
  · intro hlt
    exact ⟨e.1, e.2, hlt, by cases e; rfl⟩

private theorem nodup_allPairs (n : Nat) : (allPairs n).Nodup := by
  unfold allPairs
  apply nodup_flatMap_local (List.nodup_finRange n)
  · intro u _
    apply nodup_map_of_inj
    · intro x y h
      exact (Prod.mk.inj h).2
    · exact (List.nodup_finRange n).filter _
  · intro u v _ _ hne e he1 he2
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at he1 he2
    rcases he1 with ⟨w1, _, h1⟩
    rcases he2 with ⟨w2, _, h2⟩
    have : u = v := (Prod.mk.inj (h1.trans h2.symm)).1
    exact hne this

private theorem mem_allEdges {n : Nat} (G : SimpleGraph n) (e : Fin n × Fin n) :
    e ∈ allEdges G ↔ e.1.val < e.2.val ∧ G.adj e.1 e.2 = true := by
  simp only [allEdges, List.mem_filter, mem_allPairs]

private theorem nodup_allEdges {n : Nat} (G : SimpleGraph n) : (allEdges G).Nodup :=
  (nodup_allPairs n).filter _

private theorem pathEdges_length {n : Nat} (vs : List (Fin n)) :
    (pathEdges vs).length = vs.length - 1 := by
  induction vs with
  | nil => simp [pathEdges]
  | cons u rest ih =>
    cases rest with
    | nil => simp [pathEdges]
    | cons v rest' =>
      simp only [pathEdges, List.length_cons] at ih ⊢
      omega

private theorem pathEdges_lt {n : Nat} (vs : List (Fin n)) (hnd : vs.Nodup) :
    ∀ e, e ∈ pathEdges vs → e.1.val < e.2.val := by
  induction vs with
  | nil => intro e he; cases he
  | cons u rest ih =>
    cases rest with
    | nil => intro e he; cases he
    | cons v rest' =>
      rw [List.nodup_cons] at hnd
      intro e he
      simp only [pathEdges, List.mem_cons] at he
      cases he with
      | inl heq =>
        subst heq
        have hne : u ≠ v := by
          intro h
          subst h
          exact hnd.1 (List.Mem.head rest')
        have hvalne : u.val ≠ v.val := fun h => hne (Fin.ext h)
        unfold canonEdge
        split
        · rename_i hle
          simp only
          omega
        · rename_i hle
          simp only
          omega
      | inr htail =>
        exact ih hnd.2 e htail

private theorem pathLen_le {n : Nat} {G : SimpleGraph n} (P : SimplePath G) :
    pathLen P ≤ n - 1 := by
  have hsub : ∀ v : Fin n, v ∈ P.verts → v ∈ List.finRange n := fun v _ => List.mem_finRange v
  have hle : P.verts.length ≤ (List.finRange n).length :=
    nodup_length_le_of_subset P.nodup hsub
  rw [List.length_finRange] at hle
  unfold pathLen
  rw [pathEdges_length]
  omega

private theorem pathPartition_edge_bounds {n minLen : Nat} {G : SimpleGraph n}
    (P : PathPartition G minLen) :
    P.paths.length * minLen ≤ (allEdges G).length ∧
    (allEdges G).length ≤ P.paths.length * (n - 1) := by
  let flat := P.paths.flatMap fun Q => pathEdges Q.verts
  have hsub1 : ∀ e, e ∈ flat → e ∈ allEdges G := by
    intro e he
    simp only [flat, List.mem_flatMap] at he
    rcases he with ⟨Q, _, heQ⟩
    rw [mem_allEdges]
    exact ⟨pathEdges_lt Q.verts Q.nodup e heQ, Q.isWalk e heQ⟩
  have hle1 : flat.length ≤ (allEdges G).length :=
    nodup_length_le_of_subset P.disjoint hsub1
  have hle2 : (allEdges G).length ≤ flat.length :=
    nodup_length_le_of_subset (nodup_allEdges G) P.covers
  have hlenEq : flat.length = (allEdges G).length := Nat.le_antisymm hle1 hle2
  have hsum : flat.length = (P.paths.map pathLen).sum := by
    dsimp only [flat]
    unfold pathLen
    exact flatMap_length_eq_sum P.paths (fun Q => pathEdges Q.verts)
  rw [← hlenEq, hsum]
  exact sum_map_bounds P.lenGe (fun Q _ => pathLen_le Q)

-- ============================================================================
-- Section 4: Counting Pairs and Complete-Graph Cuts on `Fin n`
-- ============================================================================

private theorem countP_finRange_gt (n a : Nat) :
    (List.finRange n).countP (fun v => decide (a < v.val)) = n - 1 - a := by
  induction n generalizing a with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ, List.countP_cons]
    simp only [List.countP_map, Function.comp_def, Fin.val_zero, Fin.val_succ]
    cases a with
    | zero =>
      have hall : (List.finRange m).countP (fun v : Fin m => decide (0 < v.val + 1)) = m := by
        have : (List.finRange m).countP (fun v : Fin m => decide (0 < v.val + 1)) =
               (List.finRange m).countP (fun _ => true) := by
          apply countP_eq_of_eq_on
          intro v _
          simp
        rw [this, List.countP_true, List.length_finRange]
      rw [hall]
      simp
    | succ a' =>
      have heq : (List.finRange m).countP (fun v : Fin m => decide (a' + 1 < v.val + 1)) =
                 (List.finRange m).countP (fun v : Fin m => decide (a' < v.val)) := by
        apply countP_eq_of_eq_on
        intro v _
        simp only [Nat.add_lt_add_iff_right]
      rw [heq, ih a']
      have h0 : ¬ (a' + 1 < 0) := by omega
      simp [h0]
      omega

private theorem two_mul_allPairs_length (n : Nat) :
    2 * (allPairs n).length = n * (n - 1) := by
  have hlen : (allPairs n).length =
      ((List.finRange n).map fun u => n - 1 - u.val).sum := by
    unfold allPairs
    rw [flatMap_length_eq_sum]
    congr 1
    apply List.map_congr_left
    intro u _
    rw [List.length_map, length_filter_eq_countP_local]
    exact countP_finRange_gt n u.val
  rw [hlen]
  clear hlen
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
    simp only [Function.comp_def, Fin.val_zero, Fin.val_succ, Nat.add_sub_cancel, Nat.sub_zero]
    have hstep : ((List.finRange m).map fun x : Fin m => m - (x.val + 1)).sum =
                 ((List.finRange m).map fun x : Fin m => m - 1 - x.val).sum := by
      congr 1
      apply List.map_congr_left
      intro x _
      omega
    rw [hstep]
    have hmul : (m + 1) * m = m * (m - 1) + 2 * m := by
      cases m with
      | zero => simp
      | succ m' =>
        simp only [Nat.add_sub_cancel]
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_succ]
        omega
    omega

private theorem complete_cut_count {n : Nat} (S : Fin n → Bool) :
    let s := (List.finRange n).countP S
    (allPairs n).countP (fun e => S e.1 != S e.2) = s * (n - s) := by
  intro s
  let allOrd := (List.finRange n).flatMap fun u => (List.finRange n).map fun v => (u, v)
  have hway1 : allOrd.countP (fun e => S e.1 != S e.2) = 2 * (s * (n - s)) := by
    dsimp only [allOrd]
    rw [countP_flatMap]
    have hinner : ∀ u : Fin n,
        (((List.finRange n).map fun v => (u, v)).countP fun e => S e.1 != S e.2) =
        if S u then n - s else s := by
      intro u
      rw [List.countP_map]
      cases hSu : S u
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply countP_eq_of_eq_on
        intro v _
        simp only [Function.comp_def, hSu]
        cases S v <;> rfl
      · simp only [↓reduceIte]
        have hcomp : (List.finRange n).countP (fun v => !S v) = n - s := by
          have := countP_add_not (List.finRange n) S
          rw [List.length_finRange] at this
          omega
        rw [← hcomp]
        apply countP_eq_of_eq_on
        intro v _
        simp only [Function.comp_def, hSu]
        cases S v <;> rfl
    have hmap : ((List.finRange n).map fun u =>
        (((List.finRange n).map fun v => (u, v)).countP fun e => S e.1 != S e.2)) =
        ((List.finRange n).map fun u => if S u then n - s else s) := by
      apply List.map_congr_left
      intro u _
      exact hinner u
    rw [hmap]
    have hsum_ite : ∀ l : List (Fin n), ∀ a b : Nat,
        (l.map fun u => if S u then a else b).sum =
        l.countP S * a + l.countP (fun u => !S u) * b := by
      intro l a b
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
        cases S x <;> simp [Nat.add_mul] <;> omega
    rw [hsum_ite (List.finRange n) (n - s) s]
    have hnot : (List.finRange n).countP (fun u => !S u) = n - s := by
      have := countP_add_not (List.finRange n) S
      rw [List.length_finRange] at this
      omega
    rw [hnot, Nat.mul_comm (n - s) s]
    have hs_eq : (List.finRange n).countP S = s := rfl
    rw [hs_eq]
    omega
  have hway2 : allOrd.countP (fun e => S e.1 != S e.2) =
      2 * (allPairs n).countP (fun e => S e.1 != S e.2) := by
    have hdisj : ∀ l : List (Fin n × Fin n),
        l.countP (fun e => S e.1 != S e.2) =
        l.countP (fun e => decide (e.1.val < e.2.val) && (S e.1 != S e.2)) +
        l.countP (fun e => decide (e.2.val < e.1.val) && (S e.1 != S e.2)) := by
      intro l
      induction l with
      | nil => simp
      | cons e es ih =>
        simp only [List.countP_cons, ih]
        by_cases hlt : e.1.val < e.2.val
        · have hgt : ¬ e.2.val < e.1.val := by omega
          cases S e.1 <;> cases S e.2 <;> simp [hlt, hgt] <;> omega
        · by_cases hgt : e.2.val < e.1.val
          · cases S e.1 <;> cases S e.2 <;> simp [hlt, hgt] <;> omega
          · have heq : e.1 = e.2 := Fin.ext (by omega)
            rw [heq]
            simp
    rw [hdisj allOrd]
    have hpart1 : allOrd.countP (fun e => decide (e.1.val < e.2.val) && (S e.1 != S e.2)) =
        (allPairs n).countP (fun e => S e.1 != S e.2) := by
      dsimp only [allOrd]
      unfold allPairs
      rw [countP_flatMap, countP_flatMap]
      congr 1
      apply List.map_congr_left
      intro u _
      rw [List.countP_map, List.countP_map, countP_filter_eq]
      rfl
    have hpart2 : allOrd.countP (fun e => decide (e.2.val < e.1.val) && (S e.1 != S e.2)) =
        allOrd.countP (fun e => decide (e.1.val < e.2.val) && (S e.1 != S e.2)) := by
      dsimp only [allOrd]
      rw [countP_flatMap, countP_flatMap]
      have hswap : ∀ (l1 l2 : List (Fin n)) (f : Fin n → Fin n → Bool),
          (l1.map fun u => l2.countP (fun v => f u v)).sum =
          (l2.map fun v => l1.countP (fun u => f u v)).sum := by
        intro l1 l2 f
        induction l1 with
        | nil =>
          simp only [List.map_nil, List.sum_nil, List.countP_nil]
          induction l2 with
          | nil => simp
          | cons _ _ ih2 => rw [List.map_cons, List.sum_cons, Nat.zero_add, ← ih2]
        | cons x xs ih1 =>
          simp only [List.map_cons, List.sum_cons, ih1]
          clear ih1
          induction l2 with
          | nil => simp
          | cons y ys ih2 =>
            simp only [List.countP_cons, List.map_cons, List.sum_cons] at ih2 ⊢
            cases f x y <;> simp <;> omega
      have h1 : ((List.finRange n).map fun u =>
          (((List.finRange n).map fun v => (u, v)).countP fun e =>
            decide (e.2.val < e.1.val) && (S e.1 != S e.2))).sum =
          ((List.finRange n).map fun u =>
          ((List.finRange n).countP fun v =>
            decide (v.val < u.val) && (S u != S v))).sum := by
        congr 1
        apply List.map_congr_left
        intro u _
        rw [List.countP_map]
        rfl
      have h2 : ((List.finRange n).map fun u =>
          (((List.finRange n).map fun v => (u, v)).countP fun e =>
            decide (e.1.val < e.2.val) && (S e.1 != S e.2))).sum =
          ((List.finRange n).map fun u =>
          ((List.finRange n).countP fun v =>
            decide (u.val < v.val) && (S u != S v))).sum := by
        congr 1
        apply List.map_congr_left
        intro u _
        rw [List.countP_map]
        rfl
      rw [h1, h2, hswap (List.finRange n) (List.finRange n)]
      congr 1
      apply List.map_congr_left
      intro v _
      apply countP_eq_of_eq_on
      intro u _
      cases S u <;> cases S v <;> simp
    rw [hpart2, hpart1]
    omega
  omega

-- ============================================================================
-- Section 5: The Counterexample Family G_{k,m} = K_{2k+3} - M_m (k >= 2, 2 <= m <= k)
-- ============================================================================

/-- Indicator for the matching M_m = {{2i, 2i+1} | 0 <= i < m}. -/
def isRemovedEdge (m u v : Nat) : Bool :=
  (decide (u % 2 = 0) && decide (v = u + 1) && decide (u / 2 < m)) ||
  (decide (v % 2 = 0) && decide (u = v + 1) && decide (v / 2 < m))

private theorem isRemovedEdge_symm (m u v : Nat) :
    isRemovedEdge m u v = isRemovedEdge m v u := by
  unfold isRemovedEdge
  exact Bool.or_comm _ _

/-- The counterexample graph G_{k,m} = K_{2k+3} - M_m on `2k + 3` vertices. -/
def counterexampleGraph (k m : Nat) : SimpleGraph (2 * k + 3) where
  adj u v := (u != v) && !(isRemovedEdge m u.val v.val)
  symm := by
    intro u v
    rw [isRemovedEdge_symm]
    by_cases h : u = v
    · subst h; simp
    · have h1 : (u != v) = true := by simp [bne_iff_ne, h]
      have h2 : (v != u) = true := by simp [bne_iff_ne, Ne.symm h]
      rw [h1, h2]
  loopless := by
    intro u
    simp

/-- For any vertex `v`, at most one vertex `u` is paired with `v` in `M_m`. -/
private theorem isRemovedEdge_unique_partner (m v u1 u2 : Nat)
    (h1 : isRemovedEdge m v u1 = true) (h2 : isRemovedEdge m v u2 = true) :
    u1 = u2 := by
  unfold isRemovedEdge at h1 h2
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
  rcases h1 with ⟨⟨hv1, hu1⟩, _⟩ | ⟨⟨hu1e, hv1⟩, _⟩ <;>
  rcases h2 with ⟨⟨hv2, hu2⟩, _⟩ | ⟨⟨hu2e, hv2⟩, _⟩ <;> omega

/-- Minimum degree of `G_{k,m}` is at least `2k + 1`. -/
theorem counterexample_minDegree (k m : Nat) :
    MinDegreeAtLeast (counterexampleGraph k m) (2 * k + 1) := by
  intro v
  unfold deg counterexampleGraph
  dsimp only
  have h1 := countP_and_not_ge (List.finRange (2 * k + 3))
      (fun u => v != u) (fun u => isRemovedEdge m v.val u.val)
  have hne : (List.finRange (2 * k + 3)).countP (fun u => v != u) = 2 * k + 2 := by
    have hadd := countP_add_not (List.finRange (2 * k + 3)) (fun u => u == v)
    rw [countP_finRange_eq_unique v, List.length_finRange] at hadd
    have heq : (List.finRange (2 * k + 3)).countP (fun u => v != u) =
               (List.finRange (2 * k + 3)).countP (fun u => !(u == v)) := by
      apply countP_eq_of_eq_on
      intro u _
      by_cases h : u = v
      · subst h; simp
      · have h1' : (v != u) = true := by simp [bne_iff_ne, Ne.symm h]
        have h2' : (u == v) = false := beq_false_of_ne h
        simp [h1', h2']
    rw [heq]
    omega
  have hrem : (List.finRange (2 * k + 3)).countP (fun u => isRemovedEdge m v.val u.val) ≤ 1 := by
    apply countP_finRange_le_one_of_unique
    intro u1 u2 hu1 hu2
    exact Fin.ext (isRemovedEdge_unique_partner m v.val u1.val u2.val hu1 hu2)
  omega

/-- Exact number of removed edges in `allPairs (2k + 3)` when `m <= k`. -/
private theorem allPairs_removed_count (k m : Nat) (hm : m ≤ k) :
    (allPairs (2 * k + 3)).countP (fun e => isRemovedEdge m e.1.val e.2.val) = m := by
  unfold allPairs
  rw [countP_flatMap]
  have hinner : ∀ u : Fin (2 * k + 3),
      ((((List.finRange (2 * k + 3)).filter fun v => decide (u.val < v.val)).map fun v => (u, v)).countP
        fun e => isRemovedEdge m e.1.val e.2.val) =
      if u.val % 2 = 0 ∧ u.val / 2 < m then 1 else 0 := by
    intro u
    rw [List.countP_map, countP_filter_eq]
    by_cases hcond : u.val % 2 = 0 ∧ u.val / 2 < m
    · simp only [hcond, and_self, ↓reduceIte]
      have hlt : u.val + 1 < 2 * k + 3 := by omega
      let a : Fin (2 * k + 3) := ⟨u.val + 1, hlt⟩
      apply countP_finRange_eq_one_of_unique _ a
      · simp only [Function.comp_def, Bool.and_eq_true, decide_eq_true_eq, isRemovedEdge, Bool.or_eq_true]
        refine ⟨by dsimp [a]; omega, Or.inl ⟨⟨hcond.1, rfl⟩, hcond.2⟩⟩
      · intro v hv
        simp only [Function.comp_def, Bool.and_eq_true, decide_eq_true_eq, isRemovedEdge, Bool.or_eq_true] at hv
        rcases hv with ⟨huv, ⟨⟨_, heq⟩, _⟩ | ⟨⟨_, heq⟩, _⟩⟩
        · exact Fin.ext heq
        · omega
    · simp only [hcond, ↓reduceIte]
      rw [List.countP_eq_zero]
      intro v _ hv
      simp only [Function.comp_def, Bool.and_eq_true, decide_eq_true_eq, isRemovedEdge, Bool.or_eq_true] at hv
      rcases hv with ⟨huv, ⟨⟨heven, _⟩, hdiv⟩ | ⟨⟨_, heq⟩, _⟩⟩
      · exact hcond ⟨heven, hdiv⟩
      · omega
  have hmap : ((List.finRange (2 * k + 3)).map fun u =>
      ((((List.finRange (2 * k + 3)).filter fun v => decide (u.val < v.val)).map fun v => (u, v)).countP
        fun e => isRemovedEdge m e.1.val e.2.val)) =
      ((List.finRange (2 * k + 3)).map fun u =>
        if u.val % 2 = 0 ∧ u.val / 2 < m then 1 else 0) := by
    apply List.map_congr_left
    intro u _
    exact hinner u
  rw [hmap]
  have hsum_range : ∀ N : Nat,
      ((List.finRange N).map fun u => if u.val % 2 = 0 ∧ u.val / 2 < m then 1 else 0).sum =
      ((List.range N).map fun x => if x % 2 = 0 ∧ x / 2 < m then 1 else 0).sum := by
    intro N
    induction N with
    | zero => simp
    | succ N' ih =>
      rw [List.finRange_succ_last, List.range_succ, List.map_append, List.map_append,
          List.sum_append, List.sum_append, List.map_map]
      simp only [List.map_singleton, List.sum_singleton, Fin.val_last]
      rw [← ih]
      rfl
  rw [hsum_range (2 * k + 3)]
  have hcount_gen : ∀ N : Nat,
      ((List.range N).map fun x => if x % 2 = 0 ∧ x / 2 < m then 1 else 0).sum =
      Nat.min m ((N + 1) / 2) := by
    intro N
    induction N with
    | zero => simp
    | succ N' ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih]
      by_cases hcond : N' % 2 = 0 ∧ N' / 2 < m
      · simp only [hcond, and_self, ↓reduceIte, Nat.min_def]
        split <;> split <;> omega
      · simp only [hcond, ↓reduceIte, Nat.add_zero, Nat.min_def]
        split <;> split <;> omega
  rw [hcount_gen (2 * k + 3)]
  simp only [Nat.min_def]
  split <;> omega

/-- Exact edge count of `G_{k,m}`: `|E(G_{k,m})| = 2k^2 + 5k + 3 - m`. -/
theorem counterexample_numEdges (k m : Nat) (hm : m ≤ k) :
    (allEdges (counterexampleGraph k m)).length = 2 * k * k + 5 * k + 3 - m := by
  unfold allEdges
  rw [length_filter_eq_countP_local]
  have heq : (allPairs (2 * k + 3)).countP (fun e => (counterexampleGraph k m).adj e.1 e.2) =
             (allPairs (2 * k + 3)).countP (fun e => !isRemovedEdge m e.1.val e.2.val) := by
    apply countP_eq_of_eq_on
    intro e he
    rw [mem_allPairs] at he
    have hne : (e.1 != e.2) = true := by
      simp only [bne_iff_ne]
      intro h
      rw [h] at he
      exact Nat.lt_irrefl _ he
    simp [counterexampleGraph, hne]
  rw [heq]
  have hadd := countP_add_not (allPairs (2 * k + 3)) (fun e => isRemovedEdge m e.1.val e.2.val)
  have hrem := allPairs_removed_count k m hm
  have htot := two_mul_allPairs_length (2 * k + 3)
  have htot' : (allPairs (2 * k + 3)).length = 2 * k * k + 5 * k + 3 := by
    have : (2 * k + 3) * (2 * k + 3 - 1) = 2 * (2 * k * k + 5 * k + 3) := by
      have h1 : 2 * k + 3 - 1 = 2 * k + 2 := by omega
      rw [h1]
      have h2 : (2 * k + 3) * (2 * k + 2) = 4 * (k * k) + 10 * k + 6 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have : 2 * k * (2 * k) = 4 * (k * k) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm k 2 k, ← Nat.mul_assoc]
        omega
      have h3 : 2 * (2 * k * k + 5 * k + 3) = 4 * (k * k) + 10 * k + 6 := by
        rw [Nat.mul_add, Nat.mul_add]
        have : 2 * (2 * k * k) = 4 * (k * k) := by
          rw [Nat.mul_assoc 2 k k, ← Nat.mul_assoc]
        omega
      omega
    omega
  omega

/-- Helper: when a cut `S` has a single `true` vertex `u`, `cutSize G S = deg G u`. -/
private theorem cutSize_singleton_true {n : Nat} (G : SimpleGraph n)
    (S : Fin n → Bool) (u : Fin n)
    (hSu : S u = true) (hother : ∀ w : Fin n, w ≠ u → S w = false) :
    cutSize G S = deg G u := by
  unfold cutSize deg allEdges
  rw [countP_filter_eq]
  have heq : (allPairs n).countP (fun e => G.adj e.1 e.2 && (S e.1 != S e.2)) =
             (allPairs n).countP (fun e => G.adj e.1 e.2 && ((e.1 == u) || (e.2 == u))) := by
    apply countP_eq_of_eq_on
    intro e he
    rw [mem_allPairs] at he
    have hne : e.1 ≠ e.2 := fun h => Nat.lt_irrefl _ (h ▸ he)
    by_cases h1 : e.1 = u
    · subst h1
      have h2 : e.2 ≠ e.1 := Ne.symm hne
      simp [hSu, hother e.2 h2]
    · by_cases h2 : e.2 = u
      · subst h2
        simp [hSu, hother e.1 h1]
      · simp [h1, h2, hother e.1 h1, hother e.2 h2]
  rw [heq]
  have hsplit : ∀ l : List (Fin n × Fin n),
      (∀ e, e ∈ l → e.1.val < e.2.val) →
      l.countP (fun e => G.adj e.1 e.2 && ((e.1 == u) || (e.2 == u))) =
      l.countP (fun e => G.adj e.1 e.2 && (e.1 == u)) +
      l.countP (fun e => G.adj e.1 e.2 && (e.2 == u)) := by
    intro l hlt
    induction l with
    | nil => simp
    | cons e es ih =>
      have he := hlt e (List.Mem.head es)
      have ih' := ih (fun x hx => hlt x (List.Mem.tail e hx))
      simp only [List.countP_cons, ih']
      by_cases h1 : e.1 = u
      · have h2 : e.2 ≠ u := fun h => by rw [h1, h] at he; exact Nat.lt_irrefl _ he
        cases G.adj e.1 e.2 <;> simp [h1, h2] <;> omega
      · by_cases h2 : e.2 = u
        · cases G.adj e.1 e.2 <;> simp [h1, h2] <;> omega
        · cases G.adj e.1 e.2 <;> simp [h1, h2]
  rw [hsplit (allPairs n) (fun e he => (mem_allPairs e).mp he)]
  have hp1 : (allPairs n).countP (fun e => G.adj e.1 e.2 && (e.1 == u)) =
             (List.finRange n).countP (fun v => decide (u.val < v.val) && G.adj u v) := by
    unfold allPairs
    rw [countP_flatMap]
    have hsum : ∀ l : List (Fin n), l.Nodup → u ∈ l →
        (l.map fun x =>
          ((((List.finRange n).filter fun v => decide (x.val < v.val)).map fun v => (x, v)).countP
            fun e => G.adj e.1 e.2 && (e.1 == u))).sum =
        (List.finRange n).countP (fun v => decide (u.val < v.val) && G.adj u v) := by
      intro l hnd hm
      induction l with
      | nil => cases hm
      | cons x xs ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.sum_cons]
        cases hm with
        | head =>
          have hhead : ((((List.finRange n).filter fun v => decide (u.val < v.val)).map fun v => (u, v)).countP
              fun e => G.adj e.1 e.2 && (e.1 == u)) =
              (List.finRange n).countP (fun v => decide (u.val < v.val) && G.adj u v) := by
            rw [List.countP_map, countP_filter_eq]
            apply countP_eq_of_eq_on
            intro v _
            simp
          have htail : (xs.map fun y =>
              ((((List.finRange n).filter fun v => decide (y.val < v.val)).map fun v => (y, v)).countP
                fun e => G.adj e.1 e.2 && (e.1 == u))).sum = 0 := by
            have h0 : ∀ y, y ∈ xs →
                ((((List.finRange n).filter fun v => decide (y.val < v.val)).map fun v => (y, v)).countP
                  fun e => G.adj e.1 e.2 && (e.1 == u)) = 0 := by
              intro y hy
              rw [List.countP_eq_zero]
              intro e he
              simp only [List.mem_map] at he
              rcases he with ⟨w, _, rfl⟩
              have hne : (y == u) = false := beq_false_of_ne (fun h => hnd.1 (h ▸ hy))
              simp [hne]
            clear hhead ih hnd
            induction xs with
            | nil => simp
            | cons z zs ihz =>
              simp only [List.map_cons, List.sum_cons, h0 z (List.Mem.head zs),
                         ihz (fun y hy => h0 y (List.Mem.tail z hy))]
          rw [hhead, htail, Nat.add_zero]
        | tail _ htail =>
          have hne : (x == u) = false := beq_false_of_ne (fun h => hnd.1 (h ▸ htail))
          have hhead : ((((List.finRange n).filter fun v => decide (x.val < v.val)).map fun v => (x, v)).countP
              fun e => G.adj e.1 e.2 && (e.1 == u)) = 0 := by
            rw [List.countP_eq_zero]
            intro e he
            simp only [List.mem_map] at he
            rcases he with ⟨w, _, rfl⟩
            simp [hne]
          rw [hhead, Nat.zero_add, ih hnd.2 htail]
    exact hsum (List.finRange n) (List.nodup_finRange n) (List.mem_finRange u)
  have hp2 : (allPairs n).countP (fun e => G.adj e.1 e.2 && (e.2 == u)) =
             (List.finRange n).countP (fun w => decide (w.val < u.val) && G.adj u w) := by
    unfold allPairs
    rw [countP_flatMap]
    have hinner : ∀ w : Fin n,
        ((((List.finRange n).filter fun v => decide (w.val < v.val)).map fun v => (w, v)).countP
          fun e => G.adj e.1 e.2 && (e.2 == u)) =
        if decide (w.val < u.val) && G.adj u w then 1 else 0 := by
      intro w
      rw [List.countP_map, countP_filter_eq]
      by_cases hcond : w.val < u.val ∧ G.adj u w = true
      · simp only [hcond.1, hcond.2, decide_true, Bool.and_true, ↓reduceIte]
        apply countP_finRange_eq_one_of_unique _ u
        · simp only [Function.comp_def, beq_self_eq_true, Bool.and_true, decide_eq_true_eq, Bool.and_eq_true]
          exact ⟨hcond.1, by rw [G.symm]; exact hcond.2⟩
        · intro v hv
          simp only [Function.comp_def, Bool.and_eq_true, beq_iff_eq] at hv
          exact hv.2.2
      · have hbf : (decide (w.val < u.val) && G.adj u w) = false := by
          cases h1 : decide (w.val < u.val)
          · rfl
          · cases h2 : G.adj u w
            · rfl
            · exfalso
              exact hcond ⟨of_decide_eq_true h1, h2⟩
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        rw [List.countP_eq_zero]
        intro v _ hv
        simp only [Function.comp_def, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
        rcases hv with ⟨hlt, hadj, rfl⟩
        rw [G.symm] at hadj
        exact hcond ⟨hlt, hadj⟩
    have hmap : ((List.finRange n).map fun w =>
        ((((List.finRange n).filter fun v => decide (w.val < v.val)).map fun v => (w, v)).countP
          fun e => G.adj e.1 e.2 && (e.2 == u))) =
        ((List.finRange n).map fun w => if decide (w.val < u.val) && G.adj u w then 1 else 0) := by
      apply List.map_congr_left
      intro w _
      exact hinner w
    rw [hmap]
    have hsum_count : ∀ l : List (Fin n), ∀ p : Fin n → Bool,
        (l.map fun x => if p x then 1 else 0).sum = l.countP p := by
      intro l p
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
        cases p x <;> simp <;> omega
    exact hsum_count (List.finRange n) _
  rw [hp1, hp2]
  have hcomb : ∀ l : List (Fin n),
      l.countP (fun v => decide (u.val < v.val) && G.adj u v) +
      l.countP (fun w => decide (w.val < u.val) && G.adj u w) =
      l.countP (fun v => G.adj u v) := by
    intro l
    induction l with
    | nil => simp
    | cons v vs ih =>
      simp only [List.countP_cons]
      by_cases hgt : u.val < v.val
      · have hlt : ¬ v.val < u.val := by omega
        cases G.adj u v <;> simp [hgt, hlt] <;> omega
      · by_cases hlt : v.val < u.val
        · cases G.adj u v <;> simp [hgt, hlt] <;> omega
        · have heq : v = u := Fin.ext (by omega)
          subst heq
          simp [hgt, G.loopless]
          exact ih
  exact hcomb (List.finRange n)

/-- Symmetry of `cutSize` under complementing `S`. -/
private theorem cutSize_compl {n : Nat} (G : SimpleGraph n) (S : Fin n → Bool) :
    cutSize G (fun v => !S v) = cutSize G S := by
  unfold cutSize
  apply countP_eq_of_eq_on
  intro e _
  dsimp only
  cases S e.1 <;> cases S e.2 <;> rfl

/-- Helper: if `countP S = 1` on `finRange n`, then `S` is true at a unique vertex `u`. -/
private theorem exists_unique_of_countP_eq_one {n : Nat} (S : Fin n → Bool)
    (h1 : (List.finRange n).countP S = 1) :
    ∃ u : Fin n, S u = true ∧ ∀ w : Fin n, w ≠ u → S w = false := by
  have hex : ∃ u : Fin n, S u = true := by
    have hpos : 0 < (List.finRange n).countP S := by omega
    rw [List.countP_pos_iff] at hpos
    rcases hpos with ⟨u, _, hu⟩
    exact ⟨u, hu⟩
  rcases hex with ⟨u, hSu⟩
  refine ⟨u, hSu, ?_⟩
  intro w hne
  cases hSw : S w
  · rfl
  · have hge2 : (List.finRange n).countP (fun x => (x == u) || (x == w)) ≤ (List.finRange n).countP S := by
      apply countP_mono_local
      intro x _ hx
      simp only [Bool.or_eq_true, beq_iff_eq] at hx
      cases hx with
      | inl h => subst h; exact hSu
      | inr h => subst h; exact hSw
    have h2 : (List.finRange n).countP (fun x => (x == u) || (x == w)) = 2 := by
      have hdisj : ∀ l : List (Fin n),
          l.countP (fun x => (x == u) || (x == w)) =
          l.countP (fun x => x == u) + l.countP (fun x => x == w) := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.countP_cons, ih]
          by_cases hxu : x = u
          · subst hxu
            have hxw : (x == w) = false := beq_false_of_ne (Ne.symm hne)
            simp [hxw]; omega
          · by_cases hxw : x = w
            · subst hxw
              have hxu' : (x == u) = false := beq_false_of_ne hne
              simp [hxu']; omega
            · have h1' : (x == u) = false := beq_false_of_ne hxu
              have h2' : (x == w) = false := beq_false_of_ne hxw
              simp [h1', h2']
      rw [hdisj, countP_finRange_eq_unique u, countP_finRange_eq_unique w]
    omega

/-- `G_{k,m}` is `(2k + 1)`-edge-connected (for all `k : Nat`, `m <= k`). -/
theorem counterexample_edgeConnected_strong (k m : Nat) (hm : m ≤ k) :
    EdgeConnected (counterexampleGraph k m) (2 * k + 1) := by
  intro S ⟨u0, hu0⟩ ⟨v0, hv0⟩
  let s := (List.finRange (2 * k + 3)).countP S
  have hs_pos : 1 ≤ s := by
    have hpos : 0 < (List.finRange (2 * k + 3)).countP S := by
      rw [List.countP_pos_iff]
      exact ⟨u0, List.mem_finRange u0, hu0⟩
    omega
  have hs_lt : s ≤ 2 * k + 2 := by
    have hnot_pos : 0 < (List.finRange (2 * k + 3)).countP (fun x => !S x) := by
      rw [List.countP_pos_iff]
      exact ⟨v0, List.mem_finRange v0, by simp [hv0]⟩
    have hadd := countP_add_not (List.finRange (2 * k + 3)) S
    rw [List.length_finRange] at hadd
    omega
  by_cases hs1 : s = 1
  · rcases exists_unique_of_countP_eq_one S hs1 with ⟨u, hSu, hother⟩
    rw [cutSize_singleton_true (counterexampleGraph k m) S u hSu hother]
    exact counterexample_minDegree k m u
  · by_cases hs2 : s = 2 * k + 2
    · have hcompl1 : (List.finRange (2 * k + 3)).countP (fun x => !S x) = 1 := by
        have hadd := countP_add_not (List.finRange (2 * k + 3)) S
        rw [List.length_finRange] at hadd
        omega
      rcases exists_unique_of_countP_eq_one (fun x => !S x) hcompl1 with ⟨v, hSv, hother⟩
      rw [← cutSize_compl, cutSize_singleton_true (counterexampleGraph k m) (fun x => !S x) v hSv hother]
      exact counterexample_minDegree k m v
    · have hge2 : 2 ≤ s := by omega
      have hle2k1 : s ≤ 2 * k + 1 := by omega
      have hcut_lb : (allPairs (2 * k + 3)).countP (fun e => S e.1 != S e.2) ≤
          cutSize (counterexampleGraph k m) S +
          (allPairs (2 * k + 3)).countP (fun e => isRemovedEdge m e.1.val e.2.val) := by
        unfold cutSize allEdges
        rw [countP_filter_eq]
        have heq : (allPairs (2 * k + 3)).countP
            (fun e => (counterexampleGraph k m).adj e.1 e.2 && (S e.1 != S e.2)) =
            (allPairs (2 * k + 3)).countP
            (fun e => (S e.1 != S e.2) && !(isRemovedEdge m e.1.val e.2.val)) := by
          apply countP_eq_of_eq_on
          intro e he
          rw [mem_allPairs] at he
          have hne : (e.1 != e.2) = true := by
            simp only [bne_iff_ne]
            intro h; rw [h] at he; exact Nat.lt_irrefl _ he
          simp [counterexampleGraph, hne, Bool.and_comm]
        rw [heq]
        exact countP_and_not_ge (allPairs (2 * k + 3))
          (fun e => S e.1 != S e.2) (fun e => isRemovedEdge m e.1.val e.2.val)
      have hcomp := complete_cut_count S
      dsimp only at hcomp
      rw [hcomp, allPairs_removed_count k m hm] at hcut_lb
      have hcut_lb' : s * (2 * k + 3 - s) ≤ cutSize (counterexampleGraph k m) S + m := hcut_lb
      have hquad : 4 * k + 2 ≤ s * (2 * k + 3 - s) := by
        have h1 : s = (s - 2) + 2 := by omega
        have h2 : 2 * k + 3 - s = (2 * k + 1 - s) + 2 := by omega
        have hid : s * (2 * k + 3 - s) = (s - 2) * (2 * k + 1 - s) + (4 * k + 2) := by
          calc s * (2 * k + 3 - s)
              = ((s - 2) + 2) * ((2 * k + 1 - s) + 2) := by rw [← h1, ← h2]
            _ = (s - 2) * (2 * k + 1 - s) + (s - 2) * 2 + (2 * (2 * k + 1 - s) + 2 * 2) := by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
            _ = (s - 2) * (2 * k + 1 - s) + (4 * k + 2) := by omega
        omega
      omega

/-- Corollary: `G_{k,m}` is `2k`-edge-connected. -/
theorem counterexample_edgeConnected (k m : Nat) (hm : m ≤ k) :
    EdgeConnected (counterexampleGraph k m) (2 * k) := by
  intro S hu hv
  have := counterexample_edgeConnected_strong k m hm S hu hv
  omega

-- ============================================================================
-- Section 6: Disproof of Problem 15 (A. Kostochka) for ALL k >= 2
-- ============================================================================

/-- Main obstruction theorem: for every `k >= 2` and `2 <= m <= k`, the graph
    `G_{k,m} = K_{2k+3} - M_m` has NO partition of its edge set into simple
    paths of length at least `2k + 1`. -/
theorem counterexample_no_path_partition (k m : Nat) (hk : 2 ≤ k)
    (hm_lo : 2 ≤ m) (hm_hi : m ≤ k) :
    ¬ Nonempty (PathPartition (counterexampleGraph k m) (2 * k + 1)) := by
  rintro ⟨P⟩
  have ⟨hlo, hhi⟩ := pathPartition_edge_bounds P
  rw [counterexample_numEdges k m hm_hi] at hlo hhi
  have hsub : 2 * k + 3 - 1 = 2 * k + 2 := by omega
  rw [hsub] at hhi
  have hupper_lt : P.paths.length * (2 * k + 1) < (k + 2) * (2 * k + 1) := by
    have hmul : (k + 2) * (2 * k + 1) = 2 * k * k + 5 * k + 2 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have : k * (2 * k) = 2 * k * k := by
        rw [Nat.mul_left_comm, Nat.mul_assoc]
      omega
    omega
  have hp_le : P.paths.length ≤ k + 1 := by
    by_cases h : P.paths.length ≤ k + 1
    · exact h
    · have hge : k + 2 ≤ P.paths.length := by omega
      have := Nat.mul_le_mul_right (2 * k + 1) hge
      omega
  have hlower_lt : (k + 1) * (2 * k + 2) < P.paths.length * (2 * k + 2) := by
    have hmul : (k + 1) * (2 * k + 2) = 2 * k * k + 4 * k + 2 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have : k * (2 * k) = 2 * k * k := by
        rw [Nat.mul_left_comm, Nat.mul_assoc]
      omega
    omega
  have hp_ge : k + 2 ≤ P.paths.length := by
    by_cases h : k + 2 ≤ P.paths.length
    · exact h
    · have hle : P.paths.length ≤ k + 1 := by omega
      have := Nat.mul_le_mul_right (2 * k + 2) hle
      omega
  omega

/-- Full Disproof of Kostochka's Conjecture (Problem 15) for every `k >= 2`:
    For every `k >= 2`, there exists a finite simple graph `G` on `2k + 3`
    vertices which is `(2k + 1)`-edge-connected (hence `2k`-edge-connected)
    with `delta(G) >= 2k + 1`, yet has no partition of `E(G)` into simple
    paths of length at least `2k + 1`. -/
theorem kostochka_problem15_disproved_all_k_ge_2 (k : Nat) (hk : 2 ≤ k) :
    ∃ (G : SimpleGraph (2 * k + 3)),
      EdgeConnected G (2 * k) ∧
      EdgeConnected G (2 * k + 1) ∧
      MinDegreeAtLeast G (2 * k + 1) ∧
      ¬ Nonempty (PathPartition G (2 * k + 1)) :=
  ⟨counterexampleGraph k 2,
   counterexample_edgeConnected k 2 hk,
   counterexample_edgeConnected_strong k 2 hk,
   counterexample_minDegree k 2,
   counterexample_no_path_partition k 2 hk (Nat.le_refl 2) hk⟩

/-- Explicit smallest counterexample (`k = 2`): `G_{2,2} = K_7 - {{0,1}, {2,3}}`
    on `7` vertices and `19` edges is `5`-edge-connected (hence `4`-edge-connected)
    with `delta >= 5`, yet has no partition into simple paths of length `>= 5`. -/
theorem kostochka_problem15_disproved_k2 :
    EdgeConnected (counterexampleGraph 2 2) 4 ∧
    EdgeConnected (counterexampleGraph 2 2) 5 ∧
    MinDegreeAtLeast (counterexampleGraph 2 2) 5 ∧
    (allEdges (counterexampleGraph 2 2)).length = 19 ∧
    ¬ Nonempty (PathPartition (counterexampleGraph 2 2) 5) :=
  ⟨counterexample_edgeConnected 2 2 (Nat.le_refl 2),
   counterexample_edgeConnected_strong 2 2 (Nat.le_refl 2),
   counterexample_minDegree 2 2,
   counterexample_numEdges 2 2 (Nat.le_refl 2),
   counterexample_no_path_partition 2 2 (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_refl 2)⟩

/-- Direct negation of the universally quantified conjecture (Problem 15). -/
theorem kostochka_problem15_false :
    ¬ (∀ k : Nat, 1 ≤ k → ∀ n : Nat, ∀ G : SimpleGraph n,
        EdgeConnected G (2 * k) → MinDegreeAtLeast G (2 * k + 1) →
        Nonempty (PathPartition G (2 * k + 1))) := by
  intro hconj
  have ⟨h4, _, hdeg, _, hno⟩ := kostochka_problem15_disproved_k2
  exact hno (hconj 2 (by omega) 7 (counterexampleGraph 2 2) h4 hdeg)

end KostochkaProblem15

#print axioms KostochkaProblem15.kostochka_problem15_disproved_all_k_ge_2
#print axioms KostochkaProblem15.kostochka_problem15_disproved_k2
#print axioms KostochkaProblem15.kostochka_problem15_false
