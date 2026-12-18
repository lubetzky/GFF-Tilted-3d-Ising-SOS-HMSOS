-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.Data.Set.Card.Arithmetic

import Mathlib.Tactic

/-!
# Rooted connected vertex sets in bounded degree graphs

The depth-first walk encoding is the one used in the proof of Proposition 2.14 [`prop:positive-budget`]; §3.2.3 [`sec:sos-positive-expansion`]: a spanning tree on a connected set, rooted at its prescribed vertex, has a closed
depth-first traversal of length twice the number of edges. Each step of that traversal is a
neighbor choice.
-/

@[expose] public section

namespace TiltedIsing.Impl.Combinatorics

open SimpleGraph
universe u
variable {V : Type u}

/-- Finite connected vertex sets of cardinality `m` that contain the prescribed root. -/
def rootedConnectedVertexSets (G : SimpleGraph V) (root : V) (m : ℕ) : Set (Finset V) :=
  {S | S.card = m ∧ root ∈ S ∧ (G.induce (S : Set V)).Connected}

private theorem card_biUnion_le_sum_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → Finset β) : (s.biUnion f).card ≤ ∑ a ∈ s, (f a).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.biUnion_insert]
      calc
        (f a ∪ s.biUnion f).card ≤ (f a).card + (s.biUnion f).card := Finset.card_union_le _ _
        _ ≤ (f a).card + ∑ b ∈ s, (f b).card := Nat.add_le_add_left ih _
        _ = ∑ b ∈ insert a s, (f b).card := by simp [ha]

private def prependWalk (G : SimpleGraph V) {root : V} (w : G.neighborSet root)
    (p : Σ v : V, G.Walk w.1 v) : Σ v : V, G.Walk root v :=
  ⟨p.1, Walk.cons w.2 p.2⟩

/-- The finite set of walks of a specified length that start at `root`, with arbitrary endpoint.
The first step is partitioned by its neighbor. -/
private noncomputable def walksFrom (G : SimpleGraph V) [LocallyFinite G] :
    (root : V) → ℕ → Finset (Σ v : V, G.Walk root v) := by
  classical
  intro root n
  induction n generalizing root with
  | zero => exact {⟨root, Walk.nil⟩}
  | succ n ih =>
      exact (Finset.univ : Finset (G.neighborSet root)).biUnion fun w =>
        (ih w.1).image (prependWalk G w)

private theorem card_walksFrom_le (G : SimpleGraph V) [LocallyFinite G] [DecidableRel G.Adj]
    (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ) (root : V) (n : ℕ) :
    (walksFrom G root n).card ≤ Δ ^ n := by
  classical
  induction n generalizing root with
  | zero => simp [walksFrom]
  | succ n ih =>
      change (((Finset.univ : Finset (G.neighborSet root)).biUnion fun w =>
        (walksFrom G w.1 n).image (prependWalk G w)).card ≤ Δ ^ (n + 1))
      calc
        (walksFrom G root (n + 1)).card ≤
            ∑ w ∈ (Finset.univ : Finset (G.neighborSet root)),
              ((walksFrom G w.1 n).image (prependWalk G w)).card :=
          card_biUnion_le_sum_card (Finset.univ) _
        _ ≤ ∑ w ∈ (Finset.univ : Finset (G.neighborSet root)), Δ ^ n := by
          apply Finset.sum_le_sum
          intro w hw
          exact (Finset.card_image_le).trans (ih w.1)
        _ = Fintype.card (G.neighborSet root) * Δ ^ n := by simp
        _ = G.degree root * Δ ^ n := by rw [SimpleGraph.card_neighborSet_eq_degree]
        _ ≤ Δ * Δ ^ n := Nat.mul_le_mul_right _ (hdeg root)
        _ = Δ ^ (n + 1) := by simp [pow_succ, Nat.mul_comm]

private theorem mem_walksFrom {G : SimpleGraph V} [LocallyFinite G] [DecidableRel G.Adj]
    {root v : V} (p : G.Walk root v) : ⟨v, p⟩ ∈ walksFrom G root p.length := by
  classical
  induction p with
  | nil => simp [walksFrom]
  | @cons u v w hadj p ih =>
      refine Finset.mem_biUnion.mpr ⟨⟨v, hadj⟩, Finset.mem_univ _, ?_⟩
      apply Finset.mem_image.mpr
      exact ⟨⟨w, p⟩, ih, rfl⟩

/-- A finite tree has a closed depth-first walk from any chosen root that visits all vertices and
uses every tree edge exactly twice. -/
private theorem tree_walk_cover_aux :
    ∀ n : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTree → Fintype.card V = n → ∀ root : V,
        ∃ p : G.Walk root root, p.length = 2 * (Fintype.card V - 1) ∧
          ∀ v : V, v ∈ p.support := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V instV G instAdj hT hcard root
    classical
    by_cases hsmall : n ≤ 1
    · have hcard1 : Fintype.card V = 1 := by
        have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨root⟩
        omega
      letI : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      refine ⟨Walk.nil, ?_, ?_⟩
      · simp [hcard1]
      · intro v
        have hv : v = root := Subsingleton.elim _ _
        simpa [hv]
    · have htwo : 1 < Fintype.card V := by omega
      letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp htwo
      obtain ⟨x, y, hxy, hxleaf, hyleaf⟩ := hT.exists_ne_and_degree_eq_one
      let leaf := if root = x then y else x
      have hrleaf : root ≠ leaf := by
        by_cases hrx : root = x
        · simp [leaf, hrx, hxy]
        · simpa [leaf, hrx] using hrx
      have hleaf : G.degree leaf = 1 := by
        by_cases hrx : root = x
        · have hleafEq : leaf = y := by simp [leaf, hrx]
          rw [hleafEq]
          exact hyleaf
        · have hleafEq : leaf = x := by simp [leaf, hrx]
          rw [hleafEq]
          exact hxleaf
      obtain ⟨u, hleafU, huUnique⟩ :=
        (SimpleGraph.degree_eq_one_iff_existsUnique_adj (G := G) (v := leaf)).mp hleaf
      have huLeaf : G.Adj u leaf := hleafU.symm
      have huNe : u ≠ leaf := by
        intro h
        subst u
        exact G.loopless.1 leaf hleafU
      let H := G.induce ({leaf}ᶜ)
      have hHconn : H.Connected :=
        hT.connected.induce_compl_singleton_of_degree_eq_one hleaf
      have hHtree : H.IsTree := ⟨hHconn, hT.isAcyclic.induce ({leaf}ᶜ)⟩
      have hsubcard : Fintype.card (↥({leaf}ᶜ : Set V)) = Fintype.card V - 1 := by
        change Fintype.card {v : V // ¬ v = leaf} = Fintype.card V - 1
        rw [Fintype.card_subtype_compl (fun v : V => v = leaf)]
        simp
      have hHcard : Fintype.card (↥({leaf}ᶜ : Set V)) < n := by
        rw [hsubcard, hcard]
        omega
      let root' : ↥({leaf}ᶜ : Set V) := ⟨root, by simpa using hrleaf⟩
      obtain ⟨p, hpLen, hpCover⟩ := ih _ hHcard H hHtree rfl root'
      let emb := SimpleGraph.Embedding.induce (G := G) ({leaf}ᶜ : Set V)
      let q : G.Walk root root := p.map emb.toHom
      have hqSupport : q.support = p.support.map Subtype.val := by
        change (p.map emb.toHom).support = p.support.map Subtype.val
        rw [Walk.support_map]
        rfl
      have hqCover : ∀ z : V, z ≠ leaf → z ∈ q.support := by
        intro z hz
        rw [hqSupport]
        exact List.mem_map.mpr ⟨⟨z, by simpa using hz⟩, hpCover _, rfl⟩
      have hqAtU : u ∈ q.support := hqCover u huNe
      let left := q.takeUntil u hqAtU
      let right := q.dropUntil u hqAtU
      let excursion : G.Walk u u := Walk.cons huLeaf (Walk.cons huLeaf.symm Walk.nil)
      let tour : G.Walk root root := left.append (excursion.append right)
      have hsplitLen : left.length + right.length = q.length := by
        have hsplit : left.append right = q := q.take_spec hqAtU
        have heq := congrArg Walk.length hsplit
        simpa only [Walk.length_append] using heq
      have hqLen : q.length = 2 * (Fintype.card V - 2) := by
        have hpMapLen : q.length = p.length := by
          change (p.map emb.toHom).length = p.length
          exact Walk.length_map emb.toHom p
        rw [hpLen, hsubcard, hcard] at hpMapLen
        omega
      have htourLen : tour.length = 2 * (Fintype.card V - 1) := by
        have hlen : tour.length = left.length + right.length + 2 := by
          simp [tour, excursion, Walk.length_append, Walk.length_cons, Nat.add_assoc]
        rw [hlen, hsplitLen, hqLen]
        omega
      have hleft : left.support ⊆ tour.support := by
        intro z hz
        exact Walk.support_subset_support_append_left left (excursion.append right) hz
      have hright : right.support ⊆ tour.support := by
        intro z hz
        exact (Walk.support_subset_support_append_right left (excursion.append right))
          (Walk.support_subset_support_append_right excursion right hz)
      have hqSubset : ∀ z : V, z ∈ q.support → z ∈ tour.support := by
        intro z hz
        have hz' : z ∈ (left.append right).support := by
          exact (q.take_spec hqAtU) ▸ hz
        rcases (Walk.mem_support_append_iff left right).mp hz' with hzleft | hzright
        · exact hleft hzleft
        · exact hright hzright
      refine ⟨tour, htourLen, ?_⟩
      intro z
      by_cases hzl : z = leaf
      · subst z
        have : leaf ∈ excursion.support := by simp [excursion]
        exact Walk.support_subset_support_append_right left (excursion.append right) <|
          Walk.support_subset_support_append_left excursion right this
      · exact hqSubset z (hqCover z hzl)

private theorem tree_walk_cover (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hT : G.IsTree) (root : V) :
    ∃ p : G.Walk root root, p.length = 2 * (Fintype.card V - 1) ∧
      ∀ v : V, v ∈ p.support :=
  tree_walk_cover_aux (Fintype.card V) G hT rfl root

/-- A finite connected set is the support of a closed walk of length `2(m - 1)`, obtained from
a depth-first traversal of a spanning tree (the proof of Proposition 2.14 [`prop:positive-budget`]). -/
private theorem exists_walk_with_support (G : SimpleGraph V) [DecidableRel G.Adj]
    (root : V) (S : Finset V)
    (hS : S ∈ rootedConnectedVertexSets G root S.card) :
    ∃ p : G.Walk root root, p.length = 2 * (S.card - 1) ∧
      ∀ v : V, v ∈ p.support ↔ v ∈ S := by
  classical
  letI : Fintype (↥(S : Set V)) := Fintype.ofFinite (↥(S : Set V))
  let H := G.induce (S : Set V)
  have hconn : H.Connected := hS.2.2
  obtain ⟨T, hTle, hTree⟩ := hconn.exists_isTree_le
  let root' : ↥(S : Set V) := ⟨root, hS.2.1⟩
  obtain ⟨p, hpLen, hpCover⟩ := tree_walk_cover T hTree root'
  let emb := SimpleGraph.Embedding.induce (G := G) (S : Set V)
  let walk : G.Walk root root := (p.mapLe hTle).map emb.toHom
  have hcard : Fintype.card (↥(S : Set V)) = S.card := by simp
  have hlen : walk.length = 2 * (S.card - 1) := by
    have hmapLen : walk.length = p.length := by
      change ((p.mapLe hTle).map emb.toHom).length = p.length
      rw [Walk.length_map, Walk.length_mapLe]
    rw [hmapLen, hpLen, hcard]
  have hwalkSupport : walk.support = p.support.map Subtype.val := by
    change ((p.mapLe hTle).map emb.toHom).support = p.support.map Subtype.val
    rw [Walk.support_map, Walk.support_mapLe_eq_support]
    rfl
  refine ⟨walk, hlen, ?_⟩
  intro v
  constructor
  · intro hv
    rw [hwalkSupport] at hv
    rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩
    exact x.2
  · intro hv
    rw [hwalkSupport]
    exact List.mem_map.mpr ⟨⟨v, hv⟩, hpCover ⟨v, hv⟩, rfl⟩

/-- Choose the depth-first closed walk encoding a rooted connected set. -/
private noncomputable def rootedSetWalk (G : SimpleGraph V) [DecidableRel G.Adj]
    (root : V) (m : ℕ) (S : Finset V)
    (hS : S ∈ rootedConnectedVertexSets G root m) : G.Walk root root :=
  Classical.choose (exists_walk_with_support G root S (by simpa [hS.1]))

private theorem rootedSetWalk_spec (G : SimpleGraph V) [DecidableRel G.Adj]
    (root : V) (m : ℕ) (S : Finset V)
    (hS : S ∈ rootedConnectedVertexSets G root m) :
    (rootedSetWalk G root m S hS).length = 2 * (m - 1) ∧
      ∀ v : V, v ∈ (rootedSetWalk G root m S hS).support ↔ v ∈ S := by
  have h := Classical.choose_spec (exists_walk_with_support G root S (by simpa [hS.1]))
  simpa [rootedSetWalk, hS.1] using h

/-- For a simple graph of maximum degree `Δ`, the number of finite connected vertex sets of
size `m` containing a fixed root is at most `Δ^(2(m-1))`.

The proof injects the sets into closed depth-first walks of length `2(m-1)` and counts each step
as a choice from the current vertex's neighbor set. -/
private theorem rootedConnectedSetCount_of_degree (G : SimpleGraph V) [LocallyFinite G]
    [DecidableRel G.Adj]
    (Δ : ℕ) (hdeg : ∀ v : V, G.degree v ≤ Δ) (root : V) (m : ℕ) :
    (rootedConnectedVertexSets G root m).ncard ≤ Δ ^ (2 * (m - 1)) := by
  classical
  let L := 2 * (m - 1)
  let f : Finset V → Σ v : V, G.Walk root v := fun S =>
    ⟨root, if hS : S ∈ rootedConnectedVertexSets G root m then
      rootedSetWalk G root m S hS else Walk.nil⟩
  have hf : ∀ S ∈ rootedConnectedVertexSets G root m,
      f S ∈ (walksFrom G root L : Set (Σ v : V, G.Walk root v)) := by
    intro S hS
    have hlen := (rootedSetWalk_spec G root m S hS).1
    have hmem := mem_walksFrom (rootedSetWalk G root m S hS)
    rw [show (rootedSetWalk G root m S hS).length = L by simpa [L] using hlen] at hmem
    simpa only [f, dif_pos hS] using (Finset.mem_coe.mpr hmem)
  have hinj : Set.InjOn f (rootedConnectedVertexSets G root m) := by
    intro S hS T hT hEq
    apply Finset.ext
    intro v
    have hwalkEq : rootedSetWalk G root m S hS = rootedSetWalk G root m T hT := by
      have hEq' := hEq
      simp only [f, dif_pos hS, dif_pos hT] at hEq'
      injection hEq' with hroot hwalk
    have hsupportEq := congrArg (fun p : G.Walk root root => p.support) hwalkEq
    have hSspec := (rootedSetWalk_spec G root m S hS).2 v
    have hTspec := (rootedSetWalk_spec G root m T hT).2 v
    constructor
    · intro hv
      apply hTspec.mp
      rw [← hsupportEq]
      exact hSspec.mpr hv
    · intro hv
      apply hSspec.mp
      rw [hsupportEq]
      exact hTspec.mpr hv
  have hcount := Set.ncard_le_ncard_of_injOn f hf hinj (Finset.finite_toSet (walksFrom G root L))
  calc
    (rootedConnectedVertexSets G root m).ncard ≤
        (walksFrom G root L : Set (Σ v : V, G.Walk root v)).ncard := hcount
    _ = (walksFrom G root L).card := by simp
    _ ≤ Δ ^ L := card_walksFrom_le G Δ hdeg root L
    _ = Δ ^ (2 * (m - 1)) := by rfl

/-- For a simple graph whose finite neighbor sets all have cardinality at most `Δ`, the number
of finite connected vertex sets of size `m` containing a fixed root is at most
`Δ^(2(m-1))`. The degree bound is expressed directly by finite neighbor sets, so the statement
does not rely on an additional local-finiteness typeclass assumption. -/
theorem rootedConnectedSetCount (G : SimpleGraph V) (Δ : ℕ)
    (hdeg : ∀ v : V, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard ≤ Δ)
    (root : V) (m : ℕ) :
    (rootedConnectedVertexSets G root m).ncard ≤ Δ ^ (2 * (m - 1)) := by
  classical
  letI : LocallyFinite G := fun v => (hdeg v).1.fintype
  have hdegree : ∀ v : V, G.degree v ≤ Δ := by
    intro v
    rw [← SimpleGraph.ncard_neighborSet]
    exact (hdeg v).2
  exact rootedConnectedSetCount_of_degree G Δ hdegree root m

/-- Every fixed-root family of finite connected sets is finite: the depth-first encoding injects
it into the finite set of walks of the prescribed length. -/
theorem rootedConnectedVertexSets_finite (G : SimpleGraph V) [LocallyFinite G]
    [DecidableRel G.Adj] (root : V) (m : ℕ) :
    (rootedConnectedVertexSets G root m).Finite := by
  classical
  let L := 2 * (m - 1)
  let f : Finset V → Σ v : V, G.Walk root v := fun S =>
    ⟨root, if hS : S ∈ rootedConnectedVertexSets G root m then
      rootedSetWalk G root m S hS else Walk.nil⟩
  have hf : ∀ S ∈ rootedConnectedVertexSets G root m,
      f S ∈ (walksFrom G root L : Set (Σ v : V, G.Walk root v)) := by
    intro S hS
    have hlen := (rootedSetWalk_spec G root m S hS).1
    have hmem := mem_walksFrom (rootedSetWalk G root m S hS)
    rw [show (rootedSetWalk G root m S hS).length = L by simpa [L] using hlen] at hmem
    simpa only [f, dif_pos hS] using (Finset.mem_coe.mpr hmem)
  have hinj : Set.InjOn f (rootedConnectedVertexSets G root m) := by
    intro S hS T hT hEq
    apply Finset.ext
    intro v
    have hwalkEq : rootedSetWalk G root m S hS = rootedSetWalk G root m T hT := by
      have hEq' := hEq
      simp only [f, dif_pos hS, dif_pos hT] at hEq'
      injection hEq' with hroot hwalk
    have hsupportEq := congrArg (fun p : G.Walk root root => p.support) hwalkEq
    have hSspec := (rootedSetWalk_spec G root m S hS).2 v
    have hTspec := (rootedSetWalk_spec G root m T hT).2 v
    constructor
    · intro hv
      apply hTspec.mp
      rw [← hsupportEq]
      exact hSspec.mpr hv
    · intro hv
      apply hSspec.mp
      rw [hsupportEq]
      exact hTspec.mpr hv
  exact Set.Finite.of_injOn hf hinj (Finset.finite_toSet (walksFrom G root L))

/-- The finite connected vertex sets of size `m` that meet a prescribed finite set of roots are
bounded by the sum of the fixed-root depth-first walk bounds. -/
def connectedVertexSetsMeetingRoots (G : SimpleGraph V) (roots : Finset V) (m : ℕ) :
    Set (Finset V) :=
  {S | S.card = m ∧ (G.induce (S : Set V)).Connected ∧ ∃ r ∈ roots, r ∈ S}

/-- The finite-root family in `connectedVertexSetsMeetingRoots` is finite. -/
theorem connectedVertexSetsMeetingRoots_finite (G : SimpleGraph V) [LocallyFinite G]
    [DecidableRel G.Adj] (roots : Finset V) (m : ℕ) :
    (connectedVertexSetsMeetingRoots G roots m).Finite := by
  classical
  let U : Set (Finset V) := ⋃ r ∈ roots, rootedConnectedVertexSets G r m
  have hUfin : U.Finite := by
    apply roots.finite_toSet.biUnion
    intro r hr
    exact rootedConnectedVertexSets_finite G r m
  apply hUfin.subset
  intro S hS
  rcases hS with ⟨hcard, hconn, r, hr, hroot⟩
  exact Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨hr, ⟨hcard, hroot, hconn⟩⟩⟩

/-- For maximum degree `Δ`, the number of connected sets of size `m` meeting a finite root set is
at most the number of roots times `Δ^(2(m-1))`. -/
theorem connectedSetCountOnRoots (G : SimpleGraph V) [LocallyFinite G] [DecidableRel G.Adj]
    (Δ : ℕ) (hdeg : ∀ v : V, G.degree v ≤ Δ) (roots : Finset V) (m : ℕ) :
    (connectedVertexSetsMeetingRoots G roots m).ncard ≤ roots.card * Δ ^ (2 * (m - 1)) := by
  classical
  let U : Set (Finset V) := ⋃ r ∈ roots, rootedConnectedVertexSets G r m
  have hsub : connectedVertexSetsMeetingRoots G roots m ⊆ U := by
    rintro S ⟨hcard, hconn, r, hr, hroot⟩
    exact Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨hr, ⟨hcard, hroot, hconn⟩⟩⟩
  have hUfin : U.Finite := by
    apply roots.finite_toSet.biUnion
    intro r hr
    exact rootedConnectedVertexSets_finite G r m
  calc
    (connectedVertexSetsMeetingRoots G roots m).ncard ≤ U.ncard := Set.ncard_le_ncard hsub hUfin
    _ ≤ ∑ r ∈ roots, (rootedConnectedVertexSets G r m).ncard := by
      exact roots.set_ncard_biUnion_le (fun r => rootedConnectedVertexSets G r m)
    _ ≤ ∑ r ∈ roots, Δ ^ (2 * (m - 1)) := by
      apply Finset.sum_le_sum
      intro r hr
      exact rootedConnectedSetCount_of_degree G Δ hdeg r m
    _ = roots.card * Δ ^ (2 * (m - 1)) := by simp

end TiltedIsing.Impl.Combinatorics

end
