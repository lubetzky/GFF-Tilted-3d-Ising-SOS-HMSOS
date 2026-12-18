-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import TiltedIsing.Impl.RG.DiracParityWickGraphs
import Mathlib.Tactic

/-!
# Degree constraints on connected reference Wick graphs

In the reference density expansion, source insertions have degree one and the smooth interaction
insertions have degree two (§5.7.3 [`sec:height-gaussianity`]). The handshake lemma and the
edge lower bound for a connected graph show that such a graph has at most two source vertices.
This is the graph-theoretic source-count consequence of the path/cycle reduction.
-/

@[expose] public section

open scoped Sym2

namespace TiltedIsing.Impl.RG

/-- A simple connected Wick graph with `m` labeled source vertices and `n` interaction vertices.
The left summand contains the degree-one source vertices; the right summand contains the
degree-two interaction vertices. -/
def ReferenceDensityConnectedWickGraph (m n : ℕ) :=
  {G : SimpleGraph (Fin m ⊕ Fin n) //
    G.Connected ∧ (∀ i, (G.neighborSet (Sum.inl i)).ncard = 1) ∧
      (∀ j, (G.neighborSet (Sum.inr j)).ncard = 2)}

/-- A connected finite simple graph whose vertices have degree one at the sources and degree two
at interaction insertions cannot have three or more sources. -/
theorem referenceDensityConnectedWickGraph_sourceCount_le_two
    (m n : ℕ) (G : ReferenceDensityConnectedWickGraph m n) : m ≤ 2 := by
  classical
  let H : SimpleGraph (Fin m ⊕ Fin n) := G.1
  letI : DecidableRel H.Adj := Classical.decRel _
  have hconnected : H.Connected := G.2.1
  have hsource : ∀ i, H.degree (Sum.inl i) = 1 := by
    intro i
    rw [← H.ncard_neighborSet]
    exact G.2.2.1 i
  have hinteraction : ∀ j, H.degree (Sum.inr j) = 2 := by
    intro j
    rw [← H.ncard_neighborSet]
    exact G.2.2.2 j
  have hinteractionG : ∀ j, G.1.degree (Sum.inr j) = 2 := by
    intro j
    rw [← G.1.ncard_neighborSet]
    exact G.2.2.2 j
  have hdegreeSum : (∑ v : Fin m ⊕ Fin n, H.degree v) = m + 2 * n := by
    rw [Fintype.sum_sum_type]
    simp [hsource, hinteraction]
    ring
  have hhandshake : (∑ v : Fin m ⊕ Fin n, H.degree v) =
      2 * Nat.card H.edgeSet := by
    rw [H.sum_degrees_eq_twice_card_edges, ← H.card_edgeSet, ← Nat.card_eq_fintype_card]
  have hconnectedEdges : Nat.card (Fin m ⊕ Fin n) ≤ Nat.card H.edgeSet + 1 :=
    hconnected.card_vert_le_card_edgeSet_add_one
  have hcardVerts : Nat.card (Fin m ⊕ Fin n) = m + n := by simp
  have hlow : m + n ≤ Nat.card H.edgeSet + 1 := by
    simpa [hcardVerts] using hconnectedEdges
  have hsum : m + 2 * n = 2 * Nat.card H.edgeSet := hdegreeSum.symm.trans hhandshake
  omega

/-- Every connected graph in this degree model has an even number of source vertices. Each
interaction contributes two incident half-edges, and the handshake identity counts all degrees
as twice the edge count. -/
theorem referenceDensityConnectedWickGraph_sourceCount_even
    (m n : ℕ) (G : ReferenceDensityConnectedWickGraph m n) : Even m := by
  classical
  let H : SimpleGraph (Fin m ⊕ Fin n) := G.1
  letI : DecidableRel H.Adj := Classical.decRel _
  have hsource : ∀ i, H.degree (Sum.inl i) = 1 := by
    intro i
    rw [← H.ncard_neighborSet]
    exact G.2.2.1 i
  have hinteraction : ∀ j, H.degree (Sum.inr j) = 2 := by
    intro j
    rw [← H.ncard_neighborSet]
    exact G.2.2.2 j
  have hdegreeSum : (∑ v : Fin m ⊕ Fin n, H.degree v) = m + 2 * n := by
    rw [Fintype.sum_sum_type]
    simp [hsource, hinteraction]
    ring
  have hhandshake : (∑ v : Fin m ⊕ Fin n, H.degree v) =
      2 * Nat.card H.edgeSet := by
    rw [H.sum_degrees_eq_twice_card_edges, ← H.card_edgeSet, ← Nat.card_eq_fintype_card]
  have hsum : m + 2 * n = 2 * Nat.card H.edgeSet := hdegreeSum.symm.trans hhandshake
  refine ⟨Nat.card H.edgeSet - n, ?_⟩
  omega

/-- The degree constraints and connectedness leave exactly the vacuum case or the two-source
chain case. This is the source-count part of the cycle/path alternative in §5.7.3 [`sec:height-gaussianity`]. -/
theorem referenceDensityConnectedWickGraph_sourceCount_eq_zero_or_two
    (m n : ℕ) (G : ReferenceDensityConnectedWickGraph m n) : m = 0 ∨ m = 2 := by
  have hle := referenceDensityConnectedWickGraph_sourceCount_le_two m n G
  have heven := referenceDensityConnectedWickGraph_sourceCount_even m n G
  rcases heven with ⟨k, hk⟩
  omega

/-- The connected degree-two Wick graphs are cycles in the vacuum case and trees in the
two-source case. The latter is the graph-theoretic chain case: connectedness plus the degree
constraints gives exactly `|V| - 1` edges, hence a tree. -/
theorem referenceDensityConnectedWickGraph_cycle_or_tree
    (m n : ℕ) (G : ReferenceDensityConnectedWickGraph m n)
    [DecidableRel G.1.Adj] :
    (m = 0 ∧ ∀ v : Fin m ⊕ Fin n, (G.1.neighborSet v).ncard = 2) ∨
      (m = 2 ∧ G.1.IsTree) := by
  classical
  let H : SimpleGraph (Fin m ⊕ Fin n) := G.1
  letI : DecidableRel H.Adj := Classical.decRel _
  have hsource : ∀ i, H.degree (Sum.inl i) = 1 := by
    intro i
    rw [← H.ncard_neighborSet]
    exact G.2.2.1 i
  have hinteraction : ∀ j, H.degree (Sum.inr j) = 2 := by
    intro j
    rw [← H.ncard_neighborSet]
    exact G.2.2.2 j
  have hdegreeSum : (∑ v : Fin m ⊕ Fin n, H.degree v) = m + 2 * n := by
    rw [Fintype.sum_sum_type]
    simp [hsource, hinteraction]
    ring
  have hhandshake : (∑ v : Fin m ⊕ Fin n, H.degree v) =
      2 * Nat.card H.edgeSet := by
    rw [H.sum_degrees_eq_twice_card_edges, ← H.card_edgeSet, ← Nat.card_eq_fintype_card]
  have hsourceShape := referenceDensityConnectedWickGraph_sourceCount_eq_zero_or_two m n G
  rcases hsourceShape with hm | hm
  · left
    subst m
    refine ⟨rfl, ?_⟩
    intro v
    cases v with
    | inl i => exact Fin.elim0 i
    | inr j => exact G.2.2.2 j
  · right
    subst m
    refine ⟨rfl, ?_⟩
    have hsum : 2 + 2 * n = 2 * Nat.card H.edgeSet := by
      simpa using hdegreeSum.symm.trans hhandshake
    have hverts : Nat.card (Fin 2 ⊕ Fin n) = 2 + n := by simp
    have hedges : Nat.card H.edgeSet + 1 = Nat.card (Fin 2 ⊕ Fin n) := by
      rw [hverts]
      omega
    exact (SimpleGraph.isTree_iff_connected_and_card).2 ⟨G.2.1, hedges⟩

/-- For source order at least three, the connected Wick graph type is empty at every fixed
interaction order. Consequently a connected coefficient of that source order has no graph
contribution. -/
theorem referenceDensityConnectedWickGraph_isEmpty_of_sourceOrder_ge_three
    {m n : ℕ} (hm : 3 ≤ m) : IsEmpty (ReferenceDensityConnectedWickGraph m n) := by
  refine ⟨fun G => ?_⟩
  have hle := referenceDensityConnectedWickGraph_sourceCount_le_two m n G
  omega

private theorem currentPairing_edgeCount_le {V : Type*} [Fintype V]
    {q : ℕ} (b w : Fin q → V) (σ : Equiv.Perm (Fin q)) :
    Nat.card (diracWickContractionGraph b w σ).edgeSet ≤ q := by
  classical
  let G := diracWickContractionGraph b w σ
  have hchoose : ∀ e : Sym2 V, e ∈ G.edgeSet →
      ∃ i : Fin q, e = s(b (σ i), w i) := by
    refine Sym2.ind fun u v he => ?_
    rw [SimpleGraph.mem_edgeSet] at he
    obtain ⟨_, i, hi⟩ := he
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨i, rfl⟩
    · exact ⟨i, Sym2.eq_swap⟩
  let f : G.edgeSet → Fin q := fun e => Classical.choose (hchoose e.1 e.2)
  have hspec (e : G.edgeSet) : e.1 = s(b (σ (f e)), w (f e)) :=
    Classical.choose_spec (hchoose e.1 e.2)
  have hf : Function.Injective f := by
    intro e e' he
    apply Subtype.ext
    rw [hspec e, hspec e', he]
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
    Fintype.card_le_of_injective f hf

/-- After the free current factors have been reduced to pairings, a connected pairing
of the one current per source and two currents per interaction has zero or two sources.
This version counts pairing occurrences and thus also covers loops and parallel edges. -/
theorem referenceDensityConnectedCurrentPairing_sourceCount
    {m n q : ℕ} (b w : Fin q → Fin m ⊕ Fin n) (σ : Equiv.Perm (Fin q))
    (hslots : m + 2 * n = 2 * q) (hconnected : (diracWickContractionGraph b w σ).Connected) :
    m = 0 ∨ m = 2 := by
  classical
  let G := diracWickContractionGraph b w σ
  have he : Nat.card G.edgeSet ≤ q := currentPairing_edgeCount_le b w σ
  have hv : m + n ≤ Nat.card G.edgeSet + 1 := by
    simpa using hconnected.card_vert_le_card_edgeSet_add_one
  omega

/-- A connected Wick term built from paired density slots is a vacuum term or a
two-source tree. Both contractions of a two-cycle count as one current edge.
The edge bound includes collapsed loops and parallel edges. -/
theorem referenceDensityConnectedWickTwoCycles_vacuum_or_tree
    {m n q : ℕ} (owner : Fin q → Fin m ⊕ Fin n) (σ : Equiv.Perm (Fin q))
    (hslots : m + 2 * n = q) (hinv : Function.Involutive σ)
    (hfixed : ∀ i, σ i ≠ i)
    (hconnected : (diracWickContractionGraph owner owner σ).Connected) :
    m = 0 ∨ (m = 2 ∧ (diracWickContractionGraph owner owner σ).IsTree) := by
  classical
  let R := {i : Fin q // i < σ i}
  let f : R ⊕ R → Fin q := Sum.elim Subtype.val (fun i => σ i.val)
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      cases x with
      | inl i =>
        cases y with
        | inl j => exact congrArg Sum.inl (Subtype.ext hxy)
        | inr j =>
          change i.val = σ j.val at hxy
          have h := i.property
          rw [hxy, hinv j.val] at h
          exact (not_lt_of_ge j.property.le h).elim
      | inr i =>
        cases y with
        | inl j =>
          change σ i.val = j.val at hxy
          have h := j.property
          rw [← hxy, hinv i.val] at h
          exact (not_lt_of_ge i.property.le h).elim
        | inr j => exact congrArg Sum.inr (Subtype.ext (σ.injective hxy))
    · intro i
      rcases lt_or_gt_of_ne (Ne.symm (hfixed i)) with h | h
      · exact ⟨Sum.inl ⟨i, h⟩, rfl⟩
      · exact ⟨Sum.inr ⟨σ i, by rwa [hinv i]⟩, hinv i⟩
  have hcard : Fintype.card R + Fintype.card R = q := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using
      Fintype.card_congr (Equiv.ofBijective f hbij)
  let d := Fintype.card R
  let e : Fin d ≃ R := (Fintype.equivFin R).symm
  let b : Fin d → Fin m ⊕ Fin n := fun j => owner (σ (e j).val)
  let w : Fin d → Fin m ⊕ Fin n := fun j => owner (e j).val
  have hgraph : diracWickContractionGraph b w (Equiv.refl (Fin d)) =
      diracWickContractionGraph owner owner σ := by
    ext u v
    change (u ≠ v ∧ ∃ j, (b j = u ∧ w j = v) ∨ (b j = v ∧ w j = u)) ↔
      (u ≠ v ∧ ∃ i, (owner (σ i) = u ∧ owner i = v) ∨
        (owner (σ i) = v ∧ owner i = u))
    constructor
    · rintro ⟨hne, j, hj⟩
      exact ⟨hne, (e j).val, hj⟩
    · rintro ⟨hne, i, hi⟩
      rcases lt_or_gt_of_ne (Ne.symm (hfixed i)) with h | h
      · refine ⟨hne, e.symm ⟨i, h⟩, ?_⟩
        simpa only [b, w, e.apply_symm_apply] using hi
      · let j : R := ⟨σ i, by rwa [hinv i]⟩
        refine ⟨hne, e.symm j, ?_⟩
        simpa only [b, w, e.apply_symm_apply, j, hinv i, and_comm, or_comm] using hi
  have hs : m + 2 * n = 2 * d := by
    dsimp [d]
    omega
  have hconn : (diracWickContractionGraph b w (Equiv.refl (Fin d))).Connected := by
    rwa [hgraph]
  rcases referenceDensityConnectedCurrentPairing_sourceCount b w (Equiv.refl (Fin d))
    hs hconn with hm | hm
  · exact Or.inl hm
  · refine Or.inr ⟨hm, (SimpleGraph.isTree_iff_connected_and_card).2 ⟨hconnected, ?_⟩⟩
    have hu : Nat.card (diracWickContractionGraph owner owner σ).edgeSet ≤ d := by
      rw [← hgraph]
      exact currentPairing_edgeCount_le b w (Equiv.refl (Fin d))
    have hl := hconnected.card_vert_le_card_edgeSet_add_one
    have hverts : Nat.card (Fin m ⊕ Fin n) = m + n := by simp
    rw [hverts] at hl ⊢
    omega

/-- The part of the signed connected Wick sum supported on current pairings
is zero at every fixed interaction order for three or more sources. The
covariance matrix may have repeated physical labels. -/
theorem referenceDensityPairedWickSum_eq_zero_of_sourceOrder_ge_three
    {m n q : ℕ} (hm : 3 ≤ m) (hslots : m + 2 * n = q)
    (owner : Fin q → Fin m ⊕ Fin n) (C : Matrix (Fin q) (Fin q) ℂ) :
    letI : DecidablePred (fun σ : Equiv.Perm (Fin q) => Function.Involutive σ) :=
      Classical.decPred _
    letI : DecidablePred (fun σ : Equiv.Perm (Fin q) =>
      (diracWickContractionGraph owner owner σ).reachableSetoid = ⊤) := Classical.decPred _
    (∑ σ : Equiv.Perm (Fin q),
      if Function.Involutive σ ∧ (∀ i, σ i ≠ i) ∧
          (diracWickContractionGraph owner owner σ).reachableSetoid = ⊤ then
        gaussianMomentCoefficient C σ else 0) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro σ _
  split_ifs with h
  · obtain ⟨hinv, hfixed, htop⟩ := h
    have hconn : (diracWickContractionGraph owner owner σ).Connected := by
      letI : Nonempty (Fin m ⊕ Fin n) := ⟨Sum.inl ⟨0, by omega⟩⟩
      constructor
      intro u v
      change (diracWickContractionGraph owner owner σ).reachableSetoid u v
      rw [htop]
      trivial
    have hshape := referenceDensityConnectedWickTwoCycles_vacuum_or_tree
      owner σ hslots hinv hfixed hconn
    rcases hshape with h0 | ⟨h2, _⟩ <;> omega
  · rfl

/-! ### Current pairing occurrences

```lean
theorem referenceDensityConnectedCurrentPairing_sourceCount
    {m n q : ℕ} (b w : Fin q → Fin m ⊕ Fin n) (σ : Equiv.Perm (Fin q))
    (hslots : m + 2 * n = 2 * q) (hconnected : (diracWickContractionGraph b w σ).Connected) :
    m = 0 ∨ m = 2
```

- `m`, `n`, and `q` count the labelled sources, interactions, and pairing occurrences.
- `b`, `w`, and `σ` give the two endpoint lists and their pairing.
- `hslots` counts one current slot per source and two per interaction.
- `hconnected` tests connectivity on the support of those edges.
- The conclusion allows vacuum pairings and two-source pairings.
-/

/-! ### Connected Wick graph source count

```lean
theorem referenceDensityConnectedWickGraph_sourceCount_le_two
    (m n : ℕ) (G : ReferenceDensityConnectedWickGraph m n) : m ≤ 2
```

- Graph vertices: `Fin m` are external sources of degree one, and `Fin n` are interaction
  vertices of degree two.
- Connectivity: the subtype requires `G.Connected`.
- Conclusion: handshaking plus the connected edge lower bound gives at most two source vertices.

```lean
theorem referenceDensityConnectedWickGraph_isEmpty_of_sourceOrder_ge_three
    {m n : ℕ} (hm : 3 ≤ m) : IsEmpty (ReferenceDensityConnectedWickGraph m n)
```

- Source order: `hm` requires at least three external degree-one vertices.
- Interaction order: `n` is any fixed finite number of degree-two vertices.
- Conclusion: no connected Wick graph can contribute at that source order.
 -/

/-! ### Supporting statement — cycle or chain graph shape

```lean
theorem referenceDensityConnectedWickGraph_cycle_or_tree
    (m n : ℕ) (G : ReferenceDensityConnectedWickGraph m n)
    [DecidableRel G.1.Adj] :
    (m = 0 ∧ ∀ v : Fin m ⊕ Fin n, (G.1.neighborSet v).ncard = 2) ∨
      (m = 2 ∧ G.1.IsTree)
```

- Graph model: sources have degree one, interactions degree two, and the graph is connected.
- Vacuum case: no sources leaves every vertex degree two, the cycle condition.
- Two-source case: the degree sum and handshake identity show `|E| + 1 = |V|`; connectedness
  then gives a tree, the path or chain condition.
 -/

end TiltedIsing.Impl.RG
