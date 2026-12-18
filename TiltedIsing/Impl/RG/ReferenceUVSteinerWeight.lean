-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic

/-! # The monotone tree length in the continuum reference weight

`referenceUV_steinerLength` takes the infimum of spanning-tree costs over finite
extensions of the observed positions. The cost of an edge is the
square root of its metric length.
-/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

open SimpleGraph

/-- Square-root metric length of an unordered edge in a finite extension. -/
@[expose] noncomputable def referenceUV_steinerEdgeCost {G : Type*} [PseudoMetricSpace G]
    (Y : Finset G) : Sym2 {x // x ∈ Y} → ℝ :=
  Sym2.lift ⟨fun x y => Real.sqrt (dist x.val y.val),
    fun x y => congrArg Real.sqrt (dist_comm x.val y.val)⟩

private noncomputable def treeEdges {G : Type*} (Y : Finset G)
    (T : SimpleGraph {x // x ∈ Y}) : Finset (Sym2 {x // x ∈ Y}) :=
  @SimpleGraph.edgeFinset _ T (Fintype.ofFinite T.edgeSet)

private theorem coe_treeEdges {G : Type*} (Y : Finset G)
    (T : SimpleGraph {x // x ∈ Y}) : (treeEdges Y T : Set _) = T.edgeSet :=
  @SimpleGraph.coe_edgeFinset _ T (Fintype.ofFinite T.edgeSet)

private def inclusion {G : Type*} {X Y : Finset G} (h : X ⊆ Y) :
    {x // x ∈ X} ↪ {x // x ∈ Y} :=
  ⟨fun x => ⟨x.val,h x.property⟩, fun _ _ he => Subtype.ext (congrArg (fun y : {y // y ∈ Y} => y.val) he)⟩

/-- Total square-root length of one complete graph on the finite extension. -/
noncomputable def referenceUV_steinerTreeCost {G : Type*} [PseudoMetricSpace G]
    (Y : Finset G) (T : SimpleGraph {x // x ∈ Y}) : ℝ := by
  classical
  exact ∑ e ∈ treeEdges Y T, referenceUV_steinerEdgeCost Y e

/-- Admissible spanning-tree lengths of the finite extensions. -/
def referenceUV_steinerCosts {G : Type*} [PseudoMetricSpace G] (X : Finset G) : Set ℝ :=
  {r | ∃ (Y : Finset G) (_ : X ⊆ Y) (T : SimpleGraph {x // x ∈ Y}),
    T.IsTree ∧ r = referenceUV_steinerTreeCost Y T}

/-- The monotone length on the given finite position set. -/
@[expose] noncomputable def referenceUV_steinerLength {G : Type*} [PseudoMetricSpace G] (X : Finset G) : ℝ :=
  sInf (referenceUV_steinerCosts X)

private theorem steinerEdge_nonneg {G : Type*} [PseudoMetricSpace G]
    (Y : Finset G) (e : Sym2 {x // x ∈ Y}) :
    0 ≤ referenceUV_steinerEdgeCost Y e := by
  induction e using Sym2.inductionOn
  exact Real.sqrt_nonneg _

private theorem steinerCosts_bddBelow {G : Type*} [PseudoMetricSpace G] (X : Finset G) :
    BddBelow (referenceUV_steinerCosts X) := by
  classical
  refine ⟨0, ?_⟩
  rintro r ⟨Y, _, T, _, rfl⟩
  exact Finset.sum_nonneg fun e _ => steinerEdge_nonneg Y e

private theorem steinerCosts_nonempty {G : Type*} [PseudoMetricSpace G]
    (X : Finset G) (hX : X.Nonempty) : (referenceUV_steinerCosts X).Nonempty := by
  classical
  letI : Nonempty {x // x ∈ X} := ⟨⟨hX.choose, hX.choose_spec⟩⟩
  obtain ⟨T, _, hT⟩ := (SimpleGraph.connected_top (V := {x // x ∈ X})).exists_isTree_le
  exact ⟨_, X, Finset.Subset.refl X, T, hT, rfl⟩

/-- Extending the observed position set increases the monotone tree length. -/
theorem referenceUV_steinerLength_mono {G : Type*} [PseudoMetricSpace G]
    {X Y : Finset G} (hY : Y.Nonempty) (h : X ⊆ Y) :
    referenceUV_steinerLength X ≤ referenceUV_steinerLength Y := by
  apply le_csInf (steinerCosts_nonempty Y hY)
  rintro _ ⟨Z, hZ, T, hT, rfl⟩
  exact csInf_le (steinerCosts_bddBelow X) ⟨Z, h.trans hZ, T, hT, rfl⟩

private theorem steinerTreeCost_mono {G : Type*} [PseudoMetricSpace G]
    (Y : Finset G) {T U : SimpleGraph {x // x ∈ Y}} (h : T ≤ U) :
    referenceUV_steinerTreeCost Y T ≤ referenceUV_steinerTreeCost Y U := by
  classical
  unfold referenceUV_steinerTreeCost
  have hin : treeEdges Y T ⊆ treeEdges Y U := by
    rw [← Finset.coe_subset, coe_treeEdges, coe_treeEdges]
    exact SimpleGraph.edgeSet_mono h
  exact Finset.sum_le_sum_of_subset_of_nonneg hin fun e _ _ => steinerEdge_nonneg Y e

private theorem steinerTreeCost_sup_le {G : Type*} [PseudoMetricSpace G]
    (Y : Finset G) (T U : SimpleGraph {x // x ∈ Y}) :
    referenceUV_steinerTreeCost Y (T ⊔ U) ≤
      referenceUV_steinerTreeCost Y T + referenceUV_steinerTreeCost Y U := by
  classical
  unfold referenceUV_steinerTreeCost
  have hE : treeEdges Y (T ⊔ U) = treeEdges Y T ∪ treeEdges Y U := by
    apply Finset.coe_injective
    rw [coe_treeEdges, Finset.coe_union, coe_treeEdges, coe_treeEdges, SimpleGraph.edgeSet_sup]
  rw [hE]
  have hnon : 0 ≤ ∑ e ∈ treeEdges Y T ∩ treeEdges Y U, referenceUV_steinerEdgeCost Y e :=
    Finset.sum_nonneg fun e _ => steinerEdge_nonneg Y e
  exact (le_add_of_nonneg_right hnon).trans_eq Finset.sum_union_inter

private theorem steinerTreeCost_embedding {G : Type*} [PseudoMetricSpace G]
    (X Y : Finset G) (h : X ⊆ Y) (T : SimpleGraph {x // x ∈ X}) :
    referenceUV_steinerTreeCost Y (T.map (inclusion h)) =
      referenceUV_steinerTreeCost X T := by
  classical
  unfold referenceUV_steinerTreeCost
  have hE : treeEdges Y (T.map (inclusion h)) =
      (treeEdges X T).map ((inclusion h).sym2Map) := by
    apply Finset.coe_injective
    rw [coe_treeEdges, Finset.coe_map, coe_treeEdges, SimpleGraph.edgeSet_map]
  rw [hE, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro e _
  induction e using Sym2.inductionOn
  rfl

private theorem steinerTreeCost_edge_le {G : Type*} [PseudoMetricSpace G]
    (Y : Finset G) (a b : {x // x ∈ Y}) :
    referenceUV_steinerTreeCost Y (SimpleGraph.edge a b) ≤ Real.sqrt (dist a.val b.val) := by
  classical
  unfold referenceUV_steinerTreeCost
  have hs : treeEdges Y (SimpleGraph.edge a b) ⊆ {s(a,b)} := by
    rw [← Finset.coe_subset, coe_treeEdges, Finset.coe_singleton]
    exact SimpleGraph.edgeSet_edge_subset
  simpa [referenceUV_steinerEdgeCost] using
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun e _ _ => steinerEdge_nonneg Y e)

private theorem steinerTreeCost_glue {G : Type*} [PseudoMetricSpace G] [DecidableEq G]
    (X Y : Finset G) (a : {x // x ∈ X}) (b : {x // x ∈ Y})
    (T : SimpleGraph {x // x ∈ X}) (U : SimpleGraph {x // x ∈ Y})
    (hT : T.IsTree) (hU : U.IsTree) :
    ∃ V : SimpleGraph {x // x ∈ X ∪ Y}, V.IsTree ∧
      referenceUV_steinerTreeCost (X ∪ Y) V ≤
        referenceUV_steinerTreeCost X T + referenceUV_steinerTreeCost Y U +
          Real.sqrt (dist a.val b.val) := by
  classical
  let Z := X ∪ Y
  let l : {x // x ∈ X} ↪ {x // x ∈ Z} := inclusion Finset.subset_union_left
  let r : {x // x ∈ Y} ↪ {x // x ∈ Z} := inclusion Finset.subset_union_right
  let K := (T.map l ⊔ U.map r) ⊔ SimpleGraph.edge (l a) (r b)
  have hTle : T.map l ≤ K := le_trans le_sup_left le_sup_left
  have hUle : U.map r ≤ K := le_trans le_sup_right le_sup_left
  have hjoin : K.Reachable (l a) (r b) := by
    by_cases h : l a = r b
    · rw [h]
    · apply SimpleGraph.Adj.reachable
      exact (show SimpleGraph.edge (l a) (r b) ≤ K from le_sup_right)
        ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩, h⟩)
  have hK : K.Connected := by
    letI : Nonempty {x // x ∈ Z} := ⟨l a⟩
    constructor
    intro u v
    have hto (s : {x // x ∈ Z}) : K.Reachable (l a) s := by
      rcases Finset.mem_union.mp s.property with hx | hy
      · have e : l ⟨s.val,hx⟩ = s := Subtype.ext rfl
        rw [← e]
        exact ((hT.connected.preconnected a ⟨s.val,hx⟩).map
          (SimpleGraph.Embedding.map l T).toHom).mono hTle
      · have e : r ⟨s.val,hy⟩ = s := Subtype.ext rfl
        rw [← e]
        exact hjoin.trans (((hU.connected.preconnected b ⟨s.val,hy⟩).map
          (SimpleGraph.Embedding.map r U).toHom).mono hUle)
    exact (hto u).symm.trans (hto v)
  obtain ⟨V,hV,hVT⟩ := hK.exists_isTree_le
  refine ⟨V,hVT, (steinerTreeCost_mono Z hV).trans ?_⟩
  apply (steinerTreeCost_sup_le Z _ _).trans
  refine add_le_add ?_ (steinerTreeCost_edge_le Z _ _)
  apply (steinerTreeCost_sup_le Z _ _).trans_eq
  exact congrArg₂ (· + ·)
    (steinerTreeCost_embedding X Z Finset.subset_union_left T)
    (steinerTreeCost_embedding Y Z Finset.subset_union_right U)

/-- Joining two extensions by one edge proves the tree-length
subadditivity with the exact cost of that edge. -/
theorem referenceUV_steinerLength_union_le {G : Type*} [PseudoMetricSpace G] [DecidableEq G]
    (X Y : Finset G) {a b : G} (ha : a ∈ X) (hb : b ∈ Y) :
    referenceUV_steinerLength (X ∪ Y) ≤
      referenceUV_steinerLength X + referenceUV_steinerLength Y + Real.sqrt (dist a b) := by
  classical
  by_contra! h
  let ε := (referenceUV_steinerLength (X ∪ Y) -
    (referenceUV_steinerLength X + referenceUV_steinerLength Y + Real.sqrt (dist a b))) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨x, ⟨X', hX', T, hT, rfl⟩, hx⟩ :=
    exists_lt_of_csInf_lt (steinerCosts_nonempty X ⟨a,ha⟩)
      (show referenceUV_steinerLength X < referenceUV_steinerLength X + ε from lt_add_of_pos_right _ hε)
  obtain ⟨y, ⟨Y', hY', U, hU, rfl⟩, hy⟩ :=
    exists_lt_of_csInf_lt (steinerCosts_nonempty Y ⟨b,hb⟩)
      (show referenceUV_steinerLength Y < referenceUV_steinerLength Y + ε from lt_add_of_pos_right _ hε)
  obtain ⟨V,hV,hcost⟩ := steinerTreeCost_glue X' Y' ⟨a,hX' ha⟩ ⟨b,hY' hb⟩ T U hT hU
  have hV' : referenceUV_steinerLength (X ∪ Y) ≤ referenceUV_steinerTreeCost (X' ∪ Y') V :=
    csInf_le (steinerCosts_bddBelow _) ⟨_, Finset.union_subset_union hX' hY', V, hV, rfl⟩
  change referenceUV_steinerTreeCost X' T < referenceUV_steinerLength X + ε at hx
  change referenceUV_steinerTreeCost Y' U < referenceUV_steinerLength Y + ε at hy
  change _ ≤ _ + _ + Real.sqrt (dist a b) at hcost
  dsimp [ε] at hx hy
  linarith

/-- The finite-extension tree length is nonnegative. -/
theorem referenceUV_steinerLength_nonneg {G : Type*} [PseudoMetricSpace G]
    (X : Finset G) (hX : X.Nonempty) : 0 ≤ referenceUV_steinerLength X := by
  apply le_csInf (steinerCosts_nonempty X hX)
  rintro _ ⟨Y, _, T, _, rfl⟩
  exact Finset.sum_nonneg fun e _ => steinerEdge_nonneg Y e

/-- The actual spatial weight for a finite position set. -/
@[expose] noncomputable def referenceUV_steinerWeight {G : Type*} [PseudoMetricSpace G]
    (κ : ℝ) (X : Finset G) : ℝ :=
  (1 + Metric.diam (X : Set G))^2 * Real.exp (2*κ*referenceUV_steinerLength X)

/-- The edge weight used to join two coefficient kernels. -/
@[expose] noncomputable def referenceUV_steinerEdgeWeight {G : Type*} [PseudoMetricSpace G]
    (κ : ℝ) (a b : G) : ℝ :=
  (1 + dist a b)^2 * Real.exp (2*κ*Real.sqrt (dist a b))

/-- The spatial weight decreases on dropping retained positions. -/
theorem referenceUV_steinerWeight_mono {G : Type*} [PseudoMetricSpace G]
    (κ : ℝ) (hκ : 0 ≤ κ) {X Y : Finset G} (hY : Y.Nonempty) (h : X ⊆ Y) :
    referenceUV_steinerWeight κ X ≤ referenceUV_steinerWeight κ Y := by
  have hd := Metric.diam_mono (show (X : Set G) ⊆ (Y : Set G) from h)
    Y.finite_toSet.isBounded
  have hℓ := referenceUV_steinerLength_mono hY h
  unfold referenceUV_steinerWeight
  gcongr

/-- The full weight satisfies (2.1) for one edge joining the two
clusters. This includes the two spatial moments. -/
theorem referenceUV_steinerWeight_union_le {G : Type*} [PseudoMetricSpace G] [DecidableEq G]
    (κ : ℝ) (hκ : 0 ≤ κ) (X Y : Finset G) {a b : G} (ha : a ∈ X) (hb : b ∈ Y) :
    referenceUV_steinerWeight κ (X ∪ Y) ≤ referenceUV_steinerWeight κ X *
      referenceUV_steinerWeight κ Y * referenceUV_steinerEdgeWeight κ a b := by
  have hd : Metric.diam ((X ∪ Y : Finset G) : Set G) ≤
      Metric.diam (X : Set G) + dist a b + Metric.diam (Y : Set G) := by
    rw [Finset.coe_union]
    exact Metric.diam_union ha hb
  have hpoly : 1 + Metric.diam ((X ∪ Y : Finset G) : Set G) ≤
      (1 + Metric.diam (X : Set G)) * (1 + Metric.diam (Y : Set G)) * (1 + dist a b) := by
    calc
      _ ≤ 1 + Metric.diam (X : Set G) + dist a b + Metric.diam (Y : Set G) := by linarith
      _ ≤ _ := by
        have hx : 0 ≤ Metric.diam (X : Set G) := Metric.diam_nonneg
        have hy : 0 ≤ Metric.diam (Y : Set G) := Metric.diam_nonneg
        have hz : 0 ≤ dist a b := dist_nonneg
        nlinarith [mul_nonneg hx hy, mul_nonneg hx hz, mul_nonneg hy hz,
          mul_nonneg (mul_nonneg hx hy) hz]
  have hℓ := referenceUV_steinerLength_union_le X Y ha hb
  have hexp : Real.exp (2*κ*referenceUV_steinerLength (X ∪ Y)) ≤
      Real.exp (2*κ*referenceUV_steinerLength X) *
        Real.exp (2*κ*referenceUV_steinerLength Y) * Real.exp (2*κ*Real.sqrt (dist a b)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ (2*κ)*(referenceUV_steinerLength X + referenceUV_steinerLength Y +
            Real.sqrt (dist a b)) := mul_le_mul_of_nonneg_left hℓ (by positivity)
      _ = _ := by ring
  unfold referenceUV_steinerWeight referenceUV_steinerEdgeWeight
  calc
    _ ≤ ((1 + Metric.diam (X : Set G)) * (1 + Metric.diam (Y : Set G)) *
          (1 + dist a b))^2 *
        (Real.exp (2*κ*referenceUV_steinerLength X) *
          Real.exp (2*κ*referenceUV_steinerLength Y) * Real.exp (2*κ*Real.sqrt (dist a b))) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hpoly _) hexp (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

/-- Along a rooted sequence of coefficient clusters, the retained
positions cost one weight per cluster and one weight per tree edge. -/
theorem referenceUV_steinerWeight_tree {G : Type*} [PseudoMetricSpace G] [DecidableEq G]
    (κ : ℝ) (hκ : 0 ≤ κ) {n : ℕ}
    (X : Fin (n+1) → Finset G)
    (p : Fin n → Fin (n+1)) (hp : ∀ i, (p i).val ≤ i.val)
    (a b : Fin n → G) (ha : ∀ i, a i ∈ X (p i)) (hb : ∀ i, b i ∈ X i.succ) :
    referenceUV_steinerWeight κ (Finset.univ.biUnion X) ≤
      (∏ i, referenceUV_steinerWeight κ (X i)) *
        ∏ i, referenceUV_steinerEdgeWeight κ (a i) (b i) := by
  classical
  induction n with
  | zero =>
    simp
  | succ n ih =>
    let l := Fin.last n
    let Z := Finset.univ.biUnion (X ∘ Fin.castSucc : Fin (n+1) → Finset G)
    let p' (i : Fin n) : Fin (n+1) := (p i.castSucc).castLT (by have h := hp i.castSucc; omega)
    let u : Fin (n+1) := (p l).castLT (Nat.lt_succ_of_le (show (p l).val ≤ n from hp l))
    have hu : u.castSucc = p l := by ext; rfl
    have hl : l.succ = Fin.last (n+1) := rfl
    have hZ : Finset.univ.biUnion X = Z ∪ X (Fin.last (n+1)) := by
      ext x
      simp only [Z, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, Function.comp_apply]
      constructor
      · rintro ⟨i, hi⟩
        cases i using Fin.lastCases with
        | last => exact Or.inr hi
        | cast i => exact Or.inl ⟨i,hi⟩
      · rintro (⟨i,hi⟩ | hi)
        · exact ⟨i.castSucc,hi⟩
        · exact ⟨Fin.last (n+1),hi⟩
    have hza : a l ∈ Z := Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, by simpa [hu] using ha l⟩
    have hzb : b l ∈ X (Fin.last (n+1)) := by simpa only [← hl] using hb l
    have hprev := ih (X ∘ Fin.castSucc) p' (fun i => hp i.castSucc)
      (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) (fun i => ha i.castSucc) (fun i => hb i.castSucc)
    rw [hZ, Fin.prod_univ_castSucc (fun i : Fin (n+2) => referenceUV_steinerWeight κ (X i)),
      Fin.prod_univ_castSucc (fun i : Fin (n+1) => referenceUV_steinerEdgeWeight κ (a i) (b i))]
    refine (referenceUV_steinerWeight_union_le κ hκ Z _ hza hzb).trans ?_
    have hW : 0 ≤ referenceUV_steinerWeight κ (X (Fin.last (n+1))) := by
      unfold referenceUV_steinerWeight
      positivity
    have hE : 0 ≤ referenceUV_steinerEdgeWeight κ (a l) (b l) := by
      unfold referenceUV_steinerEdgeWeight
      positivity
    calc
      _ ≤ ((∏ i : Fin (n+1), referenceUV_steinerWeight κ (X i.castSucc)) *
            ∏ i : Fin n, referenceUV_steinerEdgeWeight κ (a i.castSucc) (b i.castSucc)) *
          referenceUV_steinerWeight κ (X (Fin.last (n+1))) *
            referenceUV_steinerEdgeWeight κ (a l) (b l) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprev hW) hE
      _ = _ := by dsimp [l]; ring

/-- A single observed point has zero tree length. -/
theorem referenceUV_steinerLength_singleton {G : Type*} [PseudoMetricSpace G] [DecidableEq G] (a : G) :
    referenceUV_steinerLength ({a} : Finset G) = 0 := by
  let S : Finset G := {a}
  have hS : S.Nonempty := ⟨a, by simp [S]⟩
  apply le_antisymm _ (referenceUV_steinerLength_nonneg S hS)
  haveI : Nonempty {x // x ∈ S} := ⟨⟨a, by simp [S]⟩⟩
  haveI : Subsingleton {x // x ∈ S} := ⟨fun x y => Subtype.ext
    ((Finset.mem_singleton.mp x.property).trans (Finset.mem_singleton.mp y.property).symm)⟩
  let T : SimpleGraph {x // x ∈ S} := ⊥
  have ht : T.IsTree := SimpleGraph.IsTree.of_subsingleton
  have hz : referenceUV_steinerTreeCost S T = 0 := by
    unfold referenceUV_steinerTreeCost
    have he : treeEdges S T = ∅ := by
      apply Finset.coe_injective
      rw [coe_treeEdges]
      simp [T]
    simp [he]
  unfold referenceUV_steinerLength
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨Y, _, U, _, rfl⟩
    unfold referenceUV_steinerTreeCost
    exact Finset.sum_nonneg fun e _ => by
      induction e using Sym2.inductionOn
      exact Real.sqrt_nonneg _
  · exact ⟨S, Finset.Subset.refl S, T, ht, hz.symm⟩

private theorem steinerCosts_map_subset {G H : Type*} [PseudoMetricSpace G] [PseudoMetricSpace H]
    (e : G ≃ H) (he : Isometry e) (X : Finset G) :
    referenceUV_steinerCosts X ⊆ referenceUV_steinerCosts (X.map e.toEmbedding) := by
  classical
  rintro _ ⟨Y,hY,T,hT,rfl⟩
  let f := Y.equivMap e.toEmbedding
  let Y' := Y.map e.toEmbedding
  let U := T.map f.toEmbedding
  refine ⟨Y', Finset.map_subset_map.mpr hY, U, (SimpleGraph.Iso.map f T).isTree_iff.mp hT, ?_⟩
  have hE : treeEdges Y' U = (treeEdges Y T).map (f.toEmbedding.sym2Map) := by
    apply Finset.coe_injective
    rw [coe_treeEdges, Finset.coe_map, coe_treeEdges]
    exact SimpleGraph.edgeSet_map _ _
  unfold referenceUV_steinerTreeCost
  rw [hE, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro z _
  induction z using Sym2.inductionOn
  exact congrArg Real.sqrt (he.dist_eq _ _).symm

/-- An isometric bijection transports every admissible finite extension,
so it preserves the monotone tree length. -/
theorem referenceUV_steinerLength_map {G H : Type*} [PseudoMetricSpace G] [PseudoMetricSpace H]
    (e : G ≃ H) (he : Isometry e) (X : Finset G) :
    referenceUV_steinerLength (X.map e.toEmbedding) = referenceUV_steinerLength X := by
  unfold referenceUV_steinerLength
  congr 1
  refine (steinerCosts_map_subset e he X).antisymm' ?_
  have he' : Isometry e.symm := by
    refine Isometry.of_dist_eq fun x y => ?_
    simpa only [Equiv.apply_symm_apply] using (he.dist_eq (e.symm x) (e.symm y)).symm
  have h := steinerCosts_map_subset e.symm he' (X.map e.toEmbedding)
  rwa [Finset.map_map, show e.toEmbedding.trans e.symm.toEmbedding = Function.Embedding.refl G by
    ext x; exact e.symm_apply_apply x, Finset.map_refl] at h

/-- A common translation preserves the diameter and the tree length. -/
theorem referenceUV_steinerWeight_map {G H : Type*} [PseudoMetricSpace G] [PseudoMetricSpace H]
    (e : G ≃ H) (he : Isometry e) (κ : ℝ) (X : Finset G) :
    referenceUV_steinerWeight κ (X.map e.toEmbedding) = referenceUV_steinerWeight κ X := by
  unfold referenceUV_steinerWeight
  rw [referenceUV_steinerLength_map e he, Finset.coe_map]
  exact congrArg (fun d => (1+d)^2 * Real.exp (2*κ*referenceUV_steinerLength X))
    (he.diam_image _)

private theorem steinerWalk_dist_le {G : Type*} [PseudoMetricSpace G]
    (Y : Finset G) {T : SimpleGraph {x // x ∈ Y}} {a b : {x // x ∈ Y}}
    (p : T.Walk a b) :
    Real.sqrt (dist a.val b.val) ≤ (p.edges.map (referenceUV_steinerEdgeCost Y)).sum := by
  induction p with
  | nil => simp
  | @cons a b c e p ih =>
    rw [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons]
    change Real.sqrt (dist a.val c.val) ≤ Real.sqrt (dist a.val b.val) + _
    have h₁ := Real.sq_sqrt (dist_nonneg (x := a.val) (y := b.val))
    have h₂ := Real.sq_sqrt (dist_nonneg (x := b.val) (y := c.val))
    have hsum : Real.sqrt (dist a.val c.val) ≤
        Real.sqrt (dist a.val b.val) + Real.sqrt (dist b.val c.val) := by
      apply (Real.sqrt_le_left (by positivity)).2
      nlinarith [dist_triangle a.val b.val c.val,
        mul_nonneg (Real.sqrt_nonneg (dist a.val b.val)) (Real.sqrt_nonneg (dist b.val c.val))]
    exact hsum.trans (add_le_add_right ih _)

/-- Every extension connecting two observed positions pays at least
the square-root distance between them. -/
theorem referenceUV_sqrt_dist_le_steinerLength {G : Type*} [PseudoMetricSpace G]
    {X : Finset G} {a b : G} (ha : a ∈ X) (hb : b ∈ X) :
    Real.sqrt (dist a b) ≤ referenceUV_steinerLength X := by
  classical
  apply le_csInf (steinerCosts_nonempty X ⟨a, ha⟩)
  rintro _ ⟨Y, hY, T, hT, rfl⟩
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath ⟨a,hY ha⟩ ⟨b,hY hb⟩
  refine (steinerWalk_dist_le Y p).trans ?_
  have he : p.edges.toFinset ⊆ treeEdges Y T := by
    intro e h
    change e ∈ (treeEdges Y T : Set _)
    rw [coe_treeEdges]
    exact p.edges_subset_edgeSet (List.mem_toFinset.mp h)
  rw [← List.sum_toFinset _ hp.isTrail.edges_nodup]
  exact Finset.sum_le_sum_of_subset_of_nonneg he (fun e _ _ => steinerEdge_nonneg Y e)

/-- On a pair of points the Steiner length is exactly the edge cost. -/
theorem referenceUV_steinerLength_pair {G : Type*} [PseudoMetricSpace G] [DecidableEq G] (a b : G) :
    referenceUV_steinerLength ({a,b} : Finset G) = Real.sqrt (dist a b) := by
  have h := referenceUV_steinerLength_union_le ({a} : Finset G) {b}
    (Finset.mem_singleton_self a) (Finset.mem_singleton_self b)
  simp only [referenceUV_steinerLength_singleton, zero_add, Finset.singleton_union] at h
  exact le_antisymm h (referenceUV_sqrt_dist_le_steinerLength (by simp) (by simp))

/-! ### Similarities -/

private theorem steinerCosts_map_le {G H : Type*} [PseudoMetricSpace G] [PseudoMetricSpace H]
    (e : G ≃ H) (c : ℝ) (hc : 0 ≤ c) (he : ∀ x y, dist (e x) (e y) ≤ c * dist x y)
    (X : Finset G) {r : ℝ} (hr : r ∈ referenceUV_steinerCosts X) :
    ∃ r' ∈ referenceUV_steinerCosts (X.map e.toEmbedding), r' ≤ Real.sqrt c * r := by
  classical
  obtain ⟨Y,hY,T,hT,rfl⟩ := hr
  let f := Y.equivMap e.toEmbedding
  let Y' := Y.map e.toEmbedding
  let U := T.map f.toEmbedding
  refine ⟨referenceUV_steinerTreeCost Y' U,
    ⟨Y', Finset.map_subset_map.mpr hY, U, (SimpleGraph.Iso.map f T).isTree_iff.mp hT, rfl⟩, ?_⟩
  have hE : treeEdges Y' U = (treeEdges Y T).map (f.toEmbedding.sym2Map) := by
    apply Finset.coe_injective
    rw [coe_treeEdges, Finset.coe_map, coe_treeEdges]
    exact SimpleGraph.edgeSet_map _ _
  unfold referenceUV_steinerTreeCost
  rw [hE, Finset.sum_map, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  induction z using Sym2.inductionOn with
  | _ x y =>
    change Real.sqrt (dist (e x.val) (e y.val)) ≤ Real.sqrt c * Real.sqrt (dist x.val y.val)
    rw [← Real.sqrt_mul hc]
    exact Real.sqrt_le_sqrt (he _ _)

/-- A bijection that stretches distances by at most `c` stretches the
monotone tree length by at most `√c`. -/
theorem referenceUV_steinerLength_map_le {G H : Type*} [PseudoMetricSpace G]
    [PseudoMetricSpace H] (e : G ≃ H) (c : ℝ) (hc : 0 ≤ c)
    (he : ∀ x y, dist (e x) (e y) ≤ c * dist x y) (X : Finset G) (hX : X.Nonempty) :
    referenceUV_steinerLength (X.map e.toEmbedding) ≤
      Real.sqrt c * referenceUV_steinerLength X := by
  unfold referenceUV_steinerLength
  rw [← smul_eq_mul, ← Real.sInf_smul_of_nonneg (Real.sqrt_nonneg c)]
  apply le_csInf ((steinerCosts_nonempty X hX).smul_set)
  rintro _ ⟨r, hr, rfl⟩
  obtain ⟨r', hr', hle⟩ := steinerCosts_map_le e c hc he X hr
  exact (csInf_le (steinerCosts_bddBelow _) hr').trans hle

/-- The weight of a stretched position set: a stretch by `c ≥ 1` costs
`c²` in the polynomial factor and `√c` in the exponent. -/
theorem referenceUV_steinerWeight_map_le {G H : Type*} [PseudoMetricSpace G]
    [PseudoMetricSpace H] (e : G ≃ H) (c : ℝ) (hc : 1 ≤ c)
    (he : ∀ x y, dist (e x) (e y) ≤ c * dist x y) (κ : ℝ) (hκ : 0 ≤ κ)
    (X : Finset G) (hX : X.Nonempty) :
    referenceUV_steinerWeight κ (X.map e.toEmbedding) ≤
      c ^ 2 * referenceUV_steinerWeight (Real.sqrt c * κ) X := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hd : Metric.diam ((X.map e.toEmbedding : Finset H) : Set H) ≤
      c * Metric.diam (X : Set G) := by
    rw [Finset.coe_map]
    apply Metric.diam_le_of_forall_dist_le (mul_nonneg hc0 Metric.diam_nonneg)
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (he x y).trans (mul_le_mul_of_nonneg_left
      (Metric.dist_le_diam_of_mem X.finite_toSet.isBounded hx hy) hc0)
  have hl := referenceUV_steinerLength_map_le e c hc0 he X hX
  have hd0 := Metric.diam_nonneg (s := ((X.map e.toEmbedding : Finset H) : Set H))
  unfold referenceUV_steinerWeight
  have hpoly : (1 + Metric.diam ((X.map e.toEmbedding : Finset H) : Set H)) ^ 2 ≤
      c ^ 2 * (1 + Metric.diam (X : Set G)) ^ 2 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [Metric.diam_nonneg (s := (X : Set G))]
  have hexp : Real.exp (2 * κ * referenceUV_steinerLength (X.map e.toEmbedding)) ≤
      Real.exp (2 * (Real.sqrt c * κ) * referenceUV_steinerLength X) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 2 * κ)
    linarith
  calc _ ≤ c ^ 2 * (1 + Metric.diam (X : Set G)) ^ 2 *
        Real.exp (2 * (Real.sqrt c * κ) * referenceUV_steinerLength X) :=
        mul_le_mul hpoly hexp (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

end TiltedIsing.Impl.RG
