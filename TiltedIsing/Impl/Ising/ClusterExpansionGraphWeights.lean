-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ClusterExpansionInterface

/-!
# Graph weights in the finite polymer expansion

Unordered edges allow restriction to vertex components and relabeling of their vertices.
The bridge to the sealed coefficient uses the unique increasing representative of each edge.
-/

@[expose] public section

noncomputable section

namespace TiltedIsing.Impl.ClusterExpansion

open RGExternalDraft
open scoped BigOperators Classical

variable {P V W : Type}

/-- The edge activity in the all-graph expansion. -/
def polymerEdgeActivity {I : PolymerRel P} (hI : HardCore I) : Sym2 P → ℂ := by
  classical
  exact Sym2.lift ⟨fun x y => if I x y then -1 else 0,
    fun x y => by dsimp only; rw [show I x y ↔ I y x from ⟨hI.2 x y, hI.2 y x⟩]⟩

@[simp]
theorem polymerEdgeActivity_mk {I : PolymerRel P} (hI : HardCore I) (x y : P) :
    polymerEdgeActivity hI s(x, y) = if I x y then -1 else 0 := by
  classical
  rfl

/-- Product of the activities of the edges appearing in the graph. -/
def polymerGraphActivity [Fintype V] {I : PolymerRel P} (hI : HardCore I)
    (x : V → P) (G : SimpleGraph V) : ℂ := by
  classical
  exact ∏ e : G.edgeSet, polymerEdgeActivity hI (Sym2.map x e.val)

theorem polymerGraphActivity_eq_prod_edgeFinset [Fintype V] {I : PolymerRel P}
    (hI : HardCore I) (x : V → P) (G : SimpleGraph V) :
    polymerGraphActivity hI x G = ∏ e ∈ G.edgeFinset, polymerEdgeActivity hI (Sym2.map x e) := by
  classical
  exact (Finset.prod_subtype G.edgeFinset (fun _ => SimpleGraph.mem_edgeFinset)
    (fun e => polymerEdgeActivity hI (Sym2.map x e))).symm

theorem polymerGraphActivity_iso [Fintype V] [Fintype W] {I : PolymerRel P}
    (hI : HardCore I) (x : W → P) {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    polymerGraphActivity hI (x ∘ e) G = polymerGraphActivity hI x H := by
  classical
  unfold polymerGraphActivity
  apply Fintype.prod_equiv e.mapEdgeSet
  intro d
  rw [SimpleGraph.Iso.mapEdgeSet_apply, SimpleGraph.Hom.mapEdgeSet, ← Sym2.map_map]
  rfl

theorem polymerGraphActivity_sum [Fintype V] [Fintype W] {I : PolymerRel P}
    (hI : HardCore I) (x : V ⊕ W → P) (G : SimpleGraph V) (H : SimpleGraph W) :
    polymerGraphActivity hI x (G ⊕g H) =
      polymerGraphActivity hI (x ∘ Sum.inl) G * polymerGraphActivity hI (x ∘ Sum.inr) H := by
  classical
  unfold polymerGraphActivity
  let f : G.edgeSet ⊕ H.edgeSet → ℂ := Sum.elim
    (fun e => polymerEdgeActivity hI (Sym2.map (x ∘ Sum.inl) e.val))
    (fun e => polymerEdgeActivity hI (Sym2.map (x ∘ Sum.inr) e.val))
  have hprod : (∏ e, f e) =
      (∏ e : G.edgeSet, polymerEdgeActivity hI (Sym2.map (x ∘ Sum.inl) e.val)) *
        ∏ e : H.edgeSet, polymerEdgeActivity hI (Sym2.map (x ∘ Sum.inr) e.val) :=
    Fintype.prod_sum_type f
  rw [← hprod]
  apply Fintype.prod_equiv (SimpleGraph.edgeSetSumEquiv (G := G) (H := H))
  rintro ⟨⟨a | a, b | b⟩, hab⟩
  · rfl
  · exact (SimpleGraph.not_adj_sum_inl_inr (G := G) (H := H) a b hab).elim
  · exact (SimpleGraph.not_adj_sum_inl_inr (G := G) (H := H) b a ((G ⊕g H).adj_symm hab)).elim
  · rfl

private theorem graphAdjacent_comm {n : ℕ} (E : FiniteGraph n) (i j : Fin (n + 1)) :
    graphAdjacent E i j ↔ graphAdjacent E j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [graphAdjacent, h, h.not_gt]
  · simp [graphAdjacent]
  · simp [graphAdjacent, h, h.not_gt]

private def toSimpleGraph {n : ℕ} (E : FiniteGraph n) : SimpleGraph (Fin (n + 1)) where
  Adj := graphAdjacent E
  symm := ⟨fun i j => (graphAdjacent_comm E i j).mp⟩
  loopless := ⟨fun i => by simp [graphAdjacent]⟩

private theorem toSimpleGraph_adj_of_lt {n : ℕ} (E : FiniteGraph n) {i j : Fin (n + 1)}
    (h : i < j) : (toSimpleGraph E).Adj i j ↔ ⟨(i, j), h⟩ ∈ E := by
  simp [toSimpleGraph, graphAdjacent, h]

private def fromSimpleGraph {n : ℕ} (G : SimpleGraph (Fin (n + 1))) : FiniteGraph n := by
  classical
  exact Finset.univ.filter fun e : FiniteGraphEdge n => G.Adj e.val.1 e.val.2

private def frozenGraphEquiv (n : ℕ) : FiniteGraph n ≃ SimpleGraph (Fin (n + 1)) where
  toFun := toSimpleGraph
  invFun := fromSimpleGraph
  left_inv E := by
    ext ⟨⟨i, j⟩, hij⟩
    simp [fromSimpleGraph, toSimpleGraph_adj_of_lt E hij]
  right_inv G := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [toSimpleGraph_adj_of_lt _ h, fromSimpleGraph]
    · exact ⟨fun h => ((toSimpleGraph (fromSimpleGraph G)).loopless.irrefl i h).elim,
        fun h => (G.loopless.irrefl i h).elim⟩
    · rw [← (toSimpleGraph (fromSimpleGraph G)).adj_comm, ← G.adj_comm]
      simp [toSimpleGraph_adj_of_lt _ h, fromSimpleGraph]

private def canonicalEdgeEquiv {n : ℕ} (E : FiniteGraph n) : ↥E ≃ (toSimpleGraph E).edgeSet :=
  Equiv.ofBijective
    (fun e => ⟨s(e.val.val.1, e.val.val.2),
      (SimpleGraph.mem_edgeSet _).mpr ((toSimpleGraph_adj_of_lt E e.val.property).mpr e.property)⟩)
    (by
      constructor
      · rintro ⟨⟨⟨i, j⟩, hij⟩, hi⟩ ⟨⟨⟨k, l⟩, hkl⟩, hk⟩ h
        rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact (hij.not_gt hkl).elim
      · rintro ⟨⟨i, j⟩, h⟩
        have hadj := (SimpleGraph.mem_edgeSet _).mp h
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact ⟨⟨⟨(i, j), hij⟩, (toSimpleGraph_adj_of_lt E hij).mp hadj⟩, rfl⟩
        · exact (((toSimpleGraph E).loopless.irrefl i) hadj).elim
        · exact ⟨⟨⟨(j, i), hji⟩,
            (toSimpleGraph_adj_of_lt E hji).mp ((toSimpleGraph E).adj_symm hadj)⟩,
            Subtype.ext Sym2.eq_swap⟩)

private theorem graphWeight_eq_polymerGraphActivity {n : ℕ} {I : PolymerRel P}
    (hI : HardCore I) (x : Fin (n + 1) → P) (E : FiniteGraph n) :
    graphWeight I x E = polymerGraphActivity hI x (toSimpleGraph E) := by
  classical
  let f : Fin (n + 1) × Fin (n + 1) → ℂ :=
    fun p => polymerEdgeActivity hI s(x p.1, x p.2)
  have hinj : Function.Injective (fun e : ↥E => e.val.val) :=
    Subtype.val_injective.comp Subtype.val_injective
  let pairs : Finset (Fin (n + 1) × Fin (n + 1)) :=
    Finset.univ.map ⟨fun e : ↥E => e.val.val, hinj⟩
  have hpairs (p : Fin (n + 1) × Fin (n + 1)) :
      p ∈ pairs ↔ ∃ h : p.1 < p.2, (⟨p, h⟩ : FiniteGraphEdge n) ∈ E := by
    simp only [pairs, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨⟨q, hq⟩, hm⟩, rfl⟩
      exact ⟨hq, hm⟩
    · rintro ⟨h, hm⟩
      exact ⟨⟨⟨p, h⟩, hm⟩, rfl⟩
  calc
    graphWeight I x E =
        ∏ p : Fin (n + 1) × Fin (n + 1), if p ∈ pairs then f p else 1 := by
      unfold graphWeight
      rw [← Finset.prod_product']
      apply Finset.prod_congr rfl
      rintro ⟨i, j⟩ _
      by_cases h : i < j
      · simp [hpairs, h, f]
      · simp [hpairs, h]
    _ = ∏ e : ↥E, f e.val.val := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Finset.prod_map _ _ _
    _ = polymerGraphActivity hI x (toSimpleGraph E) := by
      unfold polymerGraphActivity
      apply Fintype.prod_equiv (canonicalEdgeEquiv E)
      intro e
      rfl

/-- The sealed Ursell coefficient written as a sum over preconnected simple graphs. -/
theorem ursellCoefficient_eq_sum_polymerGraphActivity {n : ℕ} {I : PolymerRel P}
    (hI : HardCore I) (x : Fin (n + 1) → P) :
    ursellCoefficient I x =
      ∑ G : SimpleGraph (Fin (n + 1)),
        if G.Preconnected then polymerGraphActivity hI x G else 0 := by
  classical
  unfold ursellCoefficient
  apply Fintype.sum_equiv (frozenGraphEquiv n)
  intro E
  have hc : graphConnected E ↔ (toSimpleGraph E).Preconnected := by
    simp only [graphConnected, SimpleGraph.Preconnected, SimpleGraph.reachable_eq_reflTransGen,
      toSimpleGraph]
  change (if graphConnected E then graphWeight I x E else 0) =
    if (toSimpleGraph E).Preconnected then polymerGraphActivity hI x (toSimpleGraph E) else 0
  rw [graphWeight_eq_polymerGraphActivity hI x E]
  by_cases hh : graphConnected E
  · rw [ite_eq_left hh, ite_eq_left (hc.mp hh)]
  · rw [ite_eq_right hh, ite_eq_right (hh ∘ hc.mpr)]


/-- A tuple is separated when all distinct slots hold mutually compatible polymers. -/
def SeparatedLabels (I : PolymerRel P) (x : V → P) : Prop :=
  ∀ a b, a ≠ b → ¬ I (x a) (x b)

/-- Summing the two possibilities for each edge enforces separation of the labels. -/
theorem sum_polymerGraphActivity [Fintype V] [DecidableEq V] {I : PolymerRel P}
    (hI : HardCore I) (x : V → P) :
    (∑ G : SimpleGraph V, polymerGraphActivity hI x G) =
      if SeparatedLabels I x then 1 else 0 := by
  classical
  let edges := (⊤ : SimpleGraph V).edgeFinset
  let f : Sym2 V → ℂ := fun e => polymerEdgeActivity hI (Sym2.map x e)
  have hsum : (∑ G : SimpleGraph V, polymerGraphActivity hI x G) =
      ∑ s ∈ edges.powerset, ∏ e ∈ s, f e := by
    apply Finset.sum_bij (fun (G : SimpleGraph V) _ => G.edgeFinset)
    · intro G hG
      exact Finset.mem_powerset.mpr (SimpleGraph.edgeFinset_mono le_top)
    · intro G hG H hH heq
      exact SimpleGraph.edgeFinset_inj.mp heq
    · intro s hs
      refine ⟨SimpleGraph.fromEdgeSet (s : Set (Sym2 V)), Finset.mem_univ _, ?_⟩
      have hsub := Finset.mem_powerset.mp hs
      ext e
      have hm (G : SimpleGraph V) : e ∈ G.edgeFinset ↔ e ∈ G.edgeSet :=
        SimpleGraph.mem_edgeFinset
      refine (hm _).trans ?_
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      exact ⟨fun h => h.1, fun h => ⟨h,
        SimpleGraph.not_isDiag_of_mem_edgeFinset (hsub h)⟩⟩
    · intro G hG
      exact polymerGraphActivity_eq_prod_edgeFinset hI x G
  rw [hsum, ← Finset.prod_one_add]
  by_cases h : SeparatedLabels I x
  · rw [ite_eq_left h]
    apply Finset.prod_eq_one
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      have hab : a ≠ b := (SimpleGraph.mem_edgeSet _).mp (SimpleGraph.mem_edgeFinset.mp he)
      simp [f, h a b hab]
  · rw [ite_eq_right h]
    have hbad : ∃ a b, a ≠ b ∧ I (x a) (x b) := by
      simpa only [SeparatedLabels, not_forall, not_not, exists_prop] using h
    obtain ⟨a, b, hab, hi⟩ := hbad
    apply Finset.prod_eq_zero (i := s(a, b))
    · exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr hab)
    · simp [f, hi]

end TiltedIsing.Impl.ClusterExpansion
