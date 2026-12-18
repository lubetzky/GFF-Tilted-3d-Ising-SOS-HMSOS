-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesHistoryCoverage
import Mathlib.Tactic

/-! # Joining marked supports along a correction history -/

public section

namespace TiltedIsing.Impl.RG.P188

open Classical
open scoped BigOperators

/-- Join the actual minimum trees of the input supports by the selected
contraction edges. The output support can omit the contracted fields
and can contain a root that occurs only in a source mark. -/
theorem anchoredTreeLength_le_joinedSupports
    {V : Type*} [Fintype V] [Nonempty V] (S : V → Finset FieldOccurrence)
    (hS : ∀ v, (S v).Nonempty)
    (T : SimpleGraph V) (hT : T.Connected)
    (G : SimpleGraph (Σ v, {x // x ∈ S v}))
    (hG : ∀ i j, T.Adj i j → ∃ x : {x // x ∈ S i}, ∃ y : {y // y ∈ S j},
      G.Adj ⟨i, x⟩ ⟨j, y⟩)
    (U : Finset FieldOccurrence) (hU : U.Nonempty)
    (hcover : U ⊆ Finset.univ.biUnion S) :
    anchoredTreeLength U ≤ 2 *
      ((∑ v, anchoredTreeLength (S v)) +
        ∑ e ∈ G.edgeFinset, firstTreeMappedEdgeCost (fun z => z.2.val) e) := by
  classical
  let A := Σ v, {x // x ∈ S v}
  let i (v : V) : {x // x ∈ S v} ↪ A := Function.Embedding.sigmaMk (β := fun v => {x : FieldOccurrence // x ∈ S v}) v
  let f : A → FieldOccurrence := fun z => z.2.val
  haveI : Nonempty A := by
    obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨x, hx⟩ := hS v
    exact ⟨⟨v, x, hx⟩⟩
  choose B hB hcost _ using fun v => anchoredTreeLength_attains_minimum (S v) (hS v)
  let C (v : V) : SimpleGraph A := (B v).map (i v)
  let H : SimpleGraph A := ⨆ v, C v
  have hinternal (x y : A) (h : x.1 = y.1) : H.Reachable x y := by
    rcases x with ⟨v, x⟩
    rcases y with ⟨w, y⟩
    change v = w at h
    subst w
    let ϕ : B v →g H :=
      { toFun := i v
        map_rel' := fun {a b} hab => SimpleGraph.iSup_adj.mpr
          ⟨v, (SimpleGraph.map_adj (i v) (B v) _ _).mpr ⟨a, b, hab, rfl, rfl⟩⟩ }
    exact (hB v).1 x y |>.map ϕ
  have hC (v : V) {x y : A} (h : (C v).Adj x y) : x.1 = v :=
    (SimpleGraph.map_adj (i v) (B v) _ _).mp h |>.elim fun _ h' =>
      h'.elim fun _ h'' => (congrArg Sigma.fst h''.2.1).symm
  have hedge : H.edgeFinset = Finset.univ.biUnion (fun v => (C v).edgeFinset) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, SimpleGraph.mem_edgeFinset]
      exact SimpleGraph.iSup_adj
  have hdisjoint (v : V) (_ : v ∈ Finset.univ) (w : V) (_ : w ∈ Finset.univ)
      (hne : v ≠ w) : Disjoint (C v).edgeFinset (C w).edgeFinset := by
    apply Finset.disjoint_left.mpr
    intro e hv hw
    induction e using Sym2.inductionOn with
    | _ x y =>
      exact hne ((hC v (SimpleGraph.mem_edgeFinset.mp hv)).symm.trans
        (hC w (SimpleGraph.mem_edgeFinset.mp hw)))
  have hsum : (∑ e ∈ H.edgeFinset, firstTreeMappedEdgeCost f e) =
      ∑ v, anchoredTreeLength (S v) := by
    rw [hedge, Finset.sum_biUnion hdisjoint]
    apply Finset.sum_congr rfl
    intro v _
    rw [hcost v]
    change (∑ e ∈ ((B v).map (i v)).edgeFinset, firstTreeMappedEdgeCost f e) = _
    have hm : ((B v).map (i v)).edgeFinset = (B v).edgeFinset.map (i v).sym2Map := by
      rw [← Finset.coe_inj]
      push_cast
      exact (B v).edgeSet_map (i v)
    rw [hm, Finset.sum_map]
    unfold supportTreeCost
    apply Finset.sum_congr rfl
    intro e _
    induction e using Sym2.inductionOn
    rfl
  have hcovered : U ⊆ Finset.univ.image f := by
    intro x hx
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp (hcover hx)
    exact Finset.mem_image.mpr ⟨⟨v, x, hv⟩, Finset.mem_univ _, rfl⟩
  have hbound := firstTreeContractionCoverage_bound (fun x : A => x.1) H G T hT hinternal
    (fun v w hvw => by
      obtain ⟨x, y, hxy⟩ := hG v w hvw
      exact ⟨⟨v, x⟩, ⟨w, y⟩, rfl, rfl, hxy⟩) f U hU hcovered
  rwa [hsum] at hbound

/-- For a compatible Wick history, the line cost in the coverage
bound is the cost of the actual selected contractions. -/
theorem anchoredTreeLength_le_joinedHistory
    {V : Type*} [Fintype V] [Nonempty V] [LinearOrder V]
    (S : V → Finset FieldOccurrence) (hS : ∀ v, (S v).Nonempty)
    (T : SimpleGraph V) (hT : T.Connected) (es : List (ForestPair V))
    (hes : ∀ i j, T.Adj i j → ∃ e ∈ es, s(i,j) = s(e.1.1,e.1.2))
    {q : ℕ} (black white : Fin q → Σ v, {x // x ∈ S v})
    (h : ContractionHistory q es.length)
    (hc : ContractionHistoryCompatible es (Sigma.fst ∘ black) (Sigma.fst ∘ white) h)
    (U : Finset FieldOccurrence) (hU : U.Nonempty) (hcover : U ⊆ Finset.univ.biUnion S) :
    anchoredTreeLength U ≤ 2 * ((∑ v, anchoredTreeLength (S v)) +
      firstTreeHistoryCost (fun i => (black i).2.val) (fun i => (white i).2.val) h) := by
  classical
  let A := Σ v, {x // x ∈ S v}
  let G := firstTreeHistoryGraph (firstTreeHistoryEdges black white h)
  have hG (i j : V) (hij : T.Adj i j) :
      ∃ x : {x // x ∈ S i}, ∃ y : {y // y ∈ S j}, G.Adj ⟨i, x⟩ ⟨j, y⟩ := by
    obtain ⟨e, he, heq⟩ := hes i j hij
    obtain ⟨u, v, huv, hmem⟩ := firstTreeHistoryEdges_covers es
      (Sigma.fst ∘ black) (Sigma.fst ∘ white) black white h hc e he
    have H (x y : A) (hx : x.1 = i) (hy : y.1 = j)
        (hm : s(x, y) ∈ firstTreeHistoryEdges black white h) :
        ∃ x' : {x // x ∈ S i}, ∃ y' : {y // y ∈ S j}, G.Adj ⟨i, x'⟩ ⟨j, y'⟩ := by
      rcases x with ⟨a, x⟩
      rcases y with ⟨b, y⟩
      change a = i at hx
      change b = j at hy
      subst a
      subst b
      exact ⟨x, y, fun hz => hij.ne (congrArg Sigma.fst hz), hm⟩
    rcases Sym2.eq_iff.mp (huv.trans heq.symm) with hp | hp
    · exact H (black u) (white v) hp.1 hp.2 hmem
    · exact H (white v) (black u) hp.2 hp.1 (by simpa only [Sym2.eq_swap] using hmem)
  have hcost := firstTreeHistoryGraph_cost_le black white (fun z => z.2.val) h
  exact (anchoredTreeLength_le_joinedSupports S hS T hT G hG U hU hcover).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right hcost _) (by positivity))

/-- Move the output spatial weight onto the input support weights and
the actual selected line product, before the absolute history sum. -/
theorem correctionHistory_supportWeight_le
    {V : Type*} [Fintype V] [Nonempty V] [LinearOrder V]
    (S : V → Finset FieldOccurrence) (hS : ∀ v, (S v).Nonempty)
    (T : SimpleGraph V) (hT : T.Connected) (es : List (ForestPair V))
    (hes : ∀ i j, T.Adj i j → ∃ e ∈ es, s(i,j) = s(e.1.1,e.1.2))
    {q : ℕ} (black white : Fin q → Σ v, {x // x ∈ S v})
    (h : ContractionHistory q es.length)
    (hc : ContractionHistoryCompatible es (Sigma.fst ∘ black) (Sigma.fst ∘ white) h)
    (C : Matrix (Fin q) (Fin q) ℂ)
    (U : Finset FieldOccurrence) (hU : U.Nonempty) (hcover : U ⊆ Finset.univ.biUnion S)
    (a : ℝ) (ha : 0 ≤ a) :
    ‖contractionCovarianceProduct C h‖ * Real.exp (a * anchoredTreeLength U) ≤
      (∏ v, Real.exp (2 * a * anchoredTreeLength (S v))) *
        ‖contractionCovarianceProduct
          (firstTreeWeightedCovariance C (fun i => (black i).2.val)
            (fun j => (white j).2.val) (2 * a)) h‖ := by
  have hlength := anchoredTreeLength_le_joinedHistory S hS T hT es hes black white h hc U hU hcover
  have hsum : a * anchoredTreeLength U ≤
      (∑ v, 2 * a * anchoredTreeLength (S v)) +
        2 * a * firstTreeHistoryCost (fun i => (black i).2.val) (fun j => (white j).2.val) h := by
    rw [← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_left hlength ha]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) (norm_nonneg _)).trans_eq ?_
  rw [Real.exp_add, Real.exp_sum, firstTreeWeightedCovariance_history_norm]
  ac_rfl

end TiltedIsing.Impl.RG.P188
