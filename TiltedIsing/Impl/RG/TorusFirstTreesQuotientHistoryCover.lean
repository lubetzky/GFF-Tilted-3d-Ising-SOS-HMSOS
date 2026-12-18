-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesQuotientTraversal
public import TiltedIsing.Impl.RG.TorusFirstTreesMarkedHistory
import TiltedIsing.Impl.RG.FirstTreesHistoryCoverage
import Mathlib.Tactic

/-! # Actual contraction history pays the quotient geometry

For each compatible contraction history, connect the complete input
supports and add the actual external legs. The output tree uses only
quotient distances (Step 5 of the proof of Proposition 5.12 [`st:first-trees`]; the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

@[expose] public section
open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

private theorem routeCost_map {A X : Type*} (cost : X → X → ℝ)
    (f : A → X) (l : List A) :
    torusFirstTreesRouteCost cost (l.map f) =
      torusFirstTreesRouteCost (fun x y => cost (f x) (f y)) l := by
  induction l using torusFirstTreesRouteCost.induct with
  | case1 => rfl
  | case2 _ => rfl
  | case3 x y l ih =>
    change cost (f x) (f y) + torusFirstTreesRouteCost cost ((y::l).map f) =
      cost (f x) (f y) + torusFirstTreesRouteCost (fun x y => cost (f x) (f y)) (y::l)
    rw [ih]

private theorem historyEdges_length {A : Type*} {q r : ℕ}
    (black white : Fin q → A) (cost : A → A → ℝ)
    (hs : ∀ x y, cost x y = cost y x) (h : ContractionHistory q r) :
    ((firstTreeHistoryEdges black white h).map (Sym2.lift ⟨cost, hs⟩)).sum =
      torusFirstTreesHistoryLength (fun i j => cost (black i) (white j)) h := by
  induction r generalizing q with
  | zero => simp [firstTreeHistoryEdges, torusFirstTreesHistoryLength]
  | succ r ih =>
    cases q with
    | zero => exact h.elim
    | succ q =>
      rcases h with ⟨i, j, h⟩
      simp only [firstTreeHistoryEdges, List.map_cons, List.sum_cons, Sym2.lift_mk,
        ih, torusFirstTreesHistoryLength, Function.comp_def]

private theorem historyLength_scale {q r : ℕ} (a : ℝ) (cost : Fin q → Fin q → ℝ)
    (h : ContractionHistory q r) :
    torusFirstTreesHistoryLength (fun i j => a * cost i j) h =
      a * torusFirstTreesHistoryLength cost h := by
  induction r generalizing q with
  | zero => simp [torusFirstTreesHistoryLength]
  | succ r ih =>
    cases q with
    | zero => exact h.elim
    | succ q =>
      rcases h with ⟨i, j, h⟩
      simp only [torusFirstTreesHistoryLength, ih, mul_add]

private theorem historyGraph_length_le {A : Type*} [Fintype A] {q r : ℕ}
    (black white : Fin q → A) (cost : A → A → ℝ)
    (hs : ∀ x y, cost x y = cost y x) (hn : ∀ x y, 0 ≤ cost x y)
    (h : ContractionHistory q r) :
    (∑ e ∈ (firstTreeHistoryGraph (firstTreeHistoryEdges black white h)).edgeFinset,
      Sym2.lift ⟨cost, hs⟩ e) ≤
      torusFirstTreesHistoryLength (fun i j => cost (black i) (white j)) h := by
  let l := firstTreeHistoryEdges black white h
  let c := Sym2.lift ⟨cost, hs⟩
  have hc (e : Sym2 A) : 0 ≤ c e := by
    induction e using Sym2.inductionOn
    exact hn _ _
  have hsub : (firstTreeHistoryGraph l).edgeFinset ⊆ l.toFinset := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      exact List.mem_toFinset.mpr (SimpleGraph.mem_edgeFinset.mp he).2
  rw [← historyEdges_length black white cost hs h]
  apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hc e)).trans
  change (∑ e ∈ l.toFinset, c e) ≤ (l.map c).sum
  induction l with
  | nil => simp
  | cons e l ih =>
    by_cases he : e ∈ l.toFinset
    · simpa only [List.toFinset_cons, Finset.insert_eq_of_mem he, List.map_cons, List.sum_cons]
        using ih.trans (le_add_of_nonneg_left (hc e))
    · simpa only [List.toFinset_cons, Finset.sum_insert he, List.map_cons, List.sum_cons]
        using add_le_add_right ih (c e)

/-- The complete contraction history pays the quotient length of the
output and all marks on the input supports (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_historyCover_quotient_marks
    {A X V : Type*} [Fintype A] [Nonempty A] [LinearOrder V]
    (Γ : AddSubgroup (ℤ × ℤ)) (position : X → (ℤ × ℤ) ⧸ Γ)
    (block : A → V) (inputs : SimpleGraph A) (T : SimpleGraph V)
    (hT : T.Connected)
    (hinput : ∀ x y, block x = block y → inputs.Reachable x y)
    (es : List (ForestPair V))
    (hes : ∀ i j, T.Adj i j → ∃ e ∈ es, s(i,j) = s(e.1.1,e.1.2))
    {q t : ℕ} (b w : Fin q → V) (black white : Fin q → A)
    (hb : ∀ i, block (black i) = b i) (hw : ∀ j, block (white j) = w j)
    (h : ContractionHistory q es.length) (hc : ContractionHistoryCompatible es b w h)
    (site : A → X) (centre : Fin t → A) (output : Fin t → X)
    (marks : Finset X) (hmarks : ∀ x ∈ marks, x ∈ Set.range site)
    (a : ℝ) (ha : 0 ≤ a) :
    let cost x y := torusFirstTreesQuotientEdgeCost Γ (position x) (position y)
    let c := Sym2.lift ⟨fun x y => cost (site x) (site y),
      fun x y => torusFirstTrees_quotientEdgeCost_comm Γ (position (site x)) (position (site y))⟩
    Real.exp (a * torusFirstTreesQuotientTreeLength Γ position (marks ∪ Finset.univ.image output)) ≤
      Real.exp (2*a * (∑ e ∈ inputs.edgeFinset, c e) +
        torusFirstTreesHistoryLength
          (fun i j => 2*a * cost (site (black i)) (site (white j))) h) *
        ∏ i, Real.exp (2*a * cost (site (centre i)) (output i)) := by
  intro cost c
  let edge := firstTreeHistoryGraph (firstTreeHistoryEdges black white h)
  have hedge : ∀ i j, T.Adj i j → ∃ x y,
      block x = i ∧ block y = j ∧ edge.Adj x y := by
    intro i j hij
    obtain ⟨e, he, heij⟩ := hes i j hij
    obtain ⟨u, v, huv, hm⟩ := firstTreeHistoryEdges_covers es b w black white h hc e he
    rcases Sym2.eq_iff.mp (huv.trans heij.symm) with heq | heq
    · refine ⟨black u, white v, (hb u).trans heq.1, (hw v).trans heq.2, ?_, hm⟩
      intro hxy
      exact hij.ne (heq.1.symm.trans ((hb u).symm.trans
        ((congrArg block hxy).trans ((hw v).trans heq.2))))
    · refine ⟨white v, black u, (hw v).trans heq.2, (hb u).trans heq.1, ?_, ?_⟩
      · intro hxy
        exact hij.ne (heq.2.symm.trans ((hw v).symm.trans
          ((congrArg block hxy).trans ((hb u).trans heq.1))))
      · simpa only [Sym2.eq_swap] using hm
  have hconn := firstTreeContractionGraph_connected block inputs edge T hT hinput hedge
  have hsym (x y : A) : cost (site x) (site y) = cost (site y) (site x) :=
    torusFirstTrees_quotientEdgeCost_comm _ _ _
  have hn (x y : A) : 0 ≤ cost (site x) (site y) := Real.sqrt_nonneg _
  obtain ⟨l, hl, hbudget⟩ := torusFirstTrees_coveringRoute_le_twiceGraph (inputs ⊔ edge)
    hconn (fun x y => cost (site x) (site y)) hsym hn
  have hroute := torusFirstTrees_quotientTreeLength_le_inputRoute_add_marks Γ position
    (l.map site) marks (fun x hx => by
      obtain ⟨i, rfl⟩ := hmarks x hx
      exact List.mem_map.mpr ⟨i, hl i, rfl⟩)
    (site ∘ centre) output (fun i => List.mem_map.mpr ⟨centre i, hl _, rfl⟩)
  have hsum : (∑ e ∈ (inputs ⊔ edge).edgeFinset, c e) ≤
      (∑ e ∈ inputs.edgeFinset, c e) +
        torusFirstTreesHistoryLength (fun i j => cost (site (black i)) (site (white j))) h := by
    rw [SimpleGraph.edgeFinset_sup]
    have hc₀ (e : Sym2 A) : 0 ≤ c e := by
      induction e using Sym2.inductionOn
      exact Real.sqrt_nonneg _
    apply le_trans _ (add_le_add_right (historyGraph_length_le black white
      (fun x y => cost (site x) (site y)) hsym hn h) _)
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => hc₀ e)
  rw [show inputs.fintypeEdgeSetSup edge =
      @SimpleGraph.fintypeEdgeSet A (inputs ⊔ edge) _
        (fun x y => Classical.propDecidable ((inputs ⊔ edge).Adj x y)) from
    Subsingleton.elim _ _] at hsum
  rw [routeCost_map] at hroute
  rw [← Real.exp_sum, ← Real.exp_add, historyLength_scale]
  apply Real.exp_le_exp.mpr
  rw [← Finset.mul_sum]
  have hb' : torusFirstTreesRouteCost (fun x y => cost (site x) (site y)) l ≤
      2 * ((∑ e ∈ inputs.edgeFinset, c e) +
        torusFirstTreesHistoryLength (fun i j => cost (site (black i)) (site (white j))) h) :=
    hbudget.trans (mul_le_mul_of_nonneg_left hsum (by norm_num))
  have htotal := mul_le_mul_of_nonneg_left (hroute.trans
    (add_le_add_left hb' _)) ha
  convert htotal using 1 <;> simp only [Function.comp_apply, cost] <;> ring

/-- Input support edges, each contracted pair in the compatible history,
and the assigned external legs pay the entire quotient output weight. -/
theorem torusFirstTrees_historyCover_quotient
    {A X V : Type*} [Fintype A] [Nonempty A] [LinearOrder V]
    (Γ : AddSubgroup (ℤ × ℤ)) (position : X → (ℤ × ℤ) ⧸ Γ)
    (block : A → V) (inputs : SimpleGraph A) (T : SimpleGraph V)
    (hT : T.Connected)
    (hinput : ∀ x y, block x = block y → inputs.Reachable x y)
    (es : List (ForestPair V))
    (hes : ∀ i j, T.Adj i j → ∃ e ∈ es, s(i,j) = s(e.1.1,e.1.2))
    {q t : ℕ} (b w : Fin q → V) (black white : Fin q → A)
    (hb : ∀ i, block (black i) = b i) (hw : ∀ j, block (white j) = w j)
    (h : ContractionHistory q es.length) (hc : ContractionHistoryCompatible es b w h)
    (site : A → X) (centre : Fin t → A) (output : Fin t → X)
    (a : ℝ) (ha : 0 ≤ a) :
    let cost x y := torusFirstTreesQuotientEdgeCost Γ (position x) (position y)
    let c := Sym2.lift ⟨fun x y => cost (site x) (site y),
      fun x y => torusFirstTrees_quotientEdgeCost_comm Γ (position (site x)) (position (site y))⟩
    Real.exp (a * torusFirstTreesQuotientTreeLength Γ position (Finset.univ.image output)) ≤
      Real.exp (2*a * (∑ e ∈ inputs.edgeFinset, c e) +
        torusFirstTreesHistoryLength
          (fun i j => 2*a * cost (site (black i)) (site (white j))) h) *
        ∏ i, Real.exp (2*a * cost (site (centre i)) (output i)) := by
  simpa only [Finset.empty_union] using torusFirstTrees_historyCover_quotient_marks
    Γ position block inputs T hT hinput es hes b w black white hb hw h hc site centre output
    ∅ (fun _ h => (Finset.notMem_empty _ h).elim) a ha

end TiltedIsing.Impl.RG
