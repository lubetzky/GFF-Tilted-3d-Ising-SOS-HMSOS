-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSupportCoverage
public import TiltedIsing.Impl.RG.FirstTreesMarkedGraph

/-! # Endpoint relaxation of the fixed-scale correction histories -/

public section

namespace TiltedIsing.Impl.RG.P188

open scoped BigOperators ENNReal

/-- Sum the complete compatible histories for one selected Wick tree.
The output support weight is charged before relaxing the line endpoints.
The resulting expression retains the original support of every child. -/
theorem correctionHistorySum_supportWeight_le
    {V : Type*} [Fintype V] [Nonempty V] [LinearOrder V]
    (S : V → Finset FieldOccurrence) (hS : ∀ v, (S v).Nonempty)
    (T : Finset (ForestPair V)) (hT : T ∈ wickSpanningTrees)
    {q : ℕ} (black white : Fin q → Σ v, {x // x ∈ S v})
    (C : Matrix (Fin q) (Fin q) ℂ) (U : Finset FieldOccurrence)
    (hU : U.Nonempty) (hcover : U ⊆ Finset.univ.biUnion S)
    (a : ℝ) (ha : 0 ≤ a) :
    (∑ h ∈ compatibleContractionHistories T.toList (Sigma.fst ∘ black) (Sigma.fst ∘ white),
      ‖contractionCovarianceProduct C h‖ * Real.exp (a * anchoredTreeLength U)) ≤
      (∏ v, Real.exp (2*a*anchoredTreeLength (S v))) *
        (T.toList.map fun e => firstTreeEdgeWeight e (Sigma.fst ∘ black) (Sigma.fst ∘ white)
          (firstTreeWeightedCovariance C (fun i => (black i).2.val)
            (fun j => (white j).2.val) (2*a))).prod := by
  classical
  let D := firstTreeWeightedCovariance C (fun i => (black i).2.val)
    (fun j => (white j).2.val) (2*a)
  let B := ∏ v, Real.exp (2*a*anchoredTreeLength (S v))
  let G := forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) T
  have hG : G.Connected := (wickSpanningTrees_isTree hT).connected
  have hList : ∀ i j, G.Adj i j → ∃ e ∈ T.toList, s(i,j) = s(e.1.1,e.1.2) := by
    intro i j hij
    have he : s(i,j) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hij
    dsimp only [G] at he
    rw [forestEdgeSetGraph_edgeFinset] at he
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp he
    exact ⟨e, Finset.mem_toList.mpr he, heq.symm⟩
  calc
    _ ≤ ∑ h ∈ compatibleContractionHistories T.toList (Sigma.fst ∘ black) (Sigma.fst ∘ white),
        B * ‖contractionCovarianceProduct D h‖ := by
      apply Finset.sum_le_sum
      intro h hh
      exact correctionHistory_supportWeight_le S hS G hG T.toList hList black white h
        (Finset.mem_filter.mp hh).2 C U hU hcover a ha
    _ = B * firstTreeHistoryNormSum T.toList (Sigma.fst ∘ black) (Sigma.fst ∘ white) D := by
      rw [firstTreeHistoryNormSum, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (firstTreeHistoryNormSum_le T.toList _ _ D)
      (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)

/-- Relax all selected histories to the support-edge product of each
labelled tree. Full slot labels remain distinct even when their physical
locations coincide. -/
theorem correctionHistories_le_supportProducts
    {X : Type*} {r q : ℕ}
    (S : Fin (r+1) → Finset FieldOccurrence) (hS : ∀ v, (S v).Nonempty)
    (black white : Fin q → Σ v, {x // x ∈ S v})
    (C : Matrix (Fin q) (Fin q) ℂ) (U : Finset FieldOccurrence)
    (hU : U.Nonempty) (hcover : U ⊆ Finset.univ.biUnion S)
    (a : ℝ) (ha : 0 ≤ a)
    (blackSite whiteSite : Fin q → X) (support : Fin (r+1) → Finset X)
    (k : X → X → ℝ≥0∞) (hk : ∀ x y, k x y = k y x)
    (hb : Function.Injective (fun i => ((black i).1,blackSite i)))
    (hw : Function.Injective (fun j => ((white j).1,whiteSite j)))
    (hblack : ∀ i, blackSite i ∈ support (black i).1)
    (hwhite : ∀ j, whiteSite j ∈ support (white j).1)
    (hC : ∀ i j, ENNReal.ofReal (‖C i j‖ *
      Real.exp (2*a*occurrenceEdgeCost (black i).2.val (white j).2.val)) ≤
        k (blackSite i) (whiteSite j)) :
    ENNReal.ofReal (∑ T ∈ wickSpanningTrees (V := Fin (r+1)),
      ∑ h ∈ compatibleContractionHistories T.toList (Sigma.fst ∘ black) (Sigma.fst ∘ white),
        ‖contractionCovarianceProduct C h‖ * Real.exp (a * anchoredTreeLength U)) ≤
      ENNReal.ofReal (∏ v, Real.exp (2*a*anchoredTreeLength (S v))) *
        ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2*k x y)
            (support (firstTreeLabelledParent T j)) (support j.succ) := by
  classical
  let b := Sigma.fst ∘ black
  let w := Sigma.fst ∘ white
  let D := firstTreeWeightedCovariance C (fun i => (black i).2.val)
    (fun j => (white j).2.val) (2*a)
  let B := ∏ v, Real.exp (2*a*anchoredTreeLength (S v))
  have hB : 0 ≤ B := Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
  calc
    _ ≤ ENNReal.ofReal (B * firstTreeEndpointSum b w D) := by
      apply ENNReal.ofReal_le_ofReal
      unfold firstTreeEndpointSum
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun T hT =>
        correctionHistorySum_supportWeight_le S hS T hT black white C U hU hcover a ha
    _ = ENNReal.ofReal B * ENNReal.ofReal (firstTreeEndpointSum b w D) := ENNReal.ofReal_mul hB
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (firstTreeWeightedEndpointSum_le_supportProducts b w C
        (fun i => (black i).2.val) (fun j => (white j).2.val) (2*a)
        blackSite whiteSite support k hk hb hw hblack hwhite hC) bot_le

end TiltedIsing.Impl.RG.P188
