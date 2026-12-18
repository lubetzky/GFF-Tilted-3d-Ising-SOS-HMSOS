-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.FirstFiberSupportCount

/-! # Numerical assembly of the first-fiber budget

See the proof of Lemma 2.15 [`lem:quotient-one-step`]; the proof of Proposition 3.23 [`prop:interface-first-fiber`]; the proof of Proposition 3.25 [`prop:interface-positive-budget`]. The helpers here
retain the two remaining quotient obligations as explicit premises and
are not declarations of the uniform-first-fiber source node.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris
noncomputable section
open scoped Classical

/-- The finite gas calculation with actual quotient activities and a
compatible-family arrow budget. This is an explicitly conditional helper. -/
theorem interfaceFirstBudgetSum_le_exp_of_activity_and_arrowBudget
    (t K : ℝ) (Q : FiniteTransverseQuotient) (S : QuotientPeriodicHeight Q)
    (W : Finset (QuotientReferenceFace Q S))
    (a : Finset (TransverseQuotientSites Q) → ℝ)
    (hactivity : ∀ D ∈ interfaceFirstBudgetSupports Q S W,
      quotientDefectActivity t Q S (D : Set _) ≤ ENNReal.ofReal
        (2 * Real.exp (2 * Real.exp (-t / 64) * a D - t * D.card)))
    (harrows : ∀ F ∈ interfaceFirstBudgetFamilies Q S W,
      (∑ D ∈ F, a D) ≤ K * W.card) :
    interfaceFirstBudgetSum t Q S W ≤ ENNReal.ofReal
      (Real.exp (2 * K * Real.exp (-t / 64) * W.card +
        2 * ∑ D ∈ interfaceFirstBudgetSupports Q S W, Real.exp (-t * D.card))) := by
  let V := interfaceFirstBudgetSupports Q S W
  let A := interfaceFirstBudgetFamilies Q S W
  let c := Real.exp (2 * K * Real.exp (-t / 64) * W.card)
  let w : Finset (TransverseQuotientSites Q) → ℝ :=
    fun D => 2 * Real.exp (-t * D.card)
  have hfamily (F : Finset (Finset (TransverseQuotientSites Q))) (hF : F ∈ A) :
      (∏ D ∈ F, quotientDefectActivity t Q S (D : Set _)) ≤
        ENNReal.ofReal (c * ∏ D ∈ F, w D) := by
    have hsub : F ⊆ V := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
    let b := fun D : Finset (TransverseQuotientSites Q) =>
      2 * Real.exp (2 * Real.exp (-t / 64) * a D - t * D.card)
    have hprod : (∏ D ∈ F, quotientDefectActivity t Q S (D : Set _)) ≤
        ENNReal.ofReal (∏ D ∈ F, b D) := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun D _ => by positivity [b])]
      exact Finset.prod_le_prod (fun D hD => hactivity D (hsub hD))
    have hsplit (D : Finset (TransverseQuotientSites Q)) :
        b D = Real.exp (2 * Real.exp (-t / 64) * a D) * w D := by
      dsimp [b, w]
      rw [sub_eq_add_neg, Real.exp_add, neg_mul]
      ring
    have hexp : Real.exp (∑ D ∈ F, 2 * Real.exp (-t / 64) * a D) ≤ c := by
      apply Real.exp_le_exp.mpr
      rw [← Finset.mul_sum]
      have hm := mul_le_mul_of_nonneg_left (harrows F hF)
        (show 0 ≤ 2 * Real.exp (-t / 64) by positivity)
      nlinarith
    apply hprod.trans
    apply ENNReal.ofReal_le_ofReal
    simp_rw [hsplit]
    rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    exact mul_le_mul_of_nonneg_right hexp (by positivity [w])
  have hreal : (∑ F ∈ A, c * ∏ D ∈ F, w D) ≤
      c * ∏ D ∈ V, (1 + w D) := by
    rw [Finset.prod_one_add, Finset.mul_sum]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro F _ _
    positivity [c, w]
  have hgas : interfaceFirstBudgetSum t Q S W ≤
      ENNReal.ofReal (c * ∏ D ∈ V, (1 + w D)) := by
    calc
      _ ≤ ∑ F ∈ A, ENNReal.ofReal (c * ∏ D ∈ F, w D) :=
        Finset.sum_le_sum hfamily
      _ = ENNReal.ofReal (∑ F ∈ A, c * ∏ D ∈ F, w D) :=
        (ENNReal.ofReal_sum_of_nonneg (fun F _ => by positivity [c, w])).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hreal
  apply hgas.trans
  apply ENNReal.ofReal_le_ofReal
  have hprod := Real.prod_one_add_le_exp_sum V (fun D =>
    show 0 ≤ w D by positivity [w])
  calc
    c * ∏ D ∈ V, (1 + w D) ≤ c * Real.exp (∑ D ∈ V, w D) :=
      mul_le_mul_of_nonneg_left hprod (by positivity [c])
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      simp only [w, V, ← Finset.mul_sum]

/-- Every remaining numerical choice is independent of the reference:
once the two quotient inputs hold, the explicit constants are `2*K+256`
and threshold `128`. This helper is not the unconditional source node. -/
theorem interfaceFirstBudgetSum_le_uniformRate_of_activity_and_arrowBudget
    (t K : ℝ) (ht : 128 ≤ t) (Q : FiniteTransverseQuotient)
    (S : QuotientPeriodicHeight Q) (W : Finset (QuotientReferenceFace Q S))
    (a : Finset (TransverseQuotientSites Q) → ℝ)
    (hactivity : ∀ D ∈ interfaceFirstBudgetSupports Q S W,
      quotientDefectActivity t Q S (D : Set _) ≤ ENNReal.ofReal
        (2 * Real.exp (2 * Real.exp (-t / 64) * a D - t * D.card)))
    (harrows : ∀ F ∈ interfaceFirstBudgetFamilies Q S W,
      (∑ D ∈ F, a D) ≤ K * W.card) :
    interfaceFirstBudgetSum t Q S W ≤ ENNReal.ofReal
      (Real.exp ((2 * K + 256) * Real.exp (-t / 64) * W.card)) := by
  have hsupport : 2 * (∑ D ∈ interfaceFirstBudgetSupports Q S W,
      Real.exp (-t * D.card)) ≤ 256 * Real.exp (-t) * W.card := by
    have hsum : (∑ D ∈ interfaceFirstBudgetSupports Q S W,
        Real.exp (-t * D.card)) ≤
        quotientSupportWeightSum Q (interfaceFirstBudgetColumnPatch Q S W) t := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (interfaceFirstBudgetSupports_subset_quotientBudgetSupports Q S W)
      intro D _ _
      exact Real.exp_nonneg _
    have hcard : ((interfaceFirstBudgetColumnPatch Q S W).card : ℝ) ≤ W.card := by
      exact_mod_cast interfaceFirstBudgetColumnPatch_card_le Q S W
    have hbound := (quotientSupportWeightSum_le_absolute t ht Q
      (interfaceFirstBudgetColumnPatch Q S W)).trans
        (mul_le_mul_of_nonneg_left hcard (by positivity))
    nlinarith
  apply (interfaceFirstBudgetSum_le_exp_of_activity_and_arrowBudget t K Q S W a
    hactivity harrows).trans
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have he : Real.exp (-t) ≤ Real.exp (-t / 64) := Real.exp_le_exp.mpr (by linarith)
  have hm := mul_le_mul_of_nonneg_right he (show 0 ≤ (256 : ℝ) * W.card by positivity)
  nlinarith

end
end TiltedIsing.Impl.Interface
