-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.QuotientActivity

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- Compatible quotient defect families whose supports are rooted in the finite reference set. -/
def QuotientActualSupportsCompatible {Q : FiniteTransverseQuotient}
    (F : Finset (Finset (TransverseQuotientSites Q))) : Prop :=
  ∀ D ∈ F, ∀ E ∈ F, D ≠ E → ∀ v ∈ D, ∀ w ∈ E,
    ¬ quotientSqStarAdj Q v w

/-- The actual quotient positive-budget sum, using the excess-weighted activity of actual
quotient one-step preimages (the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
noncomputable def quotientActualBudgetSum (β : ℝ) (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (W : Finset (TransverseQuotientSites Q)) : ENNReal := by
  classical
  let S := quotientBudgetSupports Q W
  let A := S.powerset.filter QuotientActualSupportsCompatible
  exact ∑ F ∈ A, ∏ D ∈ F, quotientDefectActivity β Q h (D : Set _)

/-- The actual quotient gas bound from support activities. This is the finite compatible-family
step of `prop:positive-budget`; the source activity estimate supplies `hactivity`. -/
theorem quotientActualBudgetSum_le_exp_of_activityBound (β : ℝ)
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (W : Finset (TransverseQuotientSites Q))
    (b : Finset (TransverseQuotientSites Q) → ℝ)
    (hb : ∀ D, 0 ≤ b D)
    (hactivity : ∀ D ∈ quotientBudgetSupports Q W,
      quotientDefectActivity β Q h (D : Set (TransverseQuotientSites Q)) ≤
        ENNReal.ofReal (b D)) :
    quotientActualBudgetSum β Q h W ≤
      ENNReal.ofReal (Real.exp (∑ D ∈ quotientBudgetSupports Q W, b D)) := by
  classical
  let S := quotientBudgetSupports Q W
  let A := S.powerset.filter QuotientActualSupportsCompatible
  let z : Finset (TransverseQuotientSites Q) → ENNReal := fun D =>
    quotientDefectActivity β Q h (D : Set (TransverseQuotientSites Q))
  have hz (D : Finset (TransverseQuotientSites Q)) : 0 ≤ z D := bot_le
  have hdrop : (∑ F ∈ A, ∏ D ∈ F, z D) ≤ ∏ D ∈ S, (1 + z D) := by
    calc
      (∑ F ∈ A, ∏ D ∈ F, z D) ≤
          ∑ F ∈ S.powerset, ∏ D ∈ F, z D := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro F _ _
            exact Finset.prod_nonneg (fun D _ => hz D)
      _ = ∏ D ∈ S, (1 + z D) := by rw [Finset.prod_one_add]
  have hprod : (∏ D ∈ S, (1 + z D)) ≤
      ENNReal.ofReal (∏ D ∈ S, (1 + b D)) := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun D _ => by linarith [hb D])]
    apply Finset.prod_le_prod'
    intro D hD
    have hzD := hactivity D hD
    have hbD := hb D
    simpa [z, ENNReal.ofReal_add, hbD] using
      (add_le_add_left hzD (1 : ENNReal))
  have hreal : (∏ D ∈ S, (1 + b D)) ≤ Real.exp (∑ D ∈ S, b D) := by
    exact Real.prod_one_add_le_exp_sum S hb
  rw [quotientActualBudgetSum]
  dsimp [S, A, z] at hdrop hprod ⊢
  exact (hdrop.trans hprod).trans (ENNReal.ofReal_le_ofReal hreal)

end TiltedIsing.Impl.Tetris

end
