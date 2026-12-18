-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceCovarianceTail
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Prescribed

import Mathlib.Tactic

/-! # A single displacement norm supplies both relative pairing bounds -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- At the same rate the weighted difference controls the line mass and
each residual entry. Only the two ordinary pairings use Gram estimates. -/
theorem relativePairing_of_centeredLineMass
    {D : KernelChart} (X Y : Item5PrescribedExpansion D)
    (j : ℕ) {κ c₁ cΓ M d : ℝ} (hκ : 0 ≤ κ) (h₁ : 0 ≤ c₁)
    (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hMass :
      let s := infraredScale D.shell j
      ∀ α β : Option (Fin 2), (D.loc = .sine ∧ 0 < j ∨ α = none ∧ β = none) →
      ∀ l r : JetLeg,
        (∑' x : Pt, ENNReal.ofReal
          (‖sineWickCovariance (Y.oldPair j).value α β (l, x) (r, 0) -
              sineWickCovariance (X.oldPair j).value α β (l, x) (r, 0)‖ *
            jetKernelOneStepLineWeight κ s x)) ≤
          ENNReal.ofReal (d * min (c₁ / s) (cΓ * s) *
            item5CenteredLegCost (M * s) s α l * item5CenteredLegCost (M * s) s β r)) :
    X.RelativePairing Y j κ c₁ cΓ M d := by
  let s := infraredScale D.shell j
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hLeg (σ : Option (Fin 2)) (l : JetLeg) : 0 ≤ item5CenteredLegCost (M * s) s σ l := by
    cases σ <;> simp only [item5CenteredLegCost, Option.elim_none, Option.elim_some] <;> positivity
  intro α β hAxes
  let f := fun l r => sineWickCovariance (Y.oldPair j).value α β l r -
    sineWickCovariance (X.oldPair j).value α β l r
  let C l r := d * min (c₁ / s) (cΓ * s) *
    item5CenteredLegCost (M * s) s α l * item5CenteredLegCost (M * s) s β r
  have hC l r : 0 ≤ C l r := by
    exact mul_nonneg (mul_nonneg (mul_nonneg hd (le_min (div_nonneg h₁ hs.le)
      (mul_nonneg hΓ hs.le))) (hLeg α l)) (hLeg β r)
  have hCoeff l r a (h : min (c₁ / s) (cΓ * s) ≤ a) :
      C l r ≤ d * a * item5CenteredLegCost (M * s) s α l *
        item5CenteredLegCost (M * s) s β r :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h hd) (hLeg α l)) (hLeg β r)
  constructor
  · intro l r F
    have hF (x : Pt) : 0 ≤ F x := mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    have h := hMass α β hAxes l r
    have hfin : (∑' x, ENNReal.ofReal (F x)) < ⊤ := h.trans_lt ENNReal.ofReal_lt_top
    have he (x : Pt) : (ENNReal.ofReal (F x)).toReal = F x := ENNReal.toReal_ofReal (hF x)
    refine ⟨(ENNReal.summable_toReal hfin.ne).congr he, ?_⟩
    have ht : (∑' x, F x) = (∑' x, ENNReal.ofReal (F x)).toReal := by
      rw [ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hfin.ne)]
      exact tsum_congr (fun x => (he x).symm)
    rw [ht, mul_div_assoc]
    exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
      (ENNReal.toReal_ofReal (hC l r))).trans (hCoeff l r (c₁ / s) (min_le_left _ _))
  · intro l r
    have h := covarianceLine_sub_point_le_sum D.p (Y.oldPair j) (X.oldPair j) (s := s) hκ α β l r
    have hn := (ENNReal.ofReal_le_ofReal_iff (hC l.1 r.1)).mp
      (h.trans (hMass α β hAxes l.1 r.1))
    exact hn.trans (by
      simpa only [← mul_assoc d cΓ] using hCoeff l.1 r.1 (cΓ * s) (min_le_right _ _))

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
