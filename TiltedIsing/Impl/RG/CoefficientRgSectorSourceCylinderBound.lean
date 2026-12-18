-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSectorSourceCylinder
import Mathlib.Tactic

/-! # Transfer a fixed-source comparison to orientation cylinders -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

noncomputable section

local instance coefficientRgSectorCylinderBoundFintype (T : RGTorusShape) :
    Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _

open Classical in
/-- A uniform comparison on a fixed positive source disc bounds the
difference of orientation-cylinder probabilities on any two tori.
The factor depends only on the radius and the number of specified
edges (eq. (5.56) [`eq:tuned-sector-source`]; the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgPMFCylinderMass_sub_le_of_sourceMgf
    {T₁ T₂ : RGTorusShape} (P : PMF (RGTorusPerfectEdgeMatching T₁))
    (Q : PMF (RGTorusPerfectEdgeMatching T₂)) (E : Finset CoefficientRgEdge)
    {t : ℝ} (ht : 0 < t) {ε : ℝ}
    (h : ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ t →
      ‖coefficientRgPMFSourceMgf P E A - coefficientRgPMFSourceMgf Q E A‖ ≤ ε) :
    let cylinder {T : RGTorusShape} (M : RGTorusPerfectEdgeMatching T) :=
      ∀ e : E, rgTorusPerfectMatchingOrientationAt M
        (quotientHex (rgPeriodLattice T.basis) (blackVertex e.val.1)) = e.val.2
    |coefficientRgPMFEventMass P cylinder - coefficientRgPMFEventMass Q cylinder| ≤
      (2 : ℝ) ^ E.card * ε / (Real.exp t - 1) ^ E.card := by
  classical
  intro cylinder
  let A (S : Finset E) : CoefficientRgFiniteSource E := fun e => if e ∈ S then (t : ℂ) else 0
  let D := (Real.exp t - 1) ^ E.card
  let diff := coefficientRgPMFEventMass P cylinder - coefficientRgPMFEventMass Q cylinder
  let test (S : Finset E) :=
    coefficientRgPMFSourceMgf P E (A (Finset.univ \ S)) -
      coefficientRgPMFSourceMgf Q E (A (Finset.univ \ S))
  have hA (S : Finset E) : ‖A S‖ ≤ t := by
    apply (pi_norm_le_iff_of_nonneg ht.le).mpr
    intro e
    dsimp only [A]
    split_ifs <;> simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, ht.le]
  have hp := coefficientRgPMFSourceMgf_allPresent_eq P E (t : ℂ)
  have hq := coefficientRgPMFSourceMgf_allPresent_eq Q E (t : ℂ)
  have hdiff :
      (D : ℂ) * (diff : ℂ) = ∑ S ∈ (Finset.univ : Finset E).powerset, (-1 : ℂ) ^ S.card * test S := by
    simp only [D, diff, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_one]
    rw [mul_sub, hp, hq, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro S _
    exact (mul_sub _ _ _).symm
  have hD : 0 < D := pow_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)) _
  have hsum :
      ‖(D : ℂ) * (diff : ℂ)‖ ≤ (2 : ℝ) ^ E.card * ε := by
    rw [hdiff]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _S ∈ (Finset.univ : Finset E).powerset, ε := by
        apply Finset.sum_le_sum
        intro S _
        simpa only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] using
          h (A (Finset.univ \ S)) (hA _)
      _ = _ := by simp [Finset.card_powerset, nsmul_eq_mul]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD,
    Complex.norm_real, Real.norm_eq_abs, mul_comm] at hsum
  exact (le_div_iff₀ hD).mpr hsum

end

end TiltedIsing.Impl.RG
