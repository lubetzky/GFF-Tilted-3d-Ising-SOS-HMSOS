-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopPairedFourier
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopFourier
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopFourierProjection
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopPhysicalLine
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopCoefficientIntegral
import Mathlib.Tactic

/-! # Half-period translates of the top-shell symbol

The sine changes sign under its half-period translate. The odd-even
projection therefore adds the four folded shell masses with the same
sign. On the central square this sum is the complement of the four
folded inner cutoffs.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open UnitAddTorus TiltedIsing.Impl.RG

private theorem centralRep_bounds (t : UnitAddCircle) :
    -(1 / 2 : ℝ) < infraredCentralRep t ∧ infraredCentralRep t ≤ 1 / 2 := by
  have h := (AddCircle.equivIoc 1 (-(1 / 2 : ℝ)) t).property
  have hr := h.2
  change infraredCentralRep t ≤ -(1 / 2 : ℝ) + 1 at hr
  exact ⟨h.1, by linarith⟩

private theorem centralRep_toCircle (t : UnitAddCircle) :
    ((infraredCentralRep t : ℝ) : UnitAddCircle) = t :=
  (AddCircle.equivIoc 1 (-(1 / 2 : ℝ))).symm_apply_apply t

private theorem centralRep_half (t : UnitAddCircle) :
    infraredCentralRep (t + ((1 / 2 : ℝ) : UnitAddCircle)) =
      if infraredCentralRep t ≤ 0 then infraredCentralRep t + 1 / 2
      else infraredCentralRep t - 1 / 2 := by
  let r := infraredCentralRep t
  have hb : -(1 / 2 : ℝ) < r ∧ r ≤ 1 / 2 := centralRep_bounds t
  have ht : (r : UnitAddCircle) = t := centralRep_toCircle t
  change infraredCentralRep (t + ((1 / 2 : ℝ) : UnitAddCircle)) =
    if r ≤ 0 then r + 1 / 2 else r - 1 / 2
  by_cases h : r ≤ 0
  · rw [ite_eq_left h, ← ht, ← AddCircle.coe_add]
    exact infraredCentralRep_coe (by linarith [hb.1]) (by linarith)
  · rw [ite_eq_right h, ← ht, ← AddCircle.coe_add,
      show r + 1 / 2 = (r - 1 / 2) + 1 by ring, AddCircle.coe_add_period]
    exact infraredCentralRep_coe (by linarith) (by linarith [hb.2])

private theorem radian_half (t : UnitAddCircle) :
    (2 * Real.pi) * infraredCentralRep (t + ((1 / 2 : ℝ) : UnitAddCircle)) =
      if infraredCentralRep t ≤ 0 then 2 * Real.pi * infraredCentralRep t + Real.pi
      else 2 * Real.pi * infraredCentralRep t - Real.pi := by
  rw [centralRep_half]
  split_ifs <;> ring

private theorem radian_half_sine (t : UnitAddCircle) :
    Real.sin (2 * Real.pi * infraredCentralRep (t + ((1 / 2 : ℝ) : UnitAddCircle))) =
      -Real.sin (2 * Real.pi * infraredCentralRep t) := by
  rw [radian_half]
  split_ifs <;> simp only [Real.sin_add_pi, Real.sin_sub_pi]

private theorem radian_half_abs (t : UnitAddCircle) :
    |2 * Real.pi * infraredCentralRep (t + ((1 / 2 : ℝ) : UnitAddCircle))| =
      Real.pi - |2 * Real.pi * infraredCentralRep t| := by
  have hb := centralRep_bounds t
  have hπ : 0 < 2 * Real.pi := by positivity
  rw [radian_half]
  split_ifs with h
  · rw [abs_of_nonneg, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hπ.le h), sub_neg_eq_add]
    · ring
    · have hm := mul_le_mul_of_nonneg_left hb.1.le hπ.le
      linarith
  · rw [abs_of_nonpos, abs_of_nonneg (mul_nonneg hπ.le (le_of_not_ge h))]
    · ring
    · have hm := mul_le_mul_of_nonneg_left hb.2 hπ.le
      linarith

private theorem planeTopMomentum_bounds (t : UnitAddTorus (Fin 2)) :
    |(planeTopMomentumRepresentative t).1| ≤ Real.pi ∧
      |(planeTopMomentumRepresentative t).2| ≤ Real.pi := by
  have h (u : UnitAddCircle) : |2 * Real.pi * infraredCentralRep u| ≤ Real.pi := by
    have hb := centralRep_bounds u
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have hr : |infraredCentralRep u| ≤ (1 / 2 : ℝ) := abs_le.mpr ⟨hb.1.le, hb.2⟩
    linarith [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2 * Real.pi)]
  exact ⟨h (t 0), h (t 1)⟩

private theorem topHorizontalLift_eq (p : ℝ × ℝ) :
    topHorizontalLift p = 2 * (shellLift 0 p : ℂ) * Complex.I * (Real.sin p.1 : ℂ) /
      ((Real.sin p.1 : ℂ) ^ 2 + (Real.sin p.2 : ℂ) ^ 2) := by
  have he : positionCharacter (-p) e₁ =
      ((Real.cos p.1 : ℂ) - (Real.sin p.1 : ℂ) * Complex.I) := by
    have he' : positionCharacter (-p) e₁ = Complex.exp ((↑(-p.1) : ℂ) * Complex.I) := by
      simp only [positionCharacter, e₁, Prod.fst_neg, Prod.snd_neg, Int.cast_one,
        Int.cast_zero, mul_one, mul_zero, add_zero]
    rw [he', Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
      neg_mul, sub_eq_add_neg]
  have h := horizontalShellIntegrand_eq p
  rw [horizontalShellIntegrand, ← he] at h
  have hne : positionCharacter (-p) e₁ ≠ 0 := Complex.exp_ne_zero _
  have hs := mul_left_cancel₀ hne h
  rw [topHorizontalLift, hs]
  ring

private theorem planeTopHorizontalSymbol_radian (t : UnitAddTorus (Fin 2)) :
    planeTopHorizontalSymbol t = topHorizontalLift (planeTopMomentumRepresentative t) := rfl

private theorem shellLift_abs_coords (p : ℝ × ℝ) :
    shellLift 0 (|p.1|, |p.2|) = shellLift 0 p := by
  have h (x : ℝ) : topFactor |x| = topFactor x := by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg hx, topFactor_even]
  simp [shellLift, cutoffLift, topLift, h, GMT17NativeShell.cutoff, momentumNorm, sq_abs]

private theorem halfPeriodXY_apply (t : UnitAddTorus (Fin 2)) :
    (t + halfPeriodY + halfPeriodX) 0 = t 0 + ((1 / 2 : ℝ) : UnitAddCircle) ∧
    (t + halfPeriodY + halfPeriodX) 1 = t 1 + ((1 / 2 : ℝ) : UnitAddCircle) := by
  simp only [halfPeriodX, halfPeriodY, Pi.add_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, add_zero, and_self]

private theorem planeTopHalfShell_sum (t : UnitAddTorus (Fin 2)) :
    shellLift 0 (planeTopMomentumRepresentative t) +
      shellLift 0 (planeTopMomentumRepresentative (t + halfPeriodX)) +
      shellLift 0 (planeTopMomentumRepresentative (t + halfPeriodY)) +
      shellLift 0 (planeTopMomentumRepresentative (t + halfPeriodY + halfPeriodX)) =
      1 - topInnerAlias (planeTopMomentumRepresentative t) := by
  let p := planeTopMomentumRepresentative t
  obtain ⟨h₁, h₂⟩ := planeTopMomentum_bounds t
  have hs := topShellLift_folded_sum p h₁ h₂
  have hx : (|(planeTopMomentumRepresentative (t + halfPeriodX)).1|,
      |(planeTopMomentumRepresentative (t + halfPeriodX)).2|) =
        (Real.pi - |p.1|, |p.2|) := by
    exact Prod.ext (radian_half_abs (t 0)) (by
      simp only [planeTopMomentumRepresentative, p, halfPeriodX, Pi.add_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero, add_zero])
  have hy : (|(planeTopMomentumRepresentative (t + halfPeriodY)).1|,
      |(planeTopMomentumRepresentative (t + halfPeriodY)).2|) =
        (|p.1|, Real.pi - |p.2|) := by
    exact Prod.ext (by
      simp only [planeTopMomentumRepresentative, p, halfPeriodY, Pi.add_apply,
        Matrix.cons_val_zero, add_zero]) (radian_half_abs (t 1))
  obtain ⟨hxy₁, hxy₂⟩ := halfPeriodXY_apply t
  have hxy : (|(planeTopMomentumRepresentative (t + halfPeriodY + halfPeriodX)).1|,
      |(planeTopMomentumRepresentative (t + halfPeriodY + halfPeriodX)).2|) =
        (Real.pi - |p.1|, Real.pi - |p.2|) := by
    apply Prod.ext
    · simpa only [planeTopMomentumRepresentative, p, hxy₁] using radian_half_abs (t 0)
    · simpa only [planeTopMomentumRepresentative, p, hxy₂] using radian_half_abs (t 1)
  rw [← shellLift_abs_coords (planeTopMomentumRepresentative (t + halfPeriodX)), hx,
    ← shellLift_abs_coords (planeTopMomentumRepresentative (t + halfPeriodY)), hy,
    ← shellLift_abs_coords (planeTopMomentumRepresentative (t + halfPeriodY + halfPeriodX)), hxy,
    ← shellLift_abs_coords p]
  exact hs

/-- The odd-even projected symbol has the sum of the folded shell
masses in its numerator, with the normalized half from the parity
projection and the original chiral propagators. -/
theorem planeTopHorizontalProjected_eq_alias (t : UnitAddTorus (Fin 2)) :
    let p := planeTopMomentumRepresentative t
    planeTopHorizontalProjected t =
      (1 - (topInnerAlias p : ℂ)) * Complex.I * (Real.sin p.1 : ℂ) /
        (2 * ((Real.sin p.1 : ℂ) ^ 2 + (Real.sin p.2 : ℂ) ^ 2)) := by
  dsimp only
  let p := planeTopMomentumRepresentative t
  change ((planeTopHorizontalSymbol t + (-1 : ℂ) * planeTopHorizontalSymbol (t + halfPeriodX)) / 2 +
      1 * ((planeTopHorizontalSymbol (t + halfPeriodY) +
        (-1 : ℂ) * planeTopHorizontalSymbol (t + halfPeriodY + halfPeriodX)) / 2)) / 2 = _
  simp only [planeTopHorizontalSymbol_radian, topHorizontalLift_eq]
  have hx₁ : Real.sin (planeTopMomentumRepresentative (t + halfPeriodX)).1 =
      -Real.sin p.1 := by
    simpa [planeTopMomentumRepresentative, p, halfPeriodX, Pi.add_apply] using radian_half_sine (t 0)
  have hx₂ : Real.sin (planeTopMomentumRepresentative (t + halfPeriodX)).2 =
      Real.sin p.2 := by simp [planeTopMomentumRepresentative, p, halfPeriodX, Pi.add_apply]
  have hy₁ : Real.sin (planeTopMomentumRepresentative (t + halfPeriodY)).1 =
      Real.sin p.1 := by simp [planeTopMomentumRepresentative, p, halfPeriodY, Pi.add_apply]
  have hy₂ : Real.sin (planeTopMomentumRepresentative (t + halfPeriodY)).2 =
      -Real.sin p.2 := by
    simpa [planeTopMomentumRepresentative, p, halfPeriodY, Pi.add_apply] using radian_half_sine (t 1)
  obtain ⟨hxy₁, hxy₂⟩ := halfPeriodXY_apply t
  have hz₁ : Real.sin (planeTopMomentumRepresentative (t + halfPeriodY + halfPeriodX)).1 =
      -Real.sin p.1 := by
    simpa only [planeTopMomentumRepresentative, p, hxy₁] using radian_half_sine (t 0)
  have hz₂ : Real.sin (planeTopMomentumRepresentative (t + halfPeriodY + halfPeriodX)).2 =
      -Real.sin p.2 := by
    simpa only [planeTopMomentumRepresentative, p, hxy₂] using radian_half_sine (t 1)
  rw [hx₁, hx₂, hy₁, hy₂, hz₁, hz₂]
  simp only [Complex.ofReal_neg, neg_sq]
  dsimp only [p]
  have hs := congrArg (fun r : ℝ => (r : ℂ)) (planeTopHalfShell_sum t)
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one] at hs
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
  linear_combination
    ((2 : ℂ)⁻¹ * Complex.I * (Real.sin (planeTopMomentumRepresentative t).1 : ℂ) *
      (((Real.sin (planeTopMomentumRepresentative t).1 : ℂ) ^ 2 +
        (Real.sin (planeTopMomentumRepresentative t).2 : ℂ) ^ 2)⁻¹)) * hs

/-- Squaring the projected symbol gives a real function of the
folded shell mass and the two sine squares. -/
theorem planeTopHorizontalProjected_norm_sq (t : UnitAddTorus (Fin 2)) :
    let p := planeTopMomentumRepresentative t
    ‖planeTopHorizontalProjected t‖ ^ 2 =
      ((1 - topInnerAlias p) * Real.sin p.1 /
        (2 * (Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2))) ^ 2 := by
  dsimp only
  let p := planeTopMomentumRepresentative t
  have h : planeTopHorizontalProjected t =
      (((1 - topInnerAlias p) * Real.sin p.1 /
        (2 * (Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2)) : ℝ) : ℂ) * Complex.I := by
    rw [planeTopHorizontalProjected_eq_alias]
    simp only [p, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  rw [h, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end TiltedIsing.Impl.Reference.GMT17Native
