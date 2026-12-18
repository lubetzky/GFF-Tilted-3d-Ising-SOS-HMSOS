-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopFourierProjection
public import TiltedIsing.Impl.RG.InfraredCovarianceTorusReconstruction
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopPairedTable
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopLineRotation
import Mathlib.Tactic

/-! # Fourier multiplier of the signed two-cross table

The real horizontal correlations pair the character of the translating
vector with the square of the projected symbol. In the signed table
the cosine factors combine to a product of horizontal sine square and
vertical cosine square.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open MeasureTheory UnitAddTorus TiltedIsing.Impl.RG

noncomputable local instance topPairedUnitCircleMeasureSpace : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance topPairedUnitCircleHaar : Measure.IsAddHaarMeasure
    (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance topPairedUnitCircleProbability : IsProbabilityMeasure
    (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The central momentum coordinates in radians. -/
noncomputable def planeTopMomentumRepresentative (t : UnitAddTorus (Fin 2)) : ℝ × ℝ :=
  (2 * Real.pi * infraredCentralRep (t 0), 2 * Real.pi * infraredCentralRep (t 1))

private theorem topPaired_torus_character_re (d : Position) (t : UnitAddTorus (Fin 2)) :
    (mFourier (![d.1, d.2] : Fin 2 → ℤ) t).re =
      Real.cos ((planeTopMomentumRepresentative t).1 * d.1 +
        (planeTopMomentumRepresentative t).2 * d.2) := by
  let q (i : Fin 2) := infraredCentralRep (t i)
  have ht : (fun i => (q i : UnitAddCircle)) = t := by
    funext i
    exact (AddCircle.equivIoc 1 (-(1 / 2 : ℝ))).symm_apply_apply (t i)
  have h : mFourier (![d.1, d.2] : Fin 2 → ℤ) (fun i => (q i : UnitAddCircle)) =
      Complex.exp (((planeTopMomentumRepresentative t).1 * (d.1 : ℝ) +
        (planeTopMomentumRepresentative t).2 * (d.2 : ℝ) : ℝ) * Complex.I) := by
    simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, fourier_coe_apply, ← Complex.exp_add, planeTopMomentumRepresentative]
    congr 1
    dsimp only [q]
    push_cast
    ring
  rw [ht, Complex.exp_ofReal_mul_I] at h
  rw [h]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]

private theorem topHorizontalCorrelation_real (d : Position)
    (hd₁ : d.1 % 2 = 0) (hd₂ : d.2 % 2 = 0) :
    star (∑' x, planeTopCorrelationTerm (1, 0) d x) =
      ∑' x, planeTopCorrelationTerm (1, 0) d x := by
  change Complex.conjCLE.toContinuousLinearMap (∑' x, planeTopCorrelationTerm (1, 0) d x) = _
  rw [Complex.conjCLE.toContinuousLinearMap.map_tsum
    ((planeTopCorrelationTerm_norm_summable (1, 0) d).of_norm)]
  apply tsum_congr
  intro x
  by_cases hx : x.1 % 2 = 1 ∧ x.2 % 2 = 0
  · have hxd : (x - d).1 % 2 = 1 ∧ (x - d).2 % 2 = 0 := by
      simp only [Prod.fst_sub, Prod.snd_sub]
      omega
    rw [planeTopCorrelationTerm, if_pos (Prod.ext hx.1 hx.2)]
    simp only [Complex.conjCLE_apply, ContinuousLinearEquiv.coe_coe, map_mul]
    exact congrArg₂ (· * ·) (planeTopPhysicalLine_star_of_horizontal x hx)
      (planeTopPhysicalLine_star_of_horizontal (x - d) hxd)
  · have hne : (x.1 % 2, x.2 % 2) ≠ ((1, 0) : Position) :=
      fun h => hx ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    rw [planeTopCorrelationTerm, ite_eq_right hne]
    simp

private noncomputable def topHorizontalCorrelationIntegrand (d : Position)
    (t : UnitAddTorus (Fin 2)) : ℝ :=
  (mFourier (![d.1, d.2] : Fin 2 → ℤ) t).re * ‖planeTopHorizontalProjected t‖ ^ 2

private theorem topHorizontalCorrelationIntegrand_integrable (d : Position) :
    Integrable (topHorizontalCorrelationIntegrand d) := by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  unfold topHorizontalCorrelationIntegrand
  fun_prop

private theorem topHorizontalCorrelation_eq_integral (d : Position)
    (hd₁ : d.1 % 2 = 0) (hd₂ : d.2 % 2 = 0) :
    (∑' x, planeTopCorrelationTerm (1, 0) d x) =
      ((∫ t, topHorizontalCorrelationIntegrand d t : ℝ) : ℂ) := by
  let H := ∑' x, planeTopCorrelationTerm (1, 0) d x
  have h := (planeTopHorizontalCorrelation_hasSum d hd₁ hd₂).tsum_eq
  have hnorm (z : ℂ) : star z * z = (‖z‖ ^ 2 : ℝ) := by
    rw [← starRingEnd_apply, Complex.conj_mul', Complex.ofReal_pow]
  simp_rw [hnorm] at h
  have hcont : Continuous (fun t : UnitAddTorus (Fin 2) =>
      mFourier (![d.1, d.2] : Fin 2 → ℤ) t *
        (↑(‖planeTopHorizontalProjected t‖ ^ 2 : ℝ) : ℂ)) := by fun_prop
  have hi := hcont.integrable_of_hasCompactSupport
    (μ := (volume : Measure (UnitAddTorus (Fin 2)))) (HasCompactSupport.of_compactSpace _)
  have hr := (congrArg Complex.re h).trans (integral_re hi).symm
  have him : H.im = 0 := by
    have he := congrArg Complex.im (topHorizontalCorrelation_real d hd₁ hd₂)
    change (star H).im = H.im at he
    rw [← starRingEnd_apply, Complex.conj_im] at he
    linarith
  apply Complex.ext
  · change H.re = (∫ t, topHorizontalCorrelationIntegrand d t)
    simpa only [H, topHorizontalCorrelationIntegrand, RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero] using hr
  · simpa only [Complex.ofReal_im] using him

/-- The full two-cross table is the normalized Haar integral of the
horizontal projected square against its signed trigonometric weight. -/
theorem topPairedSignTable_eq_torusIntegral :
    (1 / (2 * 16 ^ 2) : ℂ) *
        (topPairedSignTable.map (fun dc =>
          (dc.2 : ℂ) * ∑' x, planeTopCorrelationTerm dc.1.1 dc.1.2 x)).sum =
      ((∫ t : UnitAddTorus (Fin 2),
        (-1 / 2 : ℝ) *
          Real.sin (planeTopMomentumRepresentative t).1 ^ 2 *
          Real.cos (planeTopMomentumRepresentative t).2 ^ 2 *
          ‖planeTopHorizontalProjected t‖ ^ 2 : ℝ) : ℂ) := by
  rw [topPairedSignTable_eq_horizontal]
  dsimp only
  have he (d : Position) (h₁ : d.1 % 2 = 0) (h₂ : d.2 % 2 = 0) :=
    topHorizontalCorrelation_eq_integral d h₁ h₂
  rw [he (0, 0) (by decide) (by decide), he (-2, 0) (by decide) (by decide),
    he (0, -2) (by decide) (by decide), he (-2, 2) (by decide) (by decide),
    he (-2, -2) (by decide) (by decide)]
  norm_cast
  rw [show (1 / 8 : ℂ) = ((1 / 8 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_mul, Complex.ofReal_inj]
  let g := topHorizontalCorrelationIntegrand
  have hg (d : Position) : Integrable (g d) := topHorizontalCorrelationIntegrand_integrable d
  change (1 / 8 : ℝ) * (-(∫ t, g (0, 0) t) + (∫ t, g (-2, 0) t) - (∫ t, g (0, -2) t) +
    (∫ t, g (-2, 2) t) / 2 + (∫ t, g (-2, -2) t) / 2) = _
  have hneg : Integrable (fun t => -g (0, 0) t) := (hg (0, 0)).neg
  have hsum : Integrable (fun t => -g (0, 0) t + g (-2, 0) t) := hneg.add (hg (-2, 0))
  have hsub : Integrable (fun t => -g (0, 0) t + g (-2, 0) t - g (0, -2) t) :=
    hsum.sub (hg (0, -2))
  have hdiag₁ : Integrable (fun t => g (-2, 2) t / 2) := (hg (-2, 2)).div_const 2
  have hdiag₂ : Integrable (fun t => g (-2, -2) t / 2) := (hg (-2, -2)).div_const 2
  have hprev : Integrable (fun t => -g (0, 0) t + g (-2, 0) t - g (0, -2) t +
      g (-2, 2) t / 2) := hsub.add hdiag₁
  rw [← integral_neg, ← integral_add hneg (hg (-2, 0)),
    ← integral_sub hsum (hg (0, -2)),
    ← integral_div 2 (g (-2, 2)), ← integral_add hsub hdiag₁,
    ← integral_div 2 (g (-2, -2)), ← integral_add hprev hdiag₂, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [g, topHorizontalCorrelationIntegrand]
  rw [topPaired_torus_character_re (0, 0) t, topPaired_torus_character_re (-2, 0) t,
    topPaired_torus_character_re (0, -2) t, topPaired_torus_character_re (-2, 2) t,
    topPaired_torus_character_re (-2, -2) t]
  norm_num only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, mul_zero, zero_add, add_zero,
    Real.cos_zero, Rat.cast_divInt, Int.cast_negSucc, Int.reduceNeg]
  let X := (planeTopMomentumRepresentative t).1
  let Y := (planeTopMomentumRepresentative t).2
  have hc₁ : Real.cos (X * -2) = Real.cos (2 * X) := by
    rw [show X * -2 = -(2 * X) by ring, Real.cos_neg]
  have hc₂ : Real.cos (Y * -2) = Real.cos (2 * Y) := by
    rw [show Y * -2 = -(2 * Y) by ring, Real.cos_neg]
  have hcp : Real.cos (X * -2 + Y * 2) = Real.cos (2 * X - 2 * Y) := by
    rw [show X * -2 + Y * 2 = -(2 * X - 2 * Y) by ring, Real.cos_neg]
  have hcm : Real.cos (X * -2 + Y * -2) = Real.cos (2 * X + 2 * Y) := by
    rw [show X * -2 + Y * -2 = -(2 * X + 2 * Y) by ring, Real.cos_neg]
  rw [hc₁, hc₂, hcp, hcm]
  linear_combination (‖planeTopHorizontalProjected t‖ ^ 2 / 8) *
    topPairedHorizontal_cosineMultiplier X Y

end TiltedIsing.Impl.Reference.GMT17Native
