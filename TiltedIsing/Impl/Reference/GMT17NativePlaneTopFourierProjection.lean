-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopFourier
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopTableCorrelation
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopLineRotation
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

/-! # Parity projection and the horizontal two-line correlation

Translation by a half period multiplies a Fourier coefficient by its
parity sign. Applying the odd projection in the first coordinate and
the even projection in the second retains the physical horizontal
line. Parseval then evaluates each even-displacement correlation.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open MeasureTheory UnitAddTorus

noncomputable local instance topUnitCircleMeasureSpace : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance topUnitCircleHaar : Measure.IsAddHaarMeasure
    (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance topUnitCircleProbability : IsProbabilityMeasure
    (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private abbrev MomentumTorus := UnitAddTorus (Fin 2)

private noncomputable def halfPeriodX : MomentumTorus :=
  ![((1 / 2 : ℝ) : UnitAddCircle), 0]

private noncomputable def halfPeriodY : MomentumTorus :=
  ![0, ((1 / 2 : ℝ) : UnitAddCircle)]

private theorem fourier_half (n : ℤ) :
    fourier n ((1 / 2 : ℝ) : UnitAddCircle) = if n % 2 = 0 then 1 else -1 := by
  rw [fourier_coe_apply, Complex.ofReal_one]
  have h : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((↑(1 / 2 : ℝ)) : ℂ) / 1 =
      (n : ℂ) * ((Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [h, Complex.exp_int_mul, Complex.exp_pi_mul_I, neg_one_zpow_eq_ite]
  simp only [Int.even_iff]

private theorem mFourier_halfPeriodX (n : Fin 2 → ℤ) :
    mFourier n halfPeriodX = if n 0 % 2 = 0 then 1 else -1 := by
  simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, halfPeriodX,
    Matrix.cons_val_zero, Matrix.cons_val_one, fourier_eval_zero, mul_one]
  exact fourier_half _

private theorem mFourier_halfPeriodY (n : Fin 2 → ℤ) :
    mFourier n halfPeriodY = if n 1 % 2 = 0 then 1 else -1 := by
  simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, halfPeriodY,
    Matrix.cons_val_zero, Matrix.cons_val_one, fourier_eval_zero, one_mul]
  exact fourier_half _

private theorem mFourier_add_argument (n : Fin 2 → ℤ) (t a : MomentumTorus) :
    mFourier n (t + a) = mFourier n t * mFourier n a := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, zsmul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

private theorem mFourierCoeff_translate (F : MomentumTorus → ℂ)
    (n : Fin 2 → ℤ) (a : MomentumTorus) :
    mFourierCoeff (fun t => F (t + a)) n =
      mFourier n a * mFourierCoeff F n := by
  have h (t : MomentumTorus) :
      mFourier (-n) t * F (t + a) =
        mFourier n a * (mFourier (-n) (t + a) * F (t + a)) := by
    have ha : mFourier n a * mFourier (-n) a = 1 := by
      rw [← mFourier_add, add_neg_cancel, mFourier_zero, ContinuousMap.one_apply]
    rw [mFourier_add_argument]
    linear_combination -(mFourier (-n) t * F (t + a)) * ha
  simp only [mFourierCoeff, smul_eq_mul]
  calc
    _ = ∫ t, mFourier n a * (mFourier (-n) (t + a) * F (t + a)) :=
      integral_congr_ae (Filter.Eventually.of_forall h)
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      exact integral_add_right_eq_self (fun t : MomentumTorus => mFourier (-n) t * F t) a

private noncomputable def projectHalfPeriod (a : MomentumTorus) (sign : ℂ)
    (F : C(MomentumTorus, ℂ)) : C(MomentumTorus, ℂ) :=
  ⟨fun t => (F t + sign * F (t + a)) / 2, by fun_prop⟩

private theorem projectHalfPeriod_coeff (a : MomentumTorus) (sign : ℂ)
    (F : C(MomentumTorus, ℂ)) (n : Fin 2 → ℤ) :
    mFourierCoeff (projectHalfPeriod a sign F) n =
      ((1 + sign * mFourier n a) / 2) * mFourierCoeff F n := by
  have h₁ : Integrable (fun t => mFourier (-n) t * F t) :=
    ((mFourier (-n)).continuous.mul F.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hc₂ : Continuous (fun t => mFourier (-n) t * F (t + a)) := by fun_prop
  have h₂ : Integrable (fun t => mFourier (-n) t * F (t + a)) :=
    hc₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := mFourierCoeff_translate F n a
  simp only [mFourierCoeff, smul_eq_mul] at h ⊢
  change (∫ t, mFourier (-n) t * ((F t + sign * F (t + a)) / 2)) = _
  simp_rw [← mul_div_assoc, mul_add, mul_left_comm (mFourier (-n) _) sign]
  rw [integral_div, integral_add h₁ (h₂.const_mul _), integral_const_mul, h]
  ring

/-- The odd-even projection of the horizontal top-shell symbol. -/
noncomputable def planeTopHorizontalProjected : C(UnitAddTorus (Fin 2), ℂ) :=
  projectHalfPeriod halfPeriodY 1
    (projectHalfPeriod halfPeriodX (-1) planeTopHorizontalSymbol)

/-- Precisely the odd-even physical coefficients survive. -/
theorem planeTopHorizontalProjected_coeff (x : Fin 2 → ℤ) :
    mFourierCoeff planeTopHorizontalProjected x =
      if x 0 % 2 = 1 ∧ x 1 % 2 = 0 then planeTopPhysicalLine (x 0, x 1) else 0 := by
  rw [planeTopHorizontalProjected, projectHalfPeriod_coeff, projectHalfPeriod_coeff,
    mFourier_halfPeriodX, mFourier_halfPeriodY]
  have h₀ : x 0 % 2 = 0 ∨ x 0 % 2 = 1 := by omega
  have h₁ : x 1 % 2 = 0 ∨ x 1 % 2 = 1 := by omega
  rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁ <;>
    norm_num [h₀, h₁, planeTopHorizontalSymbol_coeff_on_horizontal]

private theorem mFourierCoeff_mul_mFourier (F : C(MomentumTorus, ℂ)) (d x : Fin 2 → ℤ) :
    mFourierCoeff (mFourier d * F : C(MomentumTorus, ℂ)) x =
      mFourierCoeff F (x - d) := by
  simp only [mFourierCoeff, smul_eq_mul, ContinuousMap.mul_apply, ← mul_assoc,
    ← mFourier_add, show -(x - d) = -x + d by abel]

/-- Each even displacement of the horizontal correlation has a
normalized Haar integral with the corresponding Fourier character. -/
theorem planeTopHorizontalCorrelation_hasSum (d : Position)
    (hd₁ : d.1 % 2 = 0) (hd₂ : d.2 % 2 = 0) :
    HasSum (planeTopCorrelationTerm (1, 0) d)
      (∫ t, mFourier (![d.1, d.2] : Fin 2 → ℤ) t *
        (star (planeTopHorizontalProjected t) * planeTopHorizontalProjected t)) := by
  let F := planeTopHorizontalProjected
  let G : C(MomentumTorus, ℂ) := mFourier (![d.1, d.2] : Fin 2 → ℤ) * F
  have hf := F.coeFn_toLp (p := 2) (𝕜 := ℂ) (volume : Measure MomentumTorus)
  have hg := G.coeFn_toLp (p := 2) (𝕜 := ℂ) (volume : Measure MomentumTorus)
  have h := hasSum_prod_mFourierCoeff (F.toLp 2 volume ℂ) (G.toLp 2 volume ℂ)
  simp only [mFourierCoeff_toLp] at h
  change HasSum (fun x => star (mFourierCoeff F x) * mFourierCoeff G x)
    (∫ t : MomentumTorus, star (F.toLp 2 volume ℂ t) * G.toLp 2 volume ℂ t) at h
  have hI : (∫ t : MomentumTorus, star (F.toLp 2 volume ℂ t) * G.toLp 2 volume ℂ t) =
      ∫ t, mFourier (![d.1, d.2] : Fin 2 → ℤ) t *
        (star (F t) * F t) := by
    apply integral_congr_ae
    filter_upwards [hf, hg] with t hft hgt
    rw [show F.toLp 2 volume ℂ t = F t from hft,
      show G.toLp 2 volume ℂ t = G t from hgt]
    simp only [G, ContinuousMap.mul_apply]
    ring
  rw [hI] at h
  apply ((finTwoArrowEquiv ℤ).hasSum_iff (f := planeTopCorrelationTerm (1, 0) d)).mp
  refine h.congr_fun fun x => ?_
  symm
  change star (mFourierCoeff F x) * mFourierCoeff G x =
    planeTopCorrelationTerm (1, 0) d (x 0, x 1)
  dsimp only [G, F]
  rw [mFourierCoeff_mul_mFourier, planeTopHorizontalProjected_coeff,
    planeTopHorizontalProjected_coeff, planeTopCorrelationTerm]
  change (star (if x 0 % 2 = 1 ∧ x 1 % 2 = 0 then _ else 0)) *
    (if (x 0 - d.1) % 2 = 1 ∧ (x 1 - d.2) % 2 = 0 then _ else 0) = _
  simp only [Prod.mk.injEq]
  have h₁ : (x 0 - d.1) % 2 = x 0 % 2 := by omega
  have h₂ : (x 1 - d.2) % 2 = x 1 % 2 := by omega
  rw [h₁, h₂]
  split_ifs with hx
  · rw [planeTopPhysicalLine_star_of_horizontal _ hx]
    rfl
  · simp

end TiltedIsing.Impl.Reference.GMT17Native
