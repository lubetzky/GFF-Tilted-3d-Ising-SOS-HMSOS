-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic

/-!
# Explicit rectangle Dirichlet sine modes

The spatial modes specified for the spectral norm in §6.2 [`sec:transfer-criteria`].
Positive frequencies are indexed by `ℕ`, with physical frequency `n + 1`.
-/

@[expose] public section

open MeasureTheory Real
open scoped BigOperators

namespace TiltedIsing.Impl

/-- Affine change from a nondegenerate interval to the unit interval. -/
theorem integral_interval_unitChange (a b : ℝ) (hab : a < b) (f : ℝ → ℝ) :
    (∫ x in a..b, f ((x - a) / (b - a))) =
      (b - a) * ∫ t in (0 : ℝ)..1, f t := by
  have hne : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  have harg (x : ℝ) : (x - a) / (b - a) = (b - a)⁻¹ * x + (-a / (b - a)) := by ring
  simp_rw [harg]
  rw [intervalIntegral.integral_comp_mul_add _ (inv_ne_zero hne)]
  have hzero : (b - a)⁻¹ * a + -a / (b - a) = 0 := by ring
  have hone : (b - a)⁻¹ * b + -a / (b - a) = 1 := by field_simp; ring
  rw [hzero, hone, inv_inv, smul_eq_mul]

/-- Nonzero integer cosine frequencies integrate to zero over the unit interval. -/
theorem integral_cos_int_pi (n : ℤ) (hn : n ≠ 0) :
    (∫ t in (0 : ℝ)..1, cos ((n : ℝ) * π * t)) = 0 := by
  have hne : (n : ℝ) * π ≠ 0 := mul_ne_zero (by exact_mod_cast hn) pi_ne_zero
  rw [intervalIntegral.integral_comp_mul_left _ hne, integral_cos]
  simp [Real.sin_int_mul_pi]

/-- Unit-interval sine orthogonality, before normalization. -/
theorem integral_unit_sine_mul (n m : ℕ) :
    (∫ t in (0 : ℝ)..1, sin (π * (n + 1) * t) * sin (π * (m + 1) * t)) =
      if n = m then (1 / 2 : ℝ) else 0 := by
  have hc (j : ℤ) (hj : j ≠ 0) :
      (∫ t in (0 : ℝ)..1, cos ((j : ℝ) * π * t)) = 0 := integral_cos_int_pi j hj
  have hpoint (t : ℝ) : sin (π * (n + 1) * t) * sin (π * (m + 1) * t) =
      (cos (((n : ℝ) - m) * π * t) - cos (((n : ℝ) + m + 2) * π * t)) / 2 := by
    rw [show ((n : ℝ) - m) * π * t = π * (n + 1) * t - π * (m + 1) * t by ring,
      show ((n : ℝ) + m + 2) * π * t = π * (n + 1) * t + π * (m + 1) * t by ring,
      cos_sub, cos_add]
    ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub
      ((show Continuous (fun t : ℝ => cos (((n : ℝ) - m) * π * t)) by fun_prop).intervalIntegrable 0 1)
      ((show Continuous (fun t : ℝ => cos (((n : ℝ) + m + 2) * π * t)) by fun_prop).intervalIntegrable 0 1)]
  have hsum : (∫ t in (0 : ℝ)..1, cos (((n : ℝ) + m + 2) * π * t)) = 0 := by
    convert hc ((n : ℤ) + m + 2) (by omega) using 1 <;> push_cast <;> rfl
  rw [hsum, sub_zero]
  split_ifs with h
  · subst m
    simp
  · have hdif : (∫ t in (0 : ℝ)..1, cos (((n : ℝ) - m) * π * t)) = 0 := by
      convert hc ((n : ℤ) - m) (by omega) using 1 <;> push_cast <;> rfl
    rw [hdif, zero_div]

/-- Normalized Dirichlet sine mode on `(a,b)`; §6.2 [`sec:transfer-criteria`], explicit basis convention.
The formula is defined on the whole line; window restrictions are stated separately. -/
noncomputable def intervalSineMode (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  √(2 / (b - a)) * sin (π * (n + 1) * ((x - a) / (b - a)))

/-- The sine formula is continuous on the whole line. -/
theorem continuous_intervalSineMode (a b : ℝ) (n : ℕ) :
    Continuous (intervalSineMode a b n) := by
  unfold intervalSineMode
  fun_prop

/-- The sine modes vanish at both interval endpoints. -/
theorem intervalSineMode_endpoints (a b : ℝ) (n : ℕ) :
    intervalSineMode a b n a = 0 ∧ intervalSineMode a b n b = 0 := by
  constructor
  · simp [intervalSineMode]
  · by_cases h : b - a = 0
    · simp [intervalSineMode, h]
    · simp only [intervalSineMode, div_self h, mul_one]
      rw [mul_comm π, show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; rfl,
        sin_nat_mul_pi, mul_zero]

/-- The normalized sine modes are orthonormal for Lebesgue measure on an interval. -/
theorem integral_intervalSineMode_mul (a b : ℝ) (hab : a < b) (n m : ℕ) :
    (∫ x in a..b, intervalSineMode a b n x * intervalSineMode a b m x) =
      if n = m then 1 else 0 := by
  have hpoint (x : ℝ) : intervalSineMode a b n x * intervalSineMode a b m x =
      (2 / (b - a)) * (sin (π * (n + 1) * ((x - a) / (b - a))) *
        sin (π * (m + 1) * ((x - a) / (b - a)))) := by
    unfold intervalSineMode
    have hs := Real.sq_sqrt (show 0 ≤ 2 / (b - a) by positivity)
    calc
      _ = (√(2 / (b - a))) ^ 2 *
        (sin (π * (n + 1) * ((x - a) / (b - a))) *
          sin (π * (m + 1) * ((x - a) / (b - a)))) := by ring
      _ = _ := by rw [hs]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_const_mul, integral_interval_unitChange a b hab
      (fun t => sin (π * (n + 1) * t) * sin (π * (m + 1) * t)),
    integral_unit_sine_mul]
  split_ifs <;> field_simp [ne_of_gt (sub_pos.mpr hab)] <;> ring


/-- A bounded nondegenerate rectangle with endpoints `lower` and `upper`, as in
§6.2 [`sec:transfer-criteria`]. We use the half-open representative, which has the same
Lebesgue `L²` space as the open rectangle. -/
structure CorrectionRectangle where
  lower : ℝ × ℝ
  upper : ℝ × ℝ
  width_pos : lower.1 < upper.1
  height_pos : lower.2 < upper.2

namespace CorrectionRectangle

/-- The half-open spatial window. -/
def window (U : CorrectionRectangle) : Set (ℝ × ℝ) :=
  Set.Ioc U.lower.1 U.upper.1 ×ˢ Set.Ioc U.lower.2 U.upper.2

/-- Lebesgue measure on the rectangle. -/
noncomputable def measure (U : CorrectionRectangle) : Measure (ℝ × ℝ) :=
  volume.restrict U.window

/-- The explicit normalized two-dimensional Dirichlet sine modes in §6.2 [`sec:transfer-criteria`]. -/
noncomputable def sineMode (U : CorrectionRectangle) (j : ℕ × ℕ) (x : ℝ × ℝ) : ℝ :=
  intervalSineMode U.lower.1 U.upper.1 j.1 x.1 *
    intervalSineMode U.lower.2 U.upper.2 j.2 x.2

/-- The corresponding positive Dirichlet eigenvalue. -/
noncomputable def eigenvalue (U : CorrectionRectangle) (j : ℕ × ℕ) : ℝ :=
  (π * (j.1 + 1) / (U.upper.1 - U.lower.1)) ^ 2 +
    (π * (j.2 + 1) / (U.upper.2 - U.lower.2)) ^ 2

theorem measurableSet_window (U : CorrectionRectangle) : MeasurableSet U.window :=
  measurableSet_Ioc.prod measurableSet_Ioc

theorem volume_window (U : CorrectionRectangle) :
    volume U.window = ENNReal.ofReal
      ((U.upper.1 - U.lower.1) * (U.upper.2 - U.lower.2)) := by
  rw [window, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
    ENNReal.ofReal_mul (sub_pos.mpr U.width_pos).le]

instance (U : CorrectionRectangle) : IsFiniteMeasure U.measure :=
  ⟨by simp [measure, U.volume_window]⟩

theorem continuous_sineMode (U : CorrectionRectangle) (j : ℕ × ℕ) :
    Continuous (U.sineMode j) := by
  exact ((continuous_intervalSineMode _ _ _).comp continuous_fst).mul
    ((continuous_intervalSineMode _ _ _).comp continuous_snd)

theorem sineMode_bound (U : CorrectionRectangle) (j : ℕ × ℕ) (x : ℝ × ℝ) :
    ‖U.sineMode j x‖ ≤
      √(2 / (U.upper.1 - U.lower.1)) * √(2 / (U.upper.2 - U.lower.2)) := by
  have hs (a b : ℝ) (n : ℕ) (t : ℝ) : ‖intervalSineMode a b n t‖ ≤ √(2 / (b - a)) := by
    rw [intervalSineMode, norm_mul, Real.norm_of_nonneg (sqrt_nonneg _)]
    exact mul_le_of_le_one_right (sqrt_nonneg _) (by simpa [Real.norm_eq_abs] using abs_sin_le_one _)
  rw [sineMode, norm_mul]
  exact mul_le_mul (hs _ _ _ _) (hs _ _ _ _) (norm_nonneg _) (sqrt_nonneg _)

theorem memLp_sineMode (U : CorrectionRectangle) (j : ℕ × ℕ) :
    MemLp (U.sineMode j) 2 U.measure := by
  exact MemLp.of_bound (U.continuous_sineMode j).aestronglyMeasurable _
    (.of_forall (U.sineMode_bound j))

/-- Integral orthonormality of the explicit product sine modes. -/
theorem integral_sineMode_mul (U : CorrectionRectangle) (i j : ℕ × ℕ) :
    (∫ x, U.sineMode i x * U.sineMode j x ∂U.measure) = if i = j then 1 else 0 := by
  have hp (x : ℝ × ℝ) : U.sineMode i x * U.sineMode j x =
      (intervalSineMode U.lower.1 U.upper.1 i.1 x.1 *
        intervalSineMode U.lower.1 U.upper.1 j.1 x.1) *
      (intervalSineMode U.lower.2 U.upper.2 i.2 x.2 *
        intervalSineMode U.lower.2 U.upper.2 j.2 x.2) := by
    unfold sineMode
    ring
  simp_rw [hp]
  rw [measure, window, Measure.volume_eq_prod, setIntegral_prod_mul
      (fun x => intervalSineMode U.lower.1 U.upper.1 i.1 x *
        intervalSineMode U.lower.1 U.upper.1 j.1 x)
      (fun y => intervalSineMode U.lower.2 U.upper.2 i.2 y *
        intervalSineMode U.lower.2 U.upper.2 j.2 y),
    ← intervalIntegral.integral_of_le U.width_pos.le,
    ← intervalIntegral.integral_of_le U.height_pos.le,
    integral_intervalSineMode_mul _ _ U.width_pos,
    integral_intervalSineMode_mul _ _ U.height_pos]
  by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2 = j.2 <;> simp_all [Prod.ext_iff]

/-- The sine modes as elements of the actual Lebesgue `L²` space of the rectangle. -/
noncomputable def sineLp (U : CorrectionRectangle) (j : ℕ × ℕ) : Lp ℝ 2 U.measure :=
  (U.memLp_sineMode j).toLp (U.sineMode j)

/-- The explicit sine family is orthonormal in `L²(U)`. -/
theorem orthonormal_sineLp (U : CorrectionRectangle) : Orthonormal ℝ U.sineLp := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [L2.inner_def]
  calc
    _ = ∫ x, U.sineMode i x * U.sineMode j x ∂U.measure := by
      apply integral_congr_ae
      filter_upwards [(U.memLp_sineMode i).coeFn_toLp, (U.memLp_sineMode j).coeFn_toLp]
        with x hi hj
      simp [sineLp, hi, hj, mul_comm]
    _ = _ := U.integral_sineMode_mul i j

theorem eigenvalue_pos (U : CorrectionRectangle) (j : ℕ × ℕ) : 0 < U.eigenvalue j := by
  have hw := sub_pos.mpr U.width_pos
  have hh := sub_pos.mpr U.height_pos
  unfold eigenvalue
  positivity


/-- A positive linear lower-bound constant for enumerating the Dirichlet spectrum. -/
noncomputable def spectralGrowth (U : CorrectionRectangle) : ℝ :=
  min ((π / (U.upper.1 - U.lower.1)) ^ 2)
    ((π / (U.upper.2 - U.lower.2)) ^ 2)

theorem spectralGrowth_pos (U : CorrectionRectangle) : 0 < U.spectralGrowth := by
  have hw := sub_pos.mpr U.width_pos
  have hh := sub_pos.mpr U.height_pos
  unfold spectralGrowth
  positivity

/-- Pairing the two positive frequencies enumerates all modes with a linear spectral
lower bound. Ordering the actual eigenvalues is unnecessary for the tail estimate. -/
theorem eigenvalue_unpair_lower_bound (U : CorrectionRectangle) (j : ℕ) :
    U.spectralGrowth * j ≤ U.eigenvalue (Nat.unpair j) := by
  let n := (Nat.unpair j).1
  let m := (Nat.unpair j).2
  have hp : (j : ℝ) ≤ ((max n m : ℕ) + 1 : ℝ) ^ 2 := by
    have h : j ≤ (max n m + 1) ^ 2 := by
      simpa [n, m] using (Nat.pair_lt_max_add_one_sq n m).le
    exact_mod_cast h
  have hleft : U.spectralGrowth ≤ (π / (U.upper.1 - U.lower.1)) ^ 2 := min_le_left _ _
  have hright : U.spectralGrowth ≤ (π / (U.upper.2 - U.lower.2)) ^ 2 := min_le_right _ _
  have hb₁ := mul_le_mul_of_nonneg_right hleft (sq_nonneg ((n : ℝ) + 1))
  have hb₂ := mul_le_mul_of_nonneg_right hright (sq_nonneg ((m : ℝ) + 1))
  have hg := mul_le_mul_of_nonneg_left hp U.spectralGrowth_pos.le
  have heq : U.eigenvalue (Nat.unpair j) =
      (π / (U.upper.1 - U.lower.1)) ^ 2 * ((n : ℝ) + 1) ^ 2 +
      (π / (U.upper.2 - U.lower.2)) ^ 2 * ((m : ℝ) + 1) ^ 2 := by
    unfold eigenvalue
    dsimp [n, m]
    ring
  rw [heq]
  rcases le_total n m with h | h
  · rw [max_eq_right h] at hg
    nlinarith [sq_nonneg (π / (U.upper.1 - U.lower.1))]
  · rw [max_eq_left h] at hg
    nlinarith [sq_nonneg (π / (U.upper.2 - U.lower.2))]

end CorrectionRectangle


end TiltedIsing.Impl

