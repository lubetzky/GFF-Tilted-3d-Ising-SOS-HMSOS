-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceFirstStepTie
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

import Mathlib.Tactic

/-!
# The analytic bulk source functional from the source-shell bounds

The proof of Theorem 5.34 [`thm:bulk-source-functional`]: "For `C|F|ρ_F < 1/2` and `ρ_F` below the first-step source radius, `eq:source-shell-pointwise` gives `|S_j(A)| ≤ 2^{-3j/4} Σ_{m≥1} (C|F|ρ_F)^m`. The ultraviolet Taylor series converges on the same polydisc, giving analyticity, termwise differentiation and `eq:source-infrared-tail`."

* `CoefficientRgSourceTaylorControl F Suv S`: Taylor kernels `W_{j,m}` of the
  scale terms `S_j` and `W^{UV}_m` of `S_UV`, with the bound
  `|W_{j,m}(e)| ≤ C^m 2^{-3j/4}` (the consequence of eq. (5.34) [`eq:source-shell-pointwise`]
  used in the proof, its spatial factor being at most one) and
  `|W^{UV}_m(e)| ≤ C^m` (the proof of Lemma 5.33 [`lem:source-shell-summability`]), the expansions on a source polydisc, and
  no `m = 0` term (§5.5.1 [`sec:bulk-sources`]).
* `CoefficientRgSourceTaylorControl.functional`: the output of
  `thm:bulk-source-functional` (`CoefficientRgFiniteSourceFunctional F`) with
  `ultraviolet = S_UV`, `scaleTerm = S` and `limit = S_UV + Σ_j S_j`. The
  analyticity is proved through an explicit convergent power series
  (`HasFPowerSeriesOnBall`), whose coefficients are the summed kernels
  `W^{UV}_m + Σ_j W_{j,m}`.
* `SourceShellSummabilityStatementAt`: `lem:source-shell-summability`
  (Lemma 5.33 [`lem:source-shell-summability`]) for the source-dependent recursion of
  `CoefficientRgSourceAction` built from the first step
  (`CoefficientRgSourceFirstStepTie`), and
  `sourceShellSummability_taylorControl`: it yields the Taylor control of every
  finite edge set, hence the functional
  (`coefficientRgSourceFunctional_of_sourceShellSummability`).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators NNReal ENNReal

noncomputable section

/-! ## Taylor sums and their multilinear maps -/

/-- The degree-`m` Taylor sum `Σ_{e : Fin m → F} c(e) ∏_i A(e_i)` of a source
kernel on a finite edge set (§5.5.1 [`sec:bulk-sources`]; sums restricted to the support). -/
def coefficientRgSourceTaylorSum {F : Finset CoefficientRgEdge} (m : ℕ)
    (c : (Fin m → F) → ℂ) (A : CoefficientRgFiniteSource F) : ℂ :=
  ∑ e : Fin m → F, c e * ∏ i, A (e i)

theorem norm_coefficientRgSourceTaylorSum_le {F : Finset CoefficientRgEdge} (m : ℕ)
    (c : (Fin m → F) → ℂ) (B : ℝ) (hc : ∀ e, ‖c e‖ ≤ B) (A : CoefficientRgFiniteSource F) :
    ‖coefficientRgSourceTaylorSum m c A‖ ≤ (F.card : ℝ) ^ m * B * ‖A‖ ^ m := by
  unfold coefficientRgSourceTaylorSum
  calc ‖∑ e : Fin m → F, c e * ∏ i, A (e i)‖
      ≤ ∑ e : Fin m → F, ‖c e * ∏ i, A (e i)‖ := norm_sum_le _ _
    _ ≤ ∑ _e : Fin m → F, B * ‖A‖ ^ m := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [norm_mul, norm_prod]
        have hB : 0 ≤ B := (norm_nonneg _).trans (hc e)
        have hp : ∏ i, ‖A (e i)‖ ≤ ‖A‖ ^ m := by
          calc ∏ i, ‖A (e i)‖ ≤ ∏ _i : Fin m, ‖A‖ :=
                Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
                  (fun i _ => norm_le_pi_norm A (e i))
            _ = ‖A‖ ^ m := by simp
        exact mul_le_mul (hc e) hp (Finset.prod_nonneg fun _ _ => norm_nonneg _) hB
    _ = (F.card : ℝ) ^ m * B * ‖A‖ ^ m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_coe, nsmul_eq_mul]
        push_cast
        ring

/-- A Taylor sum without a degree-zero term vanishes at zero source. -/
theorem coefficientRgSourceTaylorSum_zero {F : Finset CoefficientRgEdge} (m : ℕ)
    (c : (Fin m → F) → ℂ) (hc : m = 0 → ∀ e, c e = 0) :
    coefficientRgSourceTaylorSum m c 0 = 0 := by
  unfold coefficientRgSourceTaylorSum
  refine Finset.sum_eq_zero fun e _ => ?_
  rcases Nat.eq_zero_or_pos m with hm | hm
  · rw [hc hm e, zero_mul]
  · rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, hm⟩) (by simp), mul_zero]

/-- The continuous multilinear map `(A₁, …, A_m) ↦ Σ_e c(e) ∏_i A_i(e_i)`. -/
def coefficientRgSourceTaylorMultilinear {F : Finset CoefficientRgEdge} (m : ℕ)
    (c : (Fin m → F) → ℂ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin m => CoefficientRgFiniteSource F) ℂ :=
  ∑ e : Fin m → F, c e • (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin m) ℂ).compContinuousLinearMap
    (fun i => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : F => ℂ) (e i))

theorem coefficientRgSourceTaylorMultilinear_apply {F : Finset CoefficientRgEdge} (m : ℕ)
    (c : (Fin m → F) → ℂ) (v : Fin m → CoefficientRgFiniteSource F) :
    coefficientRgSourceTaylorMultilinear m c v = ∑ e : Fin m → F, c e * ∏ i, v i (e i) := by
  simp [coefficientRgSourceTaylorMultilinear,
    ContinuousMultilinearMap.mkPiAlgebra_apply]

theorem coefficientRgSourceTaylorMultilinear_apply_const {F : Finset CoefficientRgEdge}
    (m : ℕ) (c : (Fin m → F) → ℂ) (A : CoefficientRgFiniteSource F) :
    coefficientRgSourceTaylorMultilinear m c (fun _ => A) = coefficientRgSourceTaylorSum m c A :=
  coefficientRgSourceTaylorMultilinear_apply m c _

theorem norm_coefficientRgSourceTaylorMultilinear_le {F : Finset CoefficientRgEdge} (m : ℕ)
    (c : (Fin m → F) → ℂ) (B : ℝ) (hB : 0 ≤ B) (hc : ∀ e, ‖c e‖ ≤ B) :
    ‖coefficientRgSourceTaylorMultilinear m c‖ ≤ (F.card : ℝ) ^ m * B := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  rw [coefficientRgSourceTaylorMultilinear_apply]
  calc ‖∑ e : Fin m → F, c e * ∏ i, v i (e i)‖
      ≤ ∑ e : Fin m → F, ‖c e * ∏ i, v i (e i)‖ := norm_sum_le _ _
    _ ≤ ∑ _e : Fin m → F, B * ∏ i, ‖v i‖ := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [norm_mul, norm_prod]
        exact mul_le_mul (hc e)
          (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            (fun i _ => norm_le_pi_norm (v i) (e i)))
          (Finset.prod_nonneg fun _ _ => norm_nonneg _) hB
    _ = (F.card : ℝ) ^ m * B * ∏ i, ‖v i‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_coe, nsmul_eq_mul]
        push_cast
        ring

/-- A Taylor sum with summed coefficients is the sum of the Taylor sums. -/
theorem coefficientRgSourceTaylorSum_add_tsum {F : Finset CoefficientRgEdge} (m : ℕ)
    (u : (Fin m → F) → ℂ) (k : ℕ → (Fin m → F) → ℂ) (hk : ∀ e, Summable fun j => k j e)
    (A : CoefficientRgFiniteSource F) :
    coefficientRgSourceTaylorSum m (fun e => u e + ∑' j, k j e) A =
      coefficientRgSourceTaylorSum m u A + ∑' j, coefficientRgSourceTaylorSum m (k j) A := by
  unfold coefficientRgSourceTaylorSum
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Summable.tsum_finsetSum fun e _ => (hk e).mul_right _]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [tsum_mul_right]

/-! ## The ratio `2^{-3/4}` -/

/-- The ratio `q = 2^{-3/4}`, so that `2^{-3j/4} = q^j`. -/
def coefficientRgSourceRatio : ℝ := (2 : ℝ) ^ (-(3 : ℝ) / 4)

theorem coefficientRgSourceRatio_pos : 0 < coefficientRgSourceRatio :=
  Real.rpow_pos_of_pos two_pos _

theorem coefficientRgSourceRatio_lt_one : coefficientRgSourceRatio < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)

theorem two_rpow_neg_three_mul_div_four (j : ℕ) :
    (2 : ℝ) ^ (-(3 : ℝ) * j / 4) = coefficientRgSourceRatio ^ j := by
  unfold coefficientRgSourceRatio
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

/-! ## Taylor control and the functional -/

/-- **Taylor control of a source series** (the hypotheses used by the proof of Theorem 5.34 [`thm:bulk-source-functional`]): Taylor kernels `W_{j,m}` of the
scale terms and `W^{UV}_m` of the ultraviolet term on the finite edge set `F`,
with the bounds `|W_{j,m}| ≤ C^m 2^{-3j/4}` and `|W^{UV}_m| ≤ C^m` of
`lem:source-shell-summability` (eq. (5.34) [`eq:source-shell-pointwise`], its stretched
exponential factor being at most one; the initial kernels "obey the same
estimates with `j = 0`", the proof of Lemma 5.33 [`lem:source-shell-summability`]), no degree-zero term (`m ≥ 1`, §5.5.1 [`sec:bulk-sources`]),
and the Taylor expansions on the source polydisc of radius `r₀`. -/
structure CoefficientRgSourceTaylorControl (F : Finset CoefficientRgEdge)
    (Suv : CoefficientRgFiniteSource F → ℂ) (S : ℕ → CoefficientRgFiniteSource F → ℂ) where
  kernel : ℕ → (m : ℕ) → (Fin m → F) → ℂ
  uvKernel : (m : ℕ) → (Fin m → F) → ℂ
  C : ℝ
  C_pos : 0 < C
  r₀ : ℝ
  r₀_pos : 0 < r₀
  kernel_bound : ∀ j m e, ‖kernel j m e‖ ≤ C ^ m * (2 : ℝ) ^ (-(3 : ℝ) * j / 4)
  uvKernel_bound : ∀ m e, ‖uvKernel m e‖ ≤ C ^ m
  kernel_zero : ∀ j e, kernel j 0 e = 0
  uvKernel_zero : ∀ e, uvKernel 0 e = 0
  expansion : ∀ j (A : CoefficientRgFiniteSource F), ‖A‖ < r₀ →
    HasSum (fun m => coefficientRgSourceTaylorSum m (kernel j m) A) (S j A)
  uvExpansion : ∀ A : CoefficientRgFiniteSource F, ‖A‖ < r₀ →
    HasSum (fun m => coefficientRgSourceTaylorSum m (uvKernel m) A) (Suv A)

/-- The bulk source series `S_∞ = S_UV + Σ_j S_j` (Theorem 5.34 [`thm:bulk-source-functional`]). -/
def coefficientRgSourceSeriesLimit {F : Finset CoefficientRgEdge}
    (Suv : CoefficientRgFiniteSource F → ℂ) (S : ℕ → CoefficientRgFiniteSource F → ℂ)
    (A : CoefficientRgFiniteSource F) : ℂ :=
  Suv A + ∑' j, S j A

theorem coefficientRgSourceRatio_one_sub_inv_pos : 0 < (1 - coefficientRgSourceRatio)⁻¹ :=
  inv_pos.mpr (sub_pos.mpr coefficientRgSourceRatio_lt_one)

namespace CoefficientRgSourceTaylorControl

variable {F : Finset CoefficientRgEdge} {Suv : CoefficientRgFiniteSource F → ℂ}
  {S : ℕ → CoefficientRgFiniteSource F → ℂ} (h : CoefficientRgSourceTaylorControl F Suv S)

local notation "q" => coefficientRgSourceRatio

/-- The source radius `ρ_F = min(r₀, 1/(2C(|F|+1)))` (the proof of Theorem 5.34 [`thm:bulk-source-functional`]). -/
def radius : ℝ := min h.r₀ (1 / (2 * h.C * ((F.card : ℝ) + 1)))

theorem radius_pos : 0 < h.radius := by
  have hC := h.C_pos
  exact lt_min h.r₀_pos (by positivity)

theorem radius_le_r₀ : h.radius ≤ h.r₀ := min_le_left _ _

/-- `|F| C t ≤ 1/2` for `0 ≤ t ≤ ρ_F`. -/
theorem card_mul_C_mul_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ h.radius) :
    (F.card : ℝ) * h.C * t ≤ 1 / 2 := by
  have hC := h.C_pos
  have hN : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
  have h1 : t ≤ 1 / (2 * h.C * ((F.card : ℝ) + 1)) := ht.trans (min_le_right _ _)
  have hpos : 0 < ((F.card : ℝ) + 1) * h.C := by positivity
  calc (F.card : ℝ) * h.C * t ≤ ((F.card : ℝ) + 1) * h.C * t := by
        nlinarith [mul_nonneg hC.le ht0]
    _ ≤ ((F.card : ℝ) + 1) * h.C * (1 / (2 * h.C * ((F.card : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left h1 hpos.le
    _ = 1 / 2 := by field_simp

theorem taylor_norm_le (j m : ℕ) {A : CoefficientRgFiniteSource F} (hA : ‖A‖ ≤ h.radius) :
    ‖coefficientRgSourceTaylorSum m (h.kernel j m) A‖ ≤ q ^ j * (1 / 2) ^ m := by
  have hb := norm_coefficientRgSourceTaylorSum_le m (h.kernel j m) _
    (fun e => h.kernel_bound j m e) A
  rw [two_rpow_neg_three_mul_div_four] at hb
  have hx := h.card_mul_C_mul_le (norm_nonneg A) hA
  have hx0 : 0 ≤ (F.card : ℝ) * h.C * ‖A‖ :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h.C_pos.le) (norm_nonneg _)
  calc _ ≤ (F.card : ℝ) ^ m * (h.C ^ m * q ^ j) * ‖A‖ ^ m := hb
    _ = q ^ j * ((F.card : ℝ) * h.C * ‖A‖) ^ m := by ring
    _ ≤ q ^ j * (1 / 2) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx m)
          (pow_nonneg coefficientRgSourceRatio_pos.le j)

theorem uvTaylor_norm_le (m : ℕ) {A : CoefficientRgFiniteSource F} (hA : ‖A‖ ≤ h.radius) :
    ‖coefficientRgSourceTaylorSum m (h.uvKernel m) A‖ ≤ (1 / 2) ^ m := by
  have hb := norm_coefficientRgSourceTaylorSum_le m (h.uvKernel m) _
    (fun e => h.uvKernel_bound m e) A
  have hx := h.card_mul_C_mul_le (norm_nonneg A) hA
  have hx0 : 0 ≤ (F.card : ℝ) * h.C * ‖A‖ :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h.C_pos.le) (norm_nonneg _)
  calc _ ≤ (F.card : ℝ) ^ m * h.C ^ m * ‖A‖ ^ m := hb
    _ = ((F.card : ℝ) * h.C * ‖A‖) ^ m := by ring
    _ ≤ (1 / 2) ^ m := pow_le_pow_left₀ hx0 hx m

/-- `|S_j(A)| ≤ 2 · 2^{-3j/4}` on the polydisc `‖A‖ < ρ_F` (the proof of Theorem 5.34 [`thm:bulk-source-functional`]). -/
theorem scale_norm_le (j : ℕ) {A : CoefficientRgFiniteSource F} (hA : ‖A‖ < h.radius) :
    ‖S j A‖ ≤ 2 * q ^ j := by
  have hexp := h.expansion j A (hA.trans_le h.radius_le_r₀)
  rw [← hexp.tsum_eq]
  have := tsum_of_norm_bounded (hasSum_geometric_two.mul_left (q ^ j))
    fun m => h.taylor_norm_le j m hA.le
  linarith

/-- `|S_UV(A)| ≤ 2` on the polydisc. -/
theorem uv_norm_le {A : CoefficientRgFiniteSource F} (hA : ‖A‖ < h.radius) : ‖Suv A‖ ≤ 2 := by
  have hexp := h.uvExpansion A (hA.trans_le h.radius_le_r₀)
  rw [← hexp.tsum_eq]
  exact tsum_of_norm_bounded hasSum_geometric_two fun m => h.uvTaylor_norm_le m hA.le

theorem scale_summable {A : CoefficientRgFiniteSource F} (hA : ‖A‖ < h.radius) :
    Summable fun j => S j A :=
  Summable.of_norm_bounded
    ((summable_geometric_of_lt_one coefficientRgSourceRatio_pos.le
      coefficientRgSourceRatio_lt_one).mul_left 2)
    fun j => h.scale_norm_le j hA

/-- The summed Taylor coefficients `W^{UV}_m + Σ_j W_{j,m}`. -/
def coefficient (m : ℕ) (e : Fin m → F) : ℂ := h.uvKernel m e + ∑' j, h.kernel j m e

theorem kernel_summable (m : ℕ) (e : Fin m → F) : Summable fun j => h.kernel j m e :=
  Summable.of_norm_bounded
    ((summable_geometric_of_lt_one coefficientRgSourceRatio_pos.le
      coefficientRgSourceRatio_lt_one).mul_left (h.C ^ m))
    fun j => (h.kernel_bound j m e).trans_eq (by rw [two_rpow_neg_three_mul_div_four])

theorem coefficient_norm_le (m : ℕ) (e : Fin m → F) :
    ‖h.coefficient m e‖ ≤ h.C ^ m * (1 + (1 - q)⁻¹) := by
  have h1 : ‖∑' j, h.kernel j m e‖ ≤ h.C ^ m * (1 - q)⁻¹ :=
    tsum_of_norm_bounded
      ((hasSum_geometric_of_lt_one coefficientRgSourceRatio_pos.le
        coefficientRgSourceRatio_lt_one).mul_left (h.C ^ m))
      fun j => (h.kernel_bound j m e).trans_eq (by rw [two_rpow_neg_three_mul_div_four])
  calc ‖h.coefficient m e‖ ≤ ‖h.uvKernel m e‖ + ‖∑' j, h.kernel j m e‖ := norm_add_le _ _
    _ ≤ h.C ^ m + h.C ^ m * (1 - q)⁻¹ := add_le_add (h.uvKernel_bound m e) h1
    _ = h.C ^ m * (1 + (1 - q)⁻¹) := by ring

/-- The formal power series of `S_∞` at zero. -/
def series : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource F) ℂ :=
  fun m => coefficientRgSourceTaylorMultilinear m (h.coefficient m)

theorem radius_le_series_radius : ENNReal.ofReal h.radius ≤ h.series.radius := by
  refine FormalMultilinearSeries.le_radius_of_bound _ (1 + (1 - q)⁻¹)
    (r := h.radius.toNNReal) fun n => ?_
  rw [Real.coe_toNNReal _ h.radius_pos.le]
  have hK : 0 ≤ 1 + (1 - q)⁻¹ := by have := coefficientRgSourceRatio_one_sub_inv_pos; positivity
  have hn := norm_coefficientRgSourceTaylorMultilinear_le n (h.coefficient n) _
    (mul_nonneg (pow_nonneg h.C_pos.le n) hK) (h.coefficient_norm_le n)
  have hx := h.card_mul_C_mul_le h.radius_pos.le le_rfl
  have hx0 : 0 ≤ (F.card : ℝ) * h.C * h.radius :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h.C_pos.le) h.radius_pos.le
  have hpow : ((F.card : ℝ) * h.C * h.radius) ^ n ≤ 1 :=
    pow_le_one₀ hx0 (hx.trans (by norm_num))
  calc ‖h.series n‖ * h.radius ^ n
      ≤ (F.card : ℝ) ^ n * (h.C ^ n * (1 + (1 - q)⁻¹)) * h.radius ^ n :=
        mul_le_mul_of_nonneg_right hn (pow_nonneg h.radius_pos.le n)
    _ = (1 + (1 - q)⁻¹) * ((F.card : ℝ) * h.C * h.radius) ^ n := by ring
    _ ≤ (1 + (1 - q)⁻¹) * 1 := mul_le_mul_of_nonneg_left hpow hK
    _ = 1 + (1 - q)⁻¹ := mul_one _

/-- On the polydisc the scale terms are the fiberwise sums of the summable double
family of Taylor terms, so the series may be resummed by degree. -/
theorem hasSum_scale_by_degree {A : CoefficientRgFiniteSource F} (hA : ‖A‖ < h.radius) :
    HasSum (fun m => ∑' j, coefficientRgSourceTaylorSum m (h.kernel j m) A) (∑' j, S j A) := by
  set a : ℕ × ℕ → ℂ := fun p => coefficientRgSourceTaylorSum p.2 (h.kernel p.1 p.2) A
  have hg : Summable fun p : ℕ × ℕ => q ^ p.1 * (1 / 2 : ℝ) ^ p.2 :=
    Summable.mul_of_nonneg
      (summable_geometric_of_lt_one coefficientRgSourceRatio_pos.le
        coefficientRgSourceRatio_lt_one)
      summable_geometric_two
      (fun j => pow_nonneg coefficientRgSourceRatio_pos.le j)
      (fun m => by positivity)
  have ha : Summable a := Summable.of_norm_bounded hg fun p => h.taylor_norm_le p.1 p.2 hA.le
  -- fibers over the scale `j`
  have hj : HasSum (fun j => S j A) (∑' p, a p) :=
    ha.hasSum.prod_fiberwise fun j => h.expansion j A (hA.trans_le h.radius_le_r₀)
  -- fibers over the degree `m`
  have ha' : Summable (a ∘ Prod.swap) := (Equiv.prodComm ℕ ℕ).summable_iff.mpr ha
  have hm : HasSum (fun m => ∑' j, coefficientRgSourceTaylorSum m (h.kernel j m) A)
      (∑' p, (a ∘ Prod.swap) p) :=
    ha'.hasSum.prod_fiberwise fun m => (ha'.prod_factor m).hasSum
  have hswap : ∑' p, (a ∘ Prod.swap) p = ∑' p, a p :=
    (Equiv.prodComm ℕ ℕ).tsum_eq a
  rw [hswap, ← hj.tsum_eq] at hm
  exact hm

/-- **`S_∞` has the power series `series` on the polydisc of radius `ρ_F`.** -/
theorem hasFPowerSeriesOnBall :
    HasFPowerSeriesOnBall (coefficientRgSourceSeriesLimit Suv S) h.series 0
      (ENNReal.ofReal h.radius) where
  r_le := h.radius_le_series_radius
  r_pos := ENNReal.ofReal_pos.mpr h.radius_pos
  hasSum := by
    intro y hy
    have hy' : ‖y‖ < h.radius := by
      rw [Metric.mem_eball, edist_lt_ofReal, dist_zero_right] at hy
      exact hy
    rw [zero_add]
    have hterm : (fun n => h.series n fun _ => y) = fun n =>
        coefficientRgSourceTaylorSum n (h.uvKernel n) y +
          ∑' j, coefficientRgSourceTaylorSum n (h.kernel j n) y := by
      funext n
      change coefficientRgSourceTaylorMultilinear n (h.coefficient n) (fun _ => y) = _
      rw [coefficientRgSourceTaylorMultilinear_apply_const]
      exact coefficientRgSourceTaylorSum_add_tsum n _ _ (h.kernel_summable n) y
    rw [hterm]
    exact (h.uvExpansion y (hy'.trans_le h.radius_le_r₀)).add (h.hasSum_scale_by_degree hy')

theorem analyticOnNhd_limit :
    AnalyticOnNhd ℂ (coefficientRgSourceSeriesLimit Suv S)
      {A : CoefficientRgFiniteSource F | ‖A‖ < h.radius} := by
  intro A hA
  refine h.hasFPowerSeriesOnBall.analyticAt_of_mem ?_
  rw [Metric.mem_eball, edist_lt_ofReal, dist_zero_right]
  exact hA

include h in
theorem scale_zero (j : ℕ) : S j 0 = 0 := by
  have hexp := h.expansion j 0 (by simpa using h.r₀_pos)
  have hz : (fun m => coefficientRgSourceTaylorSum m (h.kernel j m) 0) = fun _ => 0 := by
    funext m
    exact coefficientRgSourceTaylorSum_zero m _ fun hm e => by subst hm; exact h.kernel_zero j e
  rw [hz] at hexp
  exact hexp.unique hasSum_zero

include h in
theorem uv_zero : Suv 0 = 0 := by
  have hexp := h.uvExpansion 0 (by simpa using h.r₀_pos)
  have hz : (fun m => coefficientRgSourceTaylorSum m (h.uvKernel m) 0) = fun _ => 0 := by
    funext m
    exact coefficientRgSourceTaylorSum_zero m _ fun hm e => by subst hm; exact h.uvKernel_zero e
  rw [hz] at hexp
  exact hexp.unique hasSum_zero

include h in
theorem limit_zero : coefficientRgSourceSeriesLimit Suv S 0 = 0 := by
  simp [coefficientRgSourceSeriesLimit, h.uv_zero, h.scale_zero]

/-- **The geometric infrared tail** (eq. (5.38) [`eq:source-infrared-tail`]). -/
theorem infrared_tail {A : CoefficientRgFiniteSource F} (hA : ‖A‖ ≤ h.radius / 2) (J : ℕ) :
    ‖coefficientRgSourceSeriesLimit Suv S A - coefficientRgSourceTruncation F Suv S J A‖ ≤
      (2 * (1 - q)⁻¹) * (2 : ℝ) ^ (-(3 : ℝ) * (J : ℝ) / 4) := by
  have hA' : ‖A‖ < h.radius := by linarith [h.radius_pos]
  have hsum := h.scale_summable hA'
  have hsplit := hsum.sum_add_tsum_nat_add J
  have heq : coefficientRgSourceSeriesLimit Suv S A - coefficientRgSourceTruncation F Suv S J A = ∑' i, S (i + J) A := by
    unfold coefficientRgSourceSeriesLimit coefficientRgSourceTruncation
    rw [← hsplit]
    ring
  rw [heq, two_rpow_neg_three_mul_div_four]
  have hg : HasSum (fun i => 2 * q ^ J * q ^ i) (2 * q ^ J * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one coefficientRgSourceRatio_pos.le
      coefficientRgSourceRatio_lt_one).mul_left (2 * q ^ J)
  have hb := tsum_of_norm_bounded hg fun i => by
    have := h.scale_norm_le (i + J) hA'
    rw [pow_add] at this
    linarith
  linarith

/-- **`thm:bulk-source-functional` from Taylor control** (Theorem 5.34 [`thm:bulk-source-functional`]): the
analytic finite-source functional with `ultraviolet = S_UV`, `scaleTerm = S_j`,
radius `ρ_F`, smaller radius `ρ_F/2`, and tail constant `2/(1 − 2^{-3/4})`. -/
def functional : CoefficientRgFiniteSourceFunctional F where
  ultraviolet := Suv
  scaleTerm := S
  limit := coefficientRgSourceSeriesLimit Suv S
  radius := h.radius
  radius_pos := h.radius_pos
  smallerRadius := h.radius / 2
  smallerRadius_pos := by linarith [h.radius_pos]
  smallerRadius_lt := by linarith [h.radius_pos]
  scale_summable := fun _ hA => h.scale_summable hA
  series_eq := fun _ _ => rfl
  analytic := h.analyticOnNhd_limit
  vanishes_at_zero := h.limit_zero
  tailConstant := 2 * (1 - q)⁻¹
  tailConstant_pos := by have := coefficientRgSourceRatio_one_sub_inv_pos; positivity
  infrared_tail := fun _ hA J => h.infrared_tail hA J

theorem functional_ultraviolet : h.functional.ultraviolet = Suv := rfl

theorem functional_scaleTerm : h.functional.scaleTerm = S := rfl

end CoefficientRgSourceTaylorControl

/-! ## `lem:source-shell-summability` for the producer -/

/-- **`lem:source-shell-summability`** (Lemma 5.33 [`lem:source-shell-summability`]) for the source-dependent
recursion built from the first step (`sourceRGSourceActionAt` with
`δ₀ = coefficientRgFirstStepSourceField bulkKernel`, `S_UV =
coefficientRgFirstStepUltravioletSource bulkKernel`): there are constants
`C, c > 0`, a source radius `r₀ > 0`, and symmetric Taylor kernels `W_{j,m}` of the
scale terms `S_j` and `W^{UV}_m` of `S_UV` (no `m = 0` term), with
eq. (5.34) [`eq:source-shell-pointwise`] `|W_{j,m}(e)| ≤ C^m 2^{-3j/4} e^{-c√(s_j D(e))}`,
eq. (5.35) [`eq:two-source-shell-pointwise`]
`|W_{j,2}(e)| ≤ C 2^{-3j/4} (1 + s_0 D(e))^{-3/4} e^{-c√(s_j D(e))}`, the same estimates
with `j = 0` for the initial kernels, and the Taylor expansions
`S_j(A) = Σ_{m≥1} Σ_{e ∈ F^m} W_{j,m}(e) ∏ A(e_i)` on the polydisc `‖A‖ < r₀` of
every finite edge set (§5.5.1 [`sec:bulk-sources`]). Here `s_j = infraredScale D.shell j`
(§5.4.1 [`sec:infrared-scales`]) and `D(e)` is the Euclidean anchor diameter
(`coefficientRgEdgeTupleDiameter`, §5.5.1 [`sec:bulk-sources`]). -/
def SourceShellSummabilityStatementAt [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ) : Prop :=
  ∃ (C c r₀ : ℝ), 0 < C ∧ 0 < c ∧ 0 < r₀ ∧
  ∃ (W : ℕ → (m : ℕ) → (Fin m → CoefficientRgEdge) → ℂ)
    (Wuv : (m : ℕ) → (Fin m → CoefficientRgEdge) → ℂ),
    (∀ j m (e : Fin m → CoefficientRgEdge) (σ : Equiv.Perm (Fin m)), W j m (e ∘ σ) = W j m e) ∧
    (∀ m (e : Fin m → CoefficientRgEdge) (σ : Equiv.Perm (Fin m)), Wuv m (e ∘ σ) = Wuv m e) ∧
    (∀ j e, W j 0 e = 0) ∧ (∀ e, Wuv 0 e = 0) ∧
    (∀ j m e, ‖W j m e‖ ≤ C ^ m * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) *
      Real.exp (-c * Real.sqrt (infraredScale D.shell j * coefficientRgEdgeTupleDiameter e))) ∧
    (∀ j e, ‖W j 2 e‖ ≤ C * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) *
      (1 + infraredScale D.shell 0 * coefficientRgEdgeTupleDiameter e) ^ (-(3 / 4 : ℝ)) *
      Real.exp (-c * Real.sqrt (infraredScale D.shell j * coefficientRgEdgeTupleDiameter e))) ∧
    (∀ m e, ‖Wuv m e‖ ≤ C ^ m *
      Real.exp (-c * Real.sqrt (infraredScale D.shell 0 * coefficientRgEdgeTupleDiameter e))) ∧
    (∀ e, ‖Wuv 2 e‖ ≤ C *
      (1 + infraredScale D.shell 0 * coefficientRgEdgeTupleDiameter e) ^ (-(3 / 4 : ℝ)) *
      Real.exp (-c * Real.sqrt (infraredScale D.shell 0 * coefficientRgEdgeTupleDiameter e))) ∧
    ∀ (F : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource F), ‖A‖ < r₀ →
      (∀ j, HasSum
        (fun m => coefficientRgSourceTaylorSum m (fun e => W j m (fun i => (e i).1)) A)
        (sourceRGSourceOnlyScaleTerm D shells H V₀
          (coefficientRgFirstStepSourceField bulkKernel D.shell.p) j A)) ∧
      HasSum (fun m => coefficientRgSourceTaylorSum m (fun e => Wuv m (fun i => (e i).1)) A)
        (coefficientRgFirstStepUltravioletSource bulkKernel F A)

theorem mul_exp_neg_sqrt_le {a c x : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    a * Real.exp (-c * Real.sqrt x) ≤ a := by
  have h1 : Real.exp (-c * Real.sqrt x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg x])
  calc a * Real.exp (-c * Real.sqrt x) ≤ a * 1 := mul_le_mul_of_nonneg_left h1 ha
    _ = a := mul_one a

/-- **The Taylor control of every finite edge set from
`lem:source-shell-summability`** (the step "`lem:source-shell-summability` gives
…" of the proof of Theorem 5.34 [`thm:bulk-source-functional`]; the stretched
exponential factor is at most one). -/
theorem sourceShellSummability_taylorControl [LinearOrder FieldOccurrence]
    {D : AdaptedInfraredCutoffData} {shells : SourceRGNormalizedShells}
    {H : JetKernelPrescribedHistory} {V₀ : JetKernel D.shell.p}
    {bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ}
    (hS : SourceShellSummabilityStatementAt D shells H V₀ bulkKernel)
    (F : Finset CoefficientRgEdge) :
    Nonempty (CoefficientRgSourceTaylorControl F
      (coefficientRgFirstStepUltravioletSource bulkKernel F)
      (sourceRGSourceOnlyScaleTerm D shells H V₀
        (coefficientRgFirstStepSourceField bulkKernel D.shell.p))) := by
  obtain ⟨C, c, r₀, hC, hc, hr₀, W, Wuv, _, _, hW0, hWuv0, hWb, _, hWuvb, _, hexp⟩ := hS
  exact ⟨{
    kernel := fun j m e => W j m (fun i => (e i).1)
    uvKernel := fun m e => Wuv m (fun i => (e i).1)
    C := C
    C_pos := hC
    r₀ := r₀
    r₀_pos := hr₀
    kernel_bound := fun j m e => (hWb j m _).trans
      (mul_exp_neg_sqrt_le (mul_nonneg (pow_nonneg hC.le m)
        (Real.rpow_nonneg (by norm_num) _)) hc.le)
    uvKernel_bound := fun m e => (hWuvb m _).trans
      (mul_exp_neg_sqrt_le (pow_nonneg hC.le m) hc.le)
    kernel_zero := fun j e => hW0 j _
    uvKernel_zero := fun e => hWuv0 _
    expansion := fun j A hA => (hexp F A hA).1 j
    uvExpansion := fun A hA => (hexp F A hA).2 }⟩

/-- **`thm:bulk-source-functional` for the producer, conditional on
`lem:source-shell-summability`**: for every finite edge set, the analytic
finite-source functional whose ultraviolet term is the first-step `S_UV` and
whose scale terms are the extracted source-only terms `S_j` of the recursion. -/
theorem coefficientRgSourceFunctional_of_sourceShellSummability [LinearOrder FieldOccurrence]
    {D : AdaptedInfraredCutoffData} {shells : SourceRGNormalizedShells}
    {H : JetKernelPrescribedHistory} {V₀ : JetKernel D.shell.p}
    {bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ}
    (hS : SourceShellSummabilityStatementAt D shells H V₀ bulkKernel)
    (F : Finset CoefficientRgEdge) :
    ∃ Φ : CoefficientRgFiniteSourceFunctional F,
      Φ.ultraviolet = coefficientRgFirstStepUltravioletSource bulkKernel F ∧
      Φ.scaleTerm = sourceRGSourceOnlyScaleTerm D shells H V₀
        (coefficientRgFirstStepSourceField bulkKernel D.shell.p) ∧
      Φ.limit = coefficientRgSourceSeriesLimit
        (coefficientRgFirstStepUltravioletSource bulkKernel F)
        (sourceRGSourceOnlyScaleTerm D shells H V₀
          (coefficientRgFirstStepSourceField bulkKernel D.shell.p)) := by
  obtain ⟨h⟩ := sourceShellSummability_taylorControl hS F
  exact ⟨h.functional, rfl, rfl, rfl⟩

end

end TiltedIsing.Impl.RG

/-!
## `CoefficientRgSourceTaylorControl.functional`

```lean
def functional (h : CoefficientRgSourceTaylorControl F Suv S) :
    CoefficientRgFiniteSourceFunctional F
-- ultraviolet := Suv, scaleTerm := S, limit := Suv + Σ' j, S j,
-- radius := ρ_F = min(r₀, 1/(2C(|F|+1))), smallerRadius := ρ_F/2,
-- tailConstant := 2/(1 - 2^{-3/4})
```

* Source: proof of Theorem 5.34 [`thm:bulk-source-functional`] (choice of
  `ρ_F` with `C|F|ρ_F < 1/2`; the summed Taylor bound `C_F 2^{-3j/4}`; the
  initial term; "The ultraviolet Taylor series converges on the same polydisc, giving
  analyticity, termwise differentiation and `eq:source-infrared-tail`"). Statement of the theorem: Theorem 5.34 [`thm:bulk-source-functional`].
* PROVEN (no premise beyond the structure `h`): summability of `j ↦ S_j(A)` and
  `|S_j(A)| ≤ 2·2^{-3j/4}` on `‖A‖ < ρ_F`; the power series of `S_∞` at `0` with
  coefficients `W^{UV}_m + Σ_j W_{j,m}` and radius `≥ ρ_F`
  (`hasFPowerSeriesOnBall`), hence analyticity on the open polydisc; `S_∞(0) = 0`;
  the tail `|S_∞(A) − S_{<J}(A)| ≤ (2/(1−2^{-3/4})) 2^{-3J/4}` on `‖A‖ ≤ ρ_F/2`.
* The structure `h` is the content of `lem:source-shell-summability` used by this
  proof (Taylor kernels and their bounds); it is a hypothesis of a conditional
  construction, never a source premise.

## `SourceShellSummabilityStatementAt` (NOT PROVED)

```lean
def SourceShellSummabilityStatementAt [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ) : Prop
```

* Source: Lemma 5.33 [`lem:source-shell-summability`], with
  §5.5.1 [`sec:bulk-sources`] (symmetric ordered kernels including
  `1/m!`; sums restricted to the support of `A`; `D(e)` the anchor diameter).
* Content: `∃ C c r₀ > 0` and symmetric kernels `W j m`, `Wuv m` on
  `Fin m → CoefficientRgEdge` with no `m = 0` term, the bounds
  eq. (5.34) [`eq:source-shell-pointwise`] and eq. (5.35) [`eq:two-source-shell-pointwise`] (`s_j =
  infraredScale D.shell j = d⋆ 2^{-j}`, §5.4.1 [`sec:infrared-scales`]), the same with `j = 0` for
  `S_UV` ("after changing constants", the proof of Lemma 5.33 [`lem:source-shell-summability`]), and the Taylor expansions of
  the PRODUCER's `S_j` (`sourceRGSourceOnlyScaleTerm … (coefficientRgFirstStepSourceField
  bulkKernel D.shell.p)`) and `S_UV` (`coefficientRgFirstStepUltravioletSource
  bulkKernel F`) on `‖A‖ < r₀` for every finite edge set `F`.
* Modelling choice: the
  producer integrates the whole source-dependent part `δ_j(A)` at every step; the
  local source coefficient `Γ_j` (eq. (5.27) [`eq:local-edge-source`], §5.5.1 [`sec:bulk-sources`]) is not
  split off. `S_j(A)` is the same exact object as the source's (localization
  rewrites the effective action as local part plus remainder, and both are
  integrated as vertices; only the source-free local quadratic part is absorbed
  into the propagator, through the prescribed history `H`). The source organizes
  its BOUNDS with `Γ_j` localized (`prop:source-flow-bound`, §5.5.1 [`sec:bulk-sources`];
  `lem:marked-source-comparison`); a proof of this Prop for the producer must
  localize inside the estimate. The Prop is stated for the producer as defined.
* Temperature: the source fixes `C, c` uniformly for all sufficiently large `β`;
  this Prop is at one flow, so that uniformity is the consumer's quantifier
  order (`∃ C c, ∀ β ≥ β₀`), not expressed here.
* Status: NOT PROVED. Its proof is the pruned source-tree estimate of the proof of Lemma 5.33 [`lem:source-shell-summability`] (GMT20 Eq. (6.132)–(6.133) with source endpoints, the initial
  endpoint checks, the path bound for the spatial decay); no source-tree estimate
  for edge-source endpoints exists in the repository. The elementary steps of
  that proof are proved in `CoefficientRgSourceShellSums` (eq. (5.37) [`eq:dyadic-source-sum`],
  the path bound, the two-source scale sum, the branching-scale summation); the
  pointwise source-tree estimate for the producer's kernels and the Taylor
  expansion of `S_j` in `A` are not.

## `coefficientRgSourceFunctional_of_sourceShellSummability`

```lean
theorem coefficientRgSourceFunctional_of_sourceShellSummability [LinearOrder FieldOccurrence]
    {D : AdaptedInfraredCutoffData} {shells : SourceRGNormalizedShells}
    {H : JetKernelPrescribedHistory} {V₀ : JetKernel D.shell.p}
    {bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ}
    (hS : SourceShellSummabilityStatementAt D shells H V₀ bulkKernel)
    (F : Finset CoefficientRgEdge) :
    ∃ Φ : CoefficientRgFiniteSourceFunctional F,
      Φ.ultraviolet = coefficientRgFirstStepUltravioletSource bulkKernel F ∧
      Φ.scaleTerm = sourceRGSourceOnlyScaleTerm D shells H V₀
        (coefficientRgFirstStepSourceField bulkKernel D.shell.p) ∧
      Φ.limit = coefficientRgSourceSeriesLimit
        (coefficientRgFirstStepUltravioletSource bulkKernel F)
        (sourceRGSourceOnlyScaleTerm D shells H V₀
          (coefficientRgFirstStepSourceField bulkKernel D.shell.p))
```

* PROVEN UNDER the assumption `hS` (= `lem:source-shell-summability` for the
  producer): conclusion of `thm:bulk-source-functional` (Theorem 5.34 [`thm:bulk-source-functional`]:
  absolute convergence, analyticity on a polydisc, vanishing at zero, the
  `2^{-3J/4}` tail) with the ACTUAL producer as `scaleTerm` and the first-step
  `S_UV` as `ultraviolet`. The spatial response bounds eq. (5.39) [`eq:bulk-response-decay`] are
  not part of this theorem.
-/
