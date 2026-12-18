-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic

/-! # The direct-sum tradeoff in the cutoff Gram representation

See the proof of Lemma 5.9 [`lem:correct-gram`]. This algebraic helper retains two genuine Hilbert
summands; the first represents the bounded transformed contraction, and
the second the ordinary covariance. Source kernels are instantiated separately.
-/

public section
open scoped InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- The direct-sum construction printed in the proof of the cutoff Gram
bound, with a positive upper bound `C₀` for the ordinary squared norms. -/
theorem correctGram_directSum_tradeoff
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {X Y : Type*} (δ : Y → E) (v : X → E) (a : Y → H) (b : X → H)
    (C₀ : ℝ) (hC₀ : 0 < C₀) (u : ℝ) (hu : 0 < u)
    (hδ : ∀ y, ‖δ y‖ ≤ 1) (hv : ∀ x, ‖v x‖ ≤ 1)
    (ha : ∀ y, ‖a y‖ ≤ Real.sqrt C₀) (hb : ∀ x, ‖b x‖ ≤ Real.sqrt C₀) :
    ∃ W : Y → WithLp 2 (E × H), ∃ O I : X → WithLp 2 (E × H),
      (∀ x y, ⟪W y, O x⟫_ℂ = ⟪a y, b x⟫_ℂ) ∧
      (∀ x y, ⟪W y, I x⟫_ℂ = ⟪δ y, v x⟫_ℂ) ∧
      (∀ y, ‖W y‖ ≤ Real.sqrt (1 + u ^ 2)) ∧
      (∀ x, ‖I x‖ ≤ 1) ∧ (∀ x, ‖O x‖ ≤ C₀ / u) := by
  let r := Real.sqrt C₀
  have hr : 0 < r := Real.sqrt_pos.mpr hC₀
  let W := fun y => WithLp.toLp 2 (δ y, ((u / r : ℝ) : ℂ) • a y)
  let O := fun x => WithLp.toLp 2 ((0 : E), ((r / u : ℝ) : ℂ) • b x)
  let I := fun x => WithLp.toLp 2 (v x, (0 : H))
  refine ⟨W, O, I, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    simp only [W, O, WithLp.prod_inner_apply, inner_zero_right, zero_add,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    have heReal : r / u * (u / r) = 1 := by field_simp [hu.ne', hr.ne']
    have he : ((r / u : ℝ) : ℂ) * ((u / r : ℝ) : ℂ) = 1 := by exact_mod_cast heReal
    rw [← mul_assoc, he, one_mul]
  · intro x y
    simp [W, I, WithLp.prod_inner_apply]
  · intro y
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖δ y‖ ^ 2 + ‖((u / r : ℝ) : ℂ) • a y‖ ^ 2 ≤ 1 + u ^ 2
    have hsmall : ‖((u / r : ℝ) : ℂ) • a y‖ ≤ u := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hu hr)]
      calc
        _ ≤ u / r * r := mul_le_mul_of_nonneg_left (ha y) (div_pos hu hr).le
        _ = u := div_mul_cancel₀ u hr.ne'
    nlinarith [norm_nonneg (δ y), hδ y, norm_nonneg (((u / r : ℝ) : ℂ) • a y)]
  · intro x
    change ‖WithLp.toLp 2 (v x, (0 : H))‖ ≤ 1
    rw [WithLp.norm_toLp_fst]
    exact hv x
  · intro x
    change ‖WithLp.toLp 2 ((0 : E), ((r / u : ℝ) : ℂ) • b x)‖ ≤ C₀ / u
    rw [WithLp.norm_toLp_snd, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos hr hu)]
    calc
      _ ≤ r / u * Real.sqrt C₀ := mul_le_mul_of_nonneg_left (hb x) (div_pos hr hu).le
      _ = C₀ / u := by
        rw [div_mul_eq_mul_div, show r * Real.sqrt C₀ = C₀ from Real.mul_self_sqrt hC₀.le]

end TiltedIsing.Impl.RG
