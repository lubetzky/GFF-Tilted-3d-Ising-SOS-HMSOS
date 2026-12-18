-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ShortMemorySpatialContraction
public import TiltedIsing.Impl.RG.InfraredLocalizationTaylor
import Mathlib.Tactic

/-! # Spatial GN contractions with localization remainders

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. Localization acts inside the spatial contraction, before
absolute summation. These estimates keep the Taylor remainder and spatial
moments in the same finite sum; a Fourier bound for an unrelated kernel
would not suffice. The root is fixed and no volume factor occurs.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- A GN spatial block with its residual determinant/localization factor
left explicit. This includes differentiated determinants (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]).
-/
@[expose] noncomputable def shortMemorySpatialResidualContraction
    {X : Type*} [Fintype X] {n : ℕ} (edge : Fin n → X → ℂ)
    (child : Fin n → X → ℂ) (residual : (Fin n → X) → ℂ) : ℂ :=
  (Nat.factorial n : ℂ)⁻¹ * ∑ y : Fin n → X,
    (∏ i, edge i (y i) * child i (y i)) * residual y

/-- Weighted anchored convolution. The residual factor is controlled by
spatial moments on the actual spanning edges. `d` is independent of the
child positions; for localization it is the small scale ratio to power r.
-/
theorem shortMemorySpatialResidualContraction_bound
    {X : Type*} [Fintype X] {n : ℕ} (edge child : Fin n → X → ℂ)
    (residual : (Fin n → X) → ℂ) (weight : Fin n → X → ℝ)
    (B a : Fin n → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hw : ∀ i y, 0 ≤ weight i y) (ha : ∀ i, 0 ≤ a i)
    (hedge : ∀ i, ∑ y, ‖edge i y‖ * weight i y ≤ B i)
    (hchild : ∀ i y, ‖child i y‖ ≤ a i)
    (hres : ∀ y, ‖residual y‖ ≤ d * ∏ i, weight i (y i)) :
    ‖shortMemorySpatialResidualContraction edge child residual‖ ≤
      (Nat.factorial n : ℝ)⁻¹ * (d * ∏ i, B i * a i) := by
  unfold shortMemorySpatialResidualContraction
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ y : Fin n → X, ‖(∏ i, edge i (y i) * child i (y i)) * residual y‖ :=
      norm_sum_le _ _
    _ ≤ ∑ y : Fin n → X, d * ∏ i, (‖edge i (y i)‖ * weight i (y i)) * a i := by
      apply Finset.sum_le_sum
      intro y _
      rw [norm_mul]
      calc
        _ ≤ (∏ i, ‖edge i (y i)‖ * a i) * (d * ∏ i, weight i (y i)) := by
          apply mul_le_mul _ (hres y) (norm_nonneg _)
            (Finset.prod_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (ha i)))
          rw [norm_prod]
          apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          intro i _
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hchild i (y i)) (norm_nonneg _)
        _ = _ := by
          rw [mul_left_comm, ← Finset.prod_mul_distrib]
          congr 1
          apply Finset.prod_congr rfl
          intro i _
          ring
    _ = d * ∏ i, ∑ y : X, (‖edge i y‖ * weight i y) * a i := by
      rw [← Finset.mul_sum]
      congr 1
      exact (Fintype.prod_sum
        (fun (i : Fin n) (y : X) => (‖edge i y‖ * weight i y) * a i)).symm
    _ ≤ d * ∏ i, B i * a i := by
      apply mul_le_mul_of_nonneg_left _ hd
      apply Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg
        (fun y _ => mul_nonneg (mul_nonneg (norm_nonneg _) (hw i y)) (ha i)))
      intro i _
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hedge i) (ha i)

/-- The zeroth, first and second phase Taylor remainders used by the
source's localization gains `r(f)` (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] noncomputable def shortMemoryLocalizationPhase (r : ℕ) (u : ℝ) : ℂ :=
  if r = 2 then Complex.exp (Complex.I * (u : ℂ)) - 1 - Complex.I * (u : ℂ)
  else if r = 1 then Complex.exp (Complex.I * (u : ℂ)) - 1
  else Complex.exp (Complex.I * (u : ℂ))

/-- The Taylor bound holds inside a contraction for every real phase,
without a momentum cutoff or a nonzero-phase assumption. -/
theorem shortMemoryLocalizationPhase_bound (r : ℕ) (hr : r ≤ 2) (u : ℝ) :
    ‖shortMemoryLocalizationPhase r u‖ ≤ |u| ^ r := by
  interval_cases r
  · simp [shortMemoryLocalizationPhase, Complex.norm_exp]
  · simpa [shortMemoryLocalizationPhase] using infraredPhase_sub_one_le u
  · simpa [shortMemoryLocalizationPhase, sq_abs] using infraredPhase_sub_one_sub_linear_le u

/-- Localization and Gram–Hadamard may be applied simultaneously, before
the finite spatial sum. This gives the scale-ratio gain from a phase bound
and the polynomial spatial moments of the spanning propagators.
-/
theorem shortMemorySpatial_localized_residual_bound
    {X H : Type*} [Fintype X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n m : ℕ} (r : ℕ) (hr : r ≤ 2) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (edge child : Fin n → X → ℂ) (phase : (Fin n → X) → ℝ)
    (length : Fin n → X → ℝ)
    (left right : (Fin n → X) → Fin m → H) (B a : Fin n → ℝ)
    (hlen : ∀ i y, 0 ≤ length i y) (ha : ∀ i, 0 ≤ a i)
    (hedge : ∀ i, ∑ y, ‖edge i y‖ * (1 + length i y) ^ r ≤ B i)
    (hchild : ∀ i y, ‖child i y‖ ≤ a i)
    (hphase : ∀ y, |phase y| ≤ ρ * ∏ i, (1 + length i (y i)))
    (hl : ∀ y i, ‖left y i‖ ≤ 1) (hright : ∀ y i, ‖right y i‖ ≤ 1) :
    ‖shortMemorySpatialResidualContraction edge child
      (fun y => shortMemoryLocalizationPhase r (phase y) *
        (Matrix.of fun i j => inner ℂ (left y i) (right y j)).det)‖ ≤
      (Nat.factorial n : ℝ)⁻¹ * (ρ ^ r * ∏ i, B i * a i) := by
  apply shortMemorySpatialResidualContraction_bound edge child _
    (fun i y => (1 + length i y) ^ r) B a (ρ ^ r) (pow_nonneg hρ _)
    (fun i y => pow_nonneg (by linarith [hlen i y]) _) ha hedge hchild
  intro y
  rw [norm_mul]
  calc
    _ ≤ |phase y| ^ r * 1 := mul_le_mul (shortMemoryLocalizationPhase_bound r hr _)
      (shortMemory_normalized_gram_det_le_one _ _ (hl y) (hright y))
      (norm_nonneg _) (pow_nonneg (abs_nonneg _) _)
    _ ≤ (ρ * ∏ i, (1 + length i (y i))) ^ r := by
      rw [mul_one]
      exact pow_le_pow_left₀ (abs_nonneg _) (hphase y) _
    _ = _ := by rw [mul_pow, Finset.prod_pow]

end TiltedIsing.Impl.RG
