-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityTorusGreenRiemann
public import TiltedIsing.Impl.RG.InfraredCovarianceGram
import Mathlib.Tactic

/-! # Gram representation of the planar reference shell

The vectors use the same Fourier normalization as the planar shell. Their
squared norms are the normalized momentum-space mass of the multiplier.
-/

public section
open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace TiltedIsing.Impl.RG

/-- The planar reference shell has Gram vectors at all real positions. -/
theorem referencePlanar_shell_gram (j : ℤ) (chirality : Bool) :
    ∃ A B : (ℝ × ℝ) → Lp ℂ 2 (volume : Measure (ℝ × ℝ)),
      (∀ x y, shellInverseFourierInterpolation
        (referenceDensityShellProfilePropagator j chirality) (x - y) = ⟪A x, B y⟫_ℂ) ∧
      (∀ x, ‖A x‖ ^ 2 = ∫ q, ‖(((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) *
        referenceDensityShellProfilePropagator j chirality q‖) ∧
      (∀ y, ‖B y‖ ^ 2 = ∫ q, ‖(((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) *
        referenceDensityShellProfilePropagator j chirality q‖) := by
  let N : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  have hm : Integrable (referenceDensityShellProfilePropagator j chirality) :=
    (referenceDensityShellProfilePropagator_contDiff j chirality).continuous.integrable_of_hasCompactSupport
      (referenceDensityShellProfilePropagator_hasCompactSupport j chirality)
  obtain ⟨A, B, hp, hA, hB⟩ := infraredGram_representation (hm.const_mul (N : ℂ))
  refine ⟨A, B, ?_, ?_, ?_⟩
  · intro x y
    rw [← hp]
    simp [shellInverseFourierInterpolation, N, Measure.volume_eq_prod,
      RCLike.real_smul_eq_coe_mul, ← integral_const_mul, mul_assoc]
  · simpa [N] using hA
  · simpa [N] using hB

/-- The two chiralities occupy orthogonal copies of the planar momentum
space. The reflection and white-vector sign match the torus occurrence
covariance convention. -/
theorem referencePlanar_shellOccurrence_gram (j : ℤ) {m : ℕ}
    (χ ψ : Fin m → Bool) (x y : Fin m → ℝ × ℝ) :
    let H := PiLp 2 (fun _ : Bool => Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    ∃ U V : Fin m → H,
      (∀ i k, (if χ i = ψ k then
        -shellInverseFourierInterpolation (referenceDensityShellProfilePropagator j (χ i))
          (-(x i - y k)) else 0) = ⟪U i, V k⟫_ℂ) ∧
      (∀ i, ‖U i‖ ^ 2 = ∫ q, ‖(((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) *
        referenceDensityShellProfilePropagator j (χ i) q‖) ∧
      (∀ i, ‖V i‖ ^ 2 = ∫ q, ‖(((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) *
        referenceDensityShellProfilePropagator j (ψ i) q‖) := by
  classical
  intro H
  choose A B hp hA hB using referencePlanar_shell_gram j
  let U : Fin m → H := fun i => PiLp.single 2 (χ i) (A (χ i) (-x i))
  let V : Fin m → H := fun i => PiLp.single 2 (ψ i) (-B (ψ i) (-y i))
  refine ⟨U, V, ?_, ?_, ?_⟩
  · intro i k
    have hs : -x i - -y k = -(x i - y k) := by abel
    rw [← hs, hp]
    rw [PiLp.inner_apply (f := fun _ : Bool => Lp ℂ 2 (volume : Measure (ℝ × ℝ))) (U i) (V k)]
    cases hc : χ i <;> cases hd : ψ k <;>
      simp [U, V, hc, hd, PiLp.single_apply, Fintype.sum_bool]
  · intro i
    rw [show ‖U i‖ = ‖A (χ i) (-x i)‖ from
      PiLp.norm_single 2 (fun _ : Bool => Lp ℂ 2 (volume : Measure (ℝ × ℝ))) (χ i) _]
    exact hA (χ i) (-x i)
  · intro i
    rw [show ‖V i‖ = ‖-B (ψ i) (-y i)‖ from
      PiLp.norm_single 2 (fun _ : Bool => Lp ℂ 2 (volume : Measure (ℝ × ℝ))) (ψ i) _, norm_neg]
    exact hB (ψ i) (-y i)

/-- A common multiplier-mass bound gives common Gram-vector bounds for
all occurrence labels and positions. -/
theorem referencePlanar_shellOccurrence_gram_bounded (j : ℤ) {m : ℕ}
    (χ ψ : Fin m → Bool) (x y : Fin m → ℝ × ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hbound : ∀ b : Bool, (∫ q, ‖(((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) *
      referenceDensityShellProfilePropagator j b q‖) ≤ R ^ 2) :
    let H := PiLp 2 (fun _ : Bool => Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    ∃ U V : Fin m → H,
      (∀ i k, (if χ i = ψ k then
        -shellInverseFourierInterpolation (referenceDensityShellProfilePropagator j (χ i))
          (-(x i - y k)) else 0) = ⟪U i, V k⟫_ℂ) ∧
      (∀ i, ‖U i‖ ≤ R) ∧ (∀ i, ‖V i‖ ≤ R) := by
  obtain ⟨U, V, hp, hU, hV⟩ := referencePlanar_shellOccurrence_gram j χ ψ x y
  refine ⟨U, V, hp, ?_, ?_⟩
  · intro i
    exact (sq_le_sq₀ (norm_nonneg _) hR).mp ((hU i).le.trans (hbound (χ i)))
  · intro i
    exact (sq_le_sq₀ (norm_nonneg _) hR).mp ((hV i).le.trans (hbound (ψ i)))

end TiltedIsing.Impl.RG
