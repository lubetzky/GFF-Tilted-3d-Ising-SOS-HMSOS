-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredTorusCharacterMomentum
public import TiltedIsing.Impl.RG.InfraredTorusDiscreteGram
import Mathlib.Tactic

/-! # Gram representation of the image covariance itself

See the proof of Corollary 5.35 [`cor:infrared-torus`]. The Fourier sum and the image covariance are identified
before applying the equal-modulus Gram factorization.
-/

public section
open Classical MeasureTheory
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- The twisted covariance in an arbitrary lattice lift. Multiplication
by the lift character removes the twist and descends to the actual
finite lattice quotient (the proof of Corollary 5.35 [`cor:infrared-torus`]). -/
@[expose] noncomputable def infraredTorusImageCovariance
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : AddChar (ℤ × ℤ) ℂ)
    (f : ℤ × ℤ → ℂ) (x : ℤ × ℤ) : ℂ :=
  (τ x)⁻¹ * infraredTwistedPeriodization Γ (fun _ => 1)
    (fun y => τ y * f y) (x : (ℤ × ℤ) ⧸ Γ)

/-- In the existing local gauge this is exactly the original twisted
image sum, rather than a separately specified spectral covariance. -/
theorem infraredTorusImageCovariance_lift
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : AddChar (ℤ × ℤ) ℂ)
    (f : ℤ × ℤ → ℂ) (q : (ℤ × ℤ) ⧸ Γ) :
    infraredTorusImageCovariance Γ τ f (infraredTorusImageEquiv Γ (q, 0)) =
      infraredTwistedPeriodization Γ (fun γ => τ γ) f q := by
  unfold infraredTorusImageCovariance
  rw [infraredTorusImageEquiv_quotient, ← infraredTwistedPeriodization_gauge]
  rw [← mul_assoc, inv_mul_cancel₀ (τ.val_isUnit _).ne_zero, one_mul]

/-- The shifted reciprocal plane wave on lattice points. -/
theorem infraredShiftedCharacter_planeWave
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
    (χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) (x : ℤ × ℤ) :
    Complex.exp (Complex.I * (momentumPairing
      (infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ)) (x.1, x.2) : ℂ)) =
        (τ x)⁻¹ * χ (x : (ℤ × ℤ) ⧸ Γ) := by
  let α := infraredShiftedCharacter Γ τ χ
  have hα : ∀ y, ‖α y‖ = 1 := by
    intro y
    simp only [α, infraredShiftedCharacter, AddChar.div_apply, AddChar.compAddMonoidHom_apply,
      map_neg, norm_mul, hτ, χ.norm_apply, mul_one]
  have he := infraredCharacterMomentum_apply α hα (-x)
  have hpair : momentumPairing (infraredCharacterMomentum α) ((-x).1, (-x).2) =
      -momentumPairing (infraredCharacterMomentum α) (x.1, x.2) := by
    simp [momentumPairing]
    ring
  simp only [hpair, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg] at he
  rw [← he]
  simp only [α, infraredShiftedCharacter, AddChar.div_apply, AddChar.compAddMonoidHom_apply,
    neg_neg, AddChar.map_neg_eq_inv, map_neg, QuotientAddGroup.mk'_apply,
    mul_inv_rev, inv_inv]
  ring

/-- Exact discrete Fourier representation of the actual twisted image
covariance. The normalization is the inverse number of quotient cells. -/
theorem shellCovariance_torus_image_fourier
    (D : InfraredShellData) (j : ℕ) (flavor : Fin 2)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1) (x : ℤ × ℤ) :
    infraredTorusImageCovariance Γ τ (shellCovariance D j flavor) x =
      (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℂ)⁻¹ *
        ∑ χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ,
          shellMultiplier D j flavor (infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ)) *
            Complex.exp (Complex.I * (momentumPairing
              (infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ)) (x.1, x.2) : ℂ)) := by
  have hs : Summable (fun y => ‖τ y * shellCovariance D j flavor y‖) := by
    simpa only [norm_mul, hτ, one_mul] using (shellCovariance_summable D j flavor).norm
  unfold infraredTorusImageCovariance
  rw [infraredTwistedPeriodization_fourier_inversion Γ _ hs]
  simp_rw [shellCovariance_shifted_character_coefficient D j flavor Γ τ hτ,
    infraredShiftedCharacter_planeWave Γ τ hτ]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ hχ
  ring

/-- The exact Gram representation of the actual image covariance,
with squared norms equal to the normalized spectral absolute mass.
Counting the supported modes then gives the source scale bound. -/
theorem shellCovariance_torus_image_gram
    (D : InfraredShellData) (j : ℕ) (flavor : Fin 2)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1) :
    let point := fun χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ =>
      infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ)
    let v : ℝ := (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℝ)⁻¹
    ∃ A B : (ℤ × ℤ) → Lp ℂ 2 (infraredDiscreteMomentumMeasure Finset.univ point v),
      (∀ x y, infraredTorusImageCovariance Γ τ (shellCovariance D j flavor) (x - y) =
        ⟪A x, B y⟫_ℂ) ∧
      (∀ x, ‖A x‖ ^ 2 = v * ∑ χ, ‖shellMultiplier D j flavor (point χ)‖) ∧
      (∀ y, ‖B y‖ ^ 2 = v * ∑ χ, ‖shellMultiplier D j flavor (point χ)‖) := by
  intro point v
  obtain ⟨A, B, hi, hA, hB⟩ := infraredDiscreteGram_representation Finset.univ point v
    (by positivity) (shellMultiplier D j flavor)
  refine ⟨fun x => A (x.1, x.2), fun y => B (y.1, y.2), ?_, ?_, ?_⟩
  · intro x y
    rw [shellCovariance_torus_image_fourier D j flavor Γ τ hτ]
    convert hi (x.1, x.2) (y.1, y.2) using 1 <;>
      simp [v, point, Int.cast_sub]
  · exact fun x => hA (x.1, x.2)
  · exact fun y => hB (y.1, y.2)

end TiltedIsing.Impl.RG
