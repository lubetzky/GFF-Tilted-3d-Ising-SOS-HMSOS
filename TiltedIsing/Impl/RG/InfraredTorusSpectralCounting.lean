-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredTorusImageGram
public import TiltedIsing.Impl.RG.InfraredTorusGrid
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

/-! # Counting the actual shifted spectrum

See the proof of Corollary 5.35 [`cor:infrared-torus`]. The frequencies of the image covariance obey reciprocal
lattice congruences. In particular, their multiplicities are not assumed
or bounded by a separately supplied spectral counting hypothesis.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Unitary characters with the same Brillouin momentum agree on the
whole lattice. -/
theorem infraredCharacterMomentum_injective_on_unitary
    (α β : AddChar (ℤ × ℤ) ℂ) (hα : ∀ x, ‖α x‖ = 1) (hβ : ∀ x, ‖β x‖ = 1)
    (h : infraredCharacterMomentum α = infraredCharacterMomentum β) : α = β := by
  ext x
  rw [infraredCharacterMomentum_apply α hα, infraredCharacterMomentum_apply β hβ, h]

/-- Distinct quotient characters give distinct shifted frequencies. -/
theorem infraredShiftedCharacter_momentum_injective
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1) :
    Function.Injective (fun χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ =>
      infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ)) := by
  intro χ ψ h
  have hu (η : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) (x : ℤ × ℤ) :
      ‖infraredShiftedCharacter Γ τ η x‖ = 1 := by
    simp only [infraredShiftedCharacter, AddChar.div_apply, AddChar.compAddMonoidHom_apply,
      map_neg, norm_mul, hτ, η.norm_apply, mul_one]
  have he := infraredCharacterMomentum_injective_on_unitary _ _ (hu χ) (hu ψ) h
  apply AddChar.compAddMonoidHom_injective_left (QuotientAddGroup.mk' Γ)
    (QuotientAddGroup.mk'_surjective Γ)
  exact div_right_injective he

/-- Frequencies of the same boundary character differ by reciprocal
periods: pairing with any direct period changes by an integer times `2π`.
-/
theorem infraredTorus_character_resonance
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
    (χ ψ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) (γ : Γ) :
    ∃ z : ℤ,
      momentumPairing (infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ))
        ((γ.val).1, (γ.val).2) =
      momentumPairing (infraredCharacterMomentum (infraredShiftedCharacter Γ τ ψ))
        ((γ.val).1, (γ.val).2) + 2 * Real.pi * z := by
  have hχ := infraredShiftedCharacter_planeWave Γ τ hτ χ γ
  have hψ := infraredShiftedCharacter_planeWave Γ τ hτ ψ γ
  have hγ : (γ.val : (ℤ × ℤ) ⧸ Γ) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr γ.property
  rw [hγ, AddChar.map_zero_eq_one] at hχ hψ
  have he := hχ.trans hψ.symm
  obtain ⟨z, hz⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  refine ⟨z, ?_⟩
  have hi := congrArg Complex.im hz
  simpa [Complex.mul_im, mul_comm, mul_left_comm, mul_assoc] using hi

/-- Reciprocal integer label relative to the trivial quotient character,
for two specified independent direct periods. The definition applies to
every character; it has no off-spectrum branch. -/
@[expose] noncomputable def infraredTorusFrequencyIndex
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
    (γ₁ γ₂ : Γ) (χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) : ℤ × ℤ :=
  (Classical.choose (infraredTorus_character_resonance Γ τ hτ χ 0 γ₁),
    Classical.choose (infraredTorus_character_resonance Γ τ hτ χ 0 γ₂))

/-- The two reciprocal coordinates recover both period pairings. -/
theorem infraredTorusFrequencyIndex_spec
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
    (γ₁ γ₂ : Γ) (χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) :
    let p := infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ)
    let p₀ := infraredCharacterMomentum (infraredShiftedCharacter Γ τ 0)
    let z := infraredTorusFrequencyIndex Γ τ hτ γ₁ γ₂ χ
    momentumPairing p (γ₁.val.1, γ₁.val.2) =
      momentumPairing p₀ (γ₁.val.1, γ₁.val.2) + 2 * Real.pi * z.1 ∧
    momentumPairing p (γ₂.val.1, γ₂.val.2) =
      momentumPairing p₀ (γ₂.val.1, γ₂.val.2) + 2 * Real.pi * z.2 :=
  ⟨Classical.choose_spec (infraredTorus_character_resonance Γ τ hτ χ 0 γ₁),
    Classical.choose_spec (infraredTorus_character_resonance Γ τ hτ χ 0 γ₂)⟩

/-- Independent direct periods make the reciprocal integer labeling
injective, so the rectangle count counts the actual Fourier modes. -/
theorem infraredTorusFrequencyIndex_injective
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1) (γ₁ γ₂ : Γ)
    (hsep : Function.Injective (fun p : ℝ × ℝ =>
      (momentumPairing p (γ₁.val.1, γ₁.val.2), momentumPairing p (γ₂.val.1, γ₂.val.2)))) :
    Function.Injective (infraredTorusFrequencyIndex Γ τ hτ γ₁ γ₂) := by
  intro χ ψ he
  apply infraredShiftedCharacter_momentum_injective Γ τ hτ
  apply hsep
  have hχ := infraredTorusFrequencyIndex_spec Γ τ hτ γ₁ γ₂ χ
  have hψ := infraredTorusFrequencyIndex_spec Γ τ hτ γ₁ γ₂ ψ
  dsimp only at hχ hψ
  rw [he] at hχ
  exact Prod.ext (hχ.1.trans hψ.1.symm) (hχ.2.trans hψ.2.symm)

end TiltedIsing.Impl.RG
