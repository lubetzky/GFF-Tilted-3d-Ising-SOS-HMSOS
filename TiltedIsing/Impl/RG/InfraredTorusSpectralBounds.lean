-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredTorusSpectralCounting
import Mathlib.Tactic

/-! # Bounds on the actual supported torus frequencies

The reciprocal-mode count in the proof of Corollary 5.35 [`cor:infrared-torus`], deduced from two independent
direct periods and their scaled norm bound. The affine shift is retained
throughout, so the estimate is uniform in the boundary character.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The shifted frequencies in a ball satisfy the rectangle count, with
no multiplicity or spectral-density assumption. The pairing bound follows
from the scaled direct-basis bound in Corollary 5.35 [`cor:infrared-torus`]. -/
theorem infraredTorus_actual_frequency_ball_card
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1) (γ₁ γ₂ : Γ)
    (hsep : Function.Injective (fun p : ℝ × ℝ =>
      (momentumPairing p (γ₁.val.1, γ₁.val.2), momentumPairing p (γ₂.val.1, γ₂.val.2))))
    (B n r : ℝ) (hB : 0 ≤ B) (hn : 0 ≤ n) (hr : 0 ≤ r)
    (hpair : ∀ p : ℝ × ℝ,
      |momentumPairing p (γ₁.val.1, γ₁.val.2)| ≤ B * n * momentumNorm p ∧
      |momentumPairing p (γ₂.val.1, γ₂.val.2)| ≤ B * n * momentumNorm p)
    (S : Finset (AddChar ((ℤ × ℤ) ⧸ Γ) ℂ))
    (hS : ∀ χ ∈ S,
      momentumNorm (infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ)) ≤ r) :
    (S.card : ℝ) ≤ (B * n * r / Real.pi + 1) ^ 2 := by
  let idx := infraredTorusFrequencyIndex Γ τ hτ γ₁ γ₂
  let p₀ := infraredCharacterMomentum (infraredShiftedCharacter Γ τ 0)
  let a₁ := momentumPairing p₀ (γ₁.val.1, γ₁.val.2)
  let a₂ := momentumPairing p₀ (γ₂.val.1, γ₂.val.2)
  let R := B * n * r / (2 * Real.pi)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hb := infrared_integer_rectangle_card (S.image idx)
    (-a₁ / (2 * Real.pi), -a₂ / (2 * Real.pi)) R hR
  have hbound : ∀ z ∈ S.image idx,
      |(z.1 : ℝ) - -a₁ / (2 * Real.pi)| ≤ R ∧
        |(z.2 : ℝ) - -a₂ / (2 * Real.pi)| ≤ R := by
    intro z hz
    obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp hz
    let p := infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ)
    have hi := infraredTorusFrequencyIndex_spec Γ τ hτ γ₁ γ₂ χ
    change momentumPairing p (γ₁.val.1, γ₁.val.2) = a₁ + 2 * Real.pi * (idx χ).1 ∧
      momentumPairing p (γ₂.val.1, γ₂.val.2) = a₂ + 2 * Real.pi * (idx χ).2 at hi
    have hpb := hpair p
    have hrad := mul_le_mul_of_nonneg_left (hS χ hχ) (mul_nonneg hB hn)
    have hx : ((idx χ).1 : ℝ) - -a₁ / (2 * Real.pi) =
        momentumPairing p (γ₁.val.1, γ₁.val.2) / (2 * Real.pi) := by
      apply (eq_div_iff (by positivity : 2 * Real.pi ≠ 0)).mpr
      field_simp
      linarith [hi.1]
    have hy : ((idx χ).2 : ℝ) - -a₂ / (2 * Real.pi) =
        momentumPairing p (γ₂.val.1, γ₂.val.2) / (2 * Real.pi) := by
      apply (eq_div_iff (by positivity : 2 * Real.pi ≠ 0)).mpr
      field_simp
      linarith [hi.2]
    rw [hx, hy, abs_div, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact ⟨div_le_div_of_nonneg_right (hpb.1.trans hrad) (by positivity),
      div_le_div_of_nonneg_right (hpb.2.trans hrad) (by positivity)⟩
  have hc := hb hbound
  rw [Finset.card_image_of_injective S
    (infraredTorusFrequencyIndex_injective Γ τ hτ γ₁ γ₂ hsep)] at hc
  convert hc using 1
  dsimp [R]
  congr 1
  field_simp
  <;> ring

/-- At the finite-volume stopping radius, the actual surviving spectral
modes are bounded uniformly in the unitary boundary character. -/
theorem infraredTorus_actual_final_frequency_card
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1) (γ₁ γ₂ : Γ)
    (hsep : Function.Injective (fun p : ℝ × ℝ =>
      (momentumPairing p (γ₁.val.1, γ₁.val.2), momentumPairing p (γ₂.val.1, γ₂.val.2))))
    (B n r a : ℝ) (hB : 0 ≤ B) (hn : 0 ≤ n) (hr : 0 ≤ r)
    (hstop : n * r ≤ a)
    (hpair : ∀ p : ℝ × ℝ,
      |momentumPairing p (γ₁.val.1, γ₁.val.2)| ≤ B * n * momentumNorm p ∧
      |momentumPairing p (γ₂.val.1, γ₂.val.2)| ≤ B * n * momentumNorm p)
    (S : Finset (AddChar ((ℤ × ℤ) ⧸ Γ) ℂ))
    (hS : ∀ χ ∈ S,
      momentumNorm (infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ)) ≤ r) :
    (S.card : ℝ) ≤ (B * a / Real.pi + 1) ^ 2 := by
  apply (infraredTorus_actual_frequency_ball_card Γ τ hτ γ₁ γ₂ hsep
    B n r hB hn hr hpair S hS).trans
  apply pow_le_pow_left₀ (by positivity)
  have hm := mul_le_mul_of_nonneg_left hstop hB
  have hd := div_le_div_of_nonneg_right hm Real.pi_pos.le
  have hd' : B * n * r / Real.pi ≤ B * a / Real.pi := by
    convert hd using 1 <;> ring
  linarith

end TiltedIsing.Impl.RG
