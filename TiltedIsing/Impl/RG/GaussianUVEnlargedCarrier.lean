-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVFiniteModeCarrier
import Mathlib.Tactic

/-! # Fractional UV shell bounds on an enlarged carrier -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock GMT20Parameters
open MeasureTheory
open scoped InnerProductSpace

/-- The fractional top shell stays on its native finite support inside every
enlarged carrier `Q ≥ N`. Its Gram vectors use the normalized `ςL` grid, with
the physical pullback cost `ς` in both squared norms. -/
theorem packet8GaussianPartialShell_enlargedCarrier_grid_gram
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    (hsize : 8 ≤ packet8UVTorusSize D L) (N : ℤ) (j : ℕ) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (chirality : Bool)
    (hscale : (j : ℝ) + θ = (N : ℝ) -
      Real.logb 2 (packet8UVLengthUnit D)) :
    let σ := packet8UVLengthUnit D
    let T := packet8UVTorusSize D L
    let q := fun z : ℤ × ℤ =>
      ((adaptedMode L z).1 / σ, (adaptedMode L z).2 / σ)
    let S := irModes (gmt20NativeUVRadius N) L
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ Q : ℤ, N ≤ Q →
        ∃ U W : (ℝ × ℝ) → Lp ℂ 2 (infraredDiscreteMomentumMeasure S
          (infraredReciprocalPoint (packet8GaussianUVSpatialReciprocalEquiv D)
            T (1 / 2, 1 / 2)) (T⁻¹ ^ 2)),
          (∀ x y, ((L : ℂ)^2)⁻¹ * (∑ z ∈ S,
            (σ : ℂ)⁻¹ * packet8GaussianPartialShellMultiplier D j θ chirality (q z) *
              Complex.exp (Complex.I *
                (momentumPairing (adaptedMode L z) (x - y) : ℂ))) =
            ⟪U x, W y⟫_ℂ) ∧
          (∀ x, ‖U x‖ ^ 2 ≤ C * σ * Real.rpow 2 (j : ℝ)) ∧
          (∀ y, ‖W y‖ ^ 2 ≤ C * σ * Real.rpow 2 (j : ℝ)) ∧
          (∀ x, (∑' z : ℤ × ℤ,
              packet8GaussianPartialShellMultiplier D j θ chirality (q z) *
                Complex.exp (Complex.I * (momentumPairing (q z) x : ℂ))) =
            ∑ z ∈ S, packet8GaussianPartialShellMultiplier D j θ chirality (q z) *
              Complex.exp (Complex.I * (momentumPairing (q z) x : ℂ))) ∧
          S ⊆ irModes (gmt20NativeUVRadius Q) L := by
  dsimp only
  let σ := packet8UVLengthUnit D
  let T := packet8UVTorusSize D L
  let q := fun z : ℤ × ℤ =>
    ((adaptedMode L z).1 / σ, (adaptedMode L z).2 / σ)
  let S := irModes (gmt20NativeUVRadius N) L
  obtain ⟨C, hC, hgram⟩ :=
    packet8GaussianPartialShell_grid_gram_of_P180_period D hL hsize
  have hσ : 0 < σ := by
    dsimp [σ, packet8UVLengthUnit]
    exact div_pos D.shell.dStar.property
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  have hNpos : 0 < gmt20NativeUVRadius N := by
    unfold gmt20NativeUVRadius
    positivity
  have hQpos (Q : ℤ) : 0 < gmt20NativeUVRadius Q := by
    unfold gmt20NativeUVRadius
    positivity
  have hrad (k : ℤ) : gmt20NativeUVRadius k = 2 * (2 : ℝ)^k := by
    unfold gmt20NativeUVRadius
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    ring
  have hmem (c : ℝ) (hc : 0 < c) (z : ℤ × ℤ) :
      z ∈ irModes c L ↔ planeNorm (adaptedMode L z) < c := by
    constructor
    · intro hz
      exact (Finset.mem_filter.mp hz).2
    · intro hz
      by_contra hnot
      have hnot' :=
        GMT20Parameters.le_planeNorm_of_not_mem_irModes hc hL hnot
      exact (not_lt_of_ge hnot') hz
  refine ⟨C, hC, ?_⟩
  intro Q hNQ
  obtain ⟨houtside, hinside, hsum⟩ :=
    packet8GaussianPartialShellMultiplier_P180_finite_mode_carrier
      D hL N j hθ₀ hθ₁ chirality hscale
  have hpow : (2 : ℝ)^N ≤ (2 : ℝ)^Q :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hNQ
  have hradle : gmt20NativeUVRadius N ≤ gmt20NativeUVRadius Q := by
    rw [hrad N, hrad Q]
    exact mul_le_mul_of_nonneg_left hpow (by norm_num)
  have hsubset : S ⊆ irModes (gmt20NativeUVRadius Q) L := by
    intro z hz
    apply (hmem _ (hQpos Q) z).2
    exact ((hmem _ hNpos z).1 hz).trans_le hradle
  have hsupport : ∀ z, z ∉ S →
      packet8GaussianPartialShellMultiplier D j θ chirality (q z) = 0 := by
    simpa only [S, q] using houtside
  have hbound : ∀ z ∈ S, momentumNorm (q z) ≤ 4 * Real.rpow 2 (j : ℝ) := by
    simpa only [S, q] using hinside
  obtain ⟨U, W, hinner, hzero, hU, hW⟩ :=
    hgram j θ hθ₀ hθ₁ chirality S hbound hsupport
  refine ⟨U, W, hinner, hU, hW, ?_, hsubset⟩
  intro x
  simpa only [S, q] using hsum x

end TiltedIsing.Impl.RG.Weak51

end
