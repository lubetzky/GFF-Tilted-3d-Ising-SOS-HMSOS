-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingResidualFarCell
import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
import Mathlib.Tactic

/-! # Near-cell bound through the stopping scale -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers

private theorem lastMode_radius_le_normalization_of_stopping
    {a b d A : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hA : 0 ≤ A) :
    ∃ N₀ : ℝ, ∀ {N Z : ℝ}, 0 < N → N₀ ≤ N → ∀ j : ℕ,
      b ≤ N * (d / 2 ^ j) → (3 / 4 : ℝ) ^ j ≤ Z → A / N ≤ a * Z := by
  obtain ⟨j₀, hj₀⟩ := exists_pow_lt_of_lt_one (show 0 < a / (A * d / b + 1) by positivity)
    (by norm_num : (2 / 3 : ℝ) < 1)
  refine ⟨A / (a * (3 / 4 : ℝ) ^ j₀), fun {N Z} hN hlarge j hstop hZ => ?_⟩
  have hpow (k : ℕ) : 0 < (3 / 4 : ℝ) ^ k := by positivity
  by_cases hj : j ≤ j₀
  · have hlo : (3 / 4 : ℝ) ^ j₀ ≤ Z :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj).trans hZ
    apply (div_le_iff₀ hN).mpr
    have h := (div_le_iff₀ (mul_pos ha (hpow j₀))).mp hlarge
    rw [mul_comm (a * Z)]
    exact h.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hlo ha.le) hN.le)
  · have hbase : (2 / 3 : ℝ) ^ j ≤ (2 / 3 : ℝ) ^ j₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hr : A * d / b * (2 / 3 : ℝ) ^ j ≤ a := by
      have h₁ := mul_le_mul_of_nonneg_left hbase (show 0 ≤ A * d / b by positivity)
      have h₂ := (lt_div_iff₀ (by positivity : 0 < A * d / b + 1)).mp hj₀
      nlinarith [show 0 ≤ (2 / 3 : ℝ) ^ j₀ by positivity]
    have ht : A / N ≤ (A * d / b) / 2 ^ j := by
      have h : b ≤ N * d / 2 ^ j := by simpa only [mul_div_assoc] using hstop
      apply (div_le_iff₀ hN).mpr
      calc
        A = (A / b) * b := by field_simp
        _ ≤ (A / b) * (N * d / 2 ^ j) := mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by ring
    refine ht.trans ((?_ : (A * d / b) / 2 ^ j ≤ a * (3 / 4 : ℝ) ^ j).trans ?_)
    · calc
        _ = (A * d / b * (2 / 3 : ℝ) ^ j) * (3 / 4 : ℝ) ^ j := by
          rw [mul_assoc, ← mul_pow]
          rw [show (2 / 3 : ℝ) * (3 / 4) = (2 : ℝ)⁻¹ by norm_num, inv_pow, div_eq_mul_inv]
        _ ≤ _ := mul_le_mul_of_nonneg_right hr (hpow j).le
    · exact mul_le_mul_of_nonneg_left hZ ha.le

/-- The positive matched normalization is bounded below by the cumulative
product of the per-shell lower bounds (1-|z_{j+1}| \geq 3/4). -/
theorem lastMode_referenceNormalization_lower_of_smallRatios
    (Z : ℕ → ℝ) (hbase : Z 0 = 1) (hZ : ∀ k, 0 < Z k) (j : ℕ) :
    let z k := Z (k + 1) / Z k - 1
    (∀ k < j, |z k| ≤ 1 / 4) → (3 / 4 : ℝ) ^ j ≤ Z j := by
  intro z hz
  let u : ℕ → ℝ := fun k => match k with
    | 0 => 0
    | k + 1 => z k
  have hstep (k : ℕ) : Z (k + 1) = Z k * (1 + u (k + 1)) := by
    have hZn : Z k ≠ 0 := (hZ k).ne'
    change Z (k + 1) = Z k * (1 + (Z (k + 1) / Z k - 1))
    field_simp
    ring
  exact (criticalNormalization_cumulative_bounds (by norm_num) le_rfl
    u Z hbase hstep j (by
      intro k hk
      cases k with
      | zero => norm_num [u]
      | succ k => exact hz k (by omega))).1

/-- Cumulative scalar lower bound for the matched history. -/
theorem LastModeMatchedDispersion.referenceNormalization_lower_of_smallRatios
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (j : ℕ) :
    let Z := M.bulk.referenceNormalization
    let z k := Z (k + 1) / Z k - 1
    (∀ k < j, |z k| ≤ 1 / 4) → (3 / 4 : ℝ) ^ j ≤ Z j := by
  apply lastMode_referenceNormalization_lower_of_smallRatios _ _ M.bulk.referenceNormalization_pos
  rw [M.bulk.referenceNormalization_eq_flow, M.bulk.flow.referenceNormalization_zero]

/-- The actual near cells satisfy the (N^{-1}) error bound in the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. The lower stopping bound and the cumulative matched
normalization control both chart radii at every integrated shell. -/
theorem LastModeMatchedDispersion.residualNearCell_le_of_stopping
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) {H R b : ℝ} (hH : 0 ≤ H)
    (hR : 0 ≤ R) (hb : 0 < b) :
    ∃ K N₀ : ℝ, 0 ≤ K ∧ ∀ (T : RGTorusShape),
      rgTorusShapeNorm T ≤ H → 2 * H < (T.scale : ℝ) → N₀ ≤ (T.scale : ℝ) →
      ∀ j : ℕ, b ≤ (T.scale : ℝ) * infraredScale M.infrared.shell j →
      let Z := M.bulk.referenceNormalization
      let z k := Z (k + 1) / Z k - 1
      (∀ k ≤ j, |z k| ≤ 1 / 4) → ∀ (ν : Fin 2) (x : ℝ × ℝ),
      dist (rgFourierProjection x) (rgFourierProjection (M.infrared.shell.p ν)) ≤ R / (T.scale : ℝ) →
      ‖lastModeResidualCellError T M.infrared (Z j) (z j) j ν x‖ ≤
        K * |z j| * (Z j)⁻¹ / (T.scale : ℝ) := by
  obtain ⟨a, B, ha, hB, hnear⟩ := lastMode_residualCellError_near_le_of_radii M.infrared
  let d := M.infrared.shell.dStar.1
  let A := Real.sqrt 2 * (R + 2 * Real.pi * H)
  have hd : 0 < d := M.infrared.shell.dStar.property
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨N₀, hN₀⟩ := lastMode_radius_le_normalization_of_stopping ha hb hd hA
  refine ⟨2 * B * A, max N₀ (A / (4 * d)), by positivity, ?_⟩
  intro T hshape hN hlarge j hstop Z z hz ν x hx
  have hNpos : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hlo := M.referenceNormalization_lower_of_smallRatios j (fun k hk => hz k hk.le)
  have hchart : A / (T.scale : ℝ) ≤ 4 * d := by
    apply (div_le_iff₀ hNpos).mpr
    exact (div_le_iff₀ (mul_pos (by norm_num) hd)).mp
      ((le_max_right _ _).trans hlarge) |>.trans_eq (mul_comm _ _)
  have hnorm := hN₀ hNpos ((le_max_left _ _).trans hlarge) j hstop hlo
  have hρ : Real.sqrt 2 * ((R + 2 * Real.pi * H) / (T.scale : ℝ)) = A / (T.scale : ℝ) := by
    dsimp only [A]
    ring
  have h := hnear T hshape hH hN hR (M.bulk.referenceNormalization_pos j) (hz j le_rfl)
    j ν x hx (by rwa [hρ]) (by rwa [hρ])
  rw [hρ] at h
  exact h.trans_eq (by ring)

end TiltedIsing.Impl.Transfer
