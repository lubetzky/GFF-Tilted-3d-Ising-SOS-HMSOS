-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.TorusPressureGoodGrid
import Mathlib.Tactic

/-! # Analytic logarithmic-pressure input for the four actual seam determinants

The selected determinant attains the pressure asymptotically, and all four
determinant norms have at most that exponential rate. The comparison with
the positive matching partition function is the separate  parity task.
-/

public section

open Classical Filter
open scoped Topology

namespace TiltedIsing.Impl.Dimers

open RG

/-- A sequence among the four actual Kasteleyn seams attains the frozen
pressure. Good-grid existence and separation have both been proved. -/
theorem squareTorusSeamDet_exists_pressure_limit (w : LiquidHoneycombWeights) :
    ∃ τ : ℕ → Bool × Bool,
      Tendsto (fun n => (((n + 3 : ℕ) : ℝ) ^ 2)⁻¹ *
        Real.log ‖Matrix.det (squareTorusTwistedKasteleynMatrix n w
          (squareTorusSeamSign (τ n).1) (squareTorusSeamSign (τ n).2))‖)
        atTop (𝓝 (freeDimerPressure w)) := by
  have hfirst (n : ℕ) : ∃ b : Bool,
      pressureTaggedTwist n (pressureGoodOffset w n) = squareTorusSeamSign b :=
    pressureTaggedTwist_is_seam_of_halfOffset n _ (pressureSeparatedOffset_cases _)
  have hsecond (n : ℕ) : ∃ b : Bool,
      pressureTaggedTwist n 0 = squareTorusSeamSign b :=
    pressureTaggedTwist_is_seam_of_halfOffset n 0 (Or.inl rfl)
  choose b₁ hb₁ using hfirst
  choose b₂ hb₂ using hsecond
  refine ⟨fun n => (b₁ n, b₂ n), ?_⟩
  have h := pressureGoodGrid_determinant_tendsto w
  simp_rw [hb₁, hb₂] at h
  exact h

/-- Every actual seam-choice sequence satisfies the pressure exponential
upper bound, even if some of its determinants vanish. -/
theorem squareTorusSeamDet_eventually_le_pressure_sequence
    (w : LiquidHoneycombWeights) (b : ℕ → Bool × Bool) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ‖Matrix.det (squareTorusTwistedKasteleynMatrix n w
      (squareTorusSeamSign (b n).1) (squareTorusSeamSign (b n).2))‖ ≤
      Real.exp ((((n + 3 : ℕ) : ℝ) ^ 2) * (freeDimerPressure w + ε)) := by
  choose τ₁ hτ₁ heq₁ using fun n => pressureTaggedTwist_realizes_seam n (b n).1
  choose τ₂ hτ₂ heq₂ using fun n => pressureTaggedTwist_realizes_seam n (b n).2
  have hτbound₁ (n : ℕ) : τ₁ n ∈ Set.Icc (0 : ℝ) 1 := by
    rcases hτ₁ n with h | h <;> rw [h] <;> norm_num
  have hτbound₂ (n : ℕ) : τ₂ n ∈ Set.Icc (0 : ℝ) 1 := by
    rcases hτ₂ n with h | h <;> rw [h] <;> norm_num
  have h := squareTorusTwistedDet_eventually_le_pressure w τ₁ τ₂ hτbound₁ hτbound₂ ε hε
  filter_upwards [h] with n hn
  simpa only [heq₁, heq₂] using hn

/-- Uniform upper bound over all four actual seam determinants. -/
theorem squareTorusSeamDet_eventually_le_pressure
    (w : LiquidHoneycombWeights) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ b₁ b₂ : Bool,
      ‖Matrix.det (squareTorusTwistedKasteleynMatrix n w
        (squareTorusSeamSign b₁) (squareTorusSeamSign b₂))‖ ≤
      Real.exp ((((n + 3 : ℕ) : ℝ) ^ 2) * (freeDimerPressure w + ε)) := by
  apply Filter.eventually_all.mpr
  intro b₁
  apply Filter.eventually_all.mpr
  intro b₂
  exact squareTorusSeamDet_eventually_le_pressure_sequence w (fun _ => (b₁, b₂)) ε hε

end TiltedIsing.Impl.Dimers
