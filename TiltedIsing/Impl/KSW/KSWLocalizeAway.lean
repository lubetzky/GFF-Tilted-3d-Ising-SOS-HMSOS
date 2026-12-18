-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWNodeExtra
public import TiltedIsing.Impl.KSW.KSWLogFourthDeriv

/-! # KSW Lemma 6.3, S5: fourth derivative of `log P` away from the nodes

Slice form: along every line `s ↦ x + s v` of the chart, at a point `x + t v` at distance `≥ δ`
from every node and lattice translate, `|(d/ds)⁴ log P(chart(x + s v))| ≤ K ‖v‖⁴`, with `K`
independent of `x, v, t`. -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Filter MeasureTheory
open scoped Classical Topology ContDiff

noncomputable section

variable {P : TorusPoint → ℝ} {m : ℕ} {zeros : Fin (m + 1) → TorusPoint}
  {H : Fin (m + 1) → Hessian}

theorem ksw_loc_logP_slice_away (hS : KSWHyp P zeros H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x v : I2 → ℝ) (t : ℝ),
      (∀ (j : Fin (m + 1)) (k : I2 → ℤ), δ ≤ ‖(x + t • v) - (kswNodes zeros j + kswLat k)‖) →
        |iteratedDeriv 4 (fun s : ℝ => Real.log ((P ∘ torusChart) (x + s • v))) t| ≤ K * ‖v‖ ^ 4 := by
  obtain ⟨c, hc, hcl⟩ := hS.away_lower hδ
  obtain ⟨hB, -⟩ := hS.deriv_bounds
  obtain ⟨B1, h1⟩ := hB 1
  obtain ⟨B2, h2⟩ := hB 2
  obtain ⟨B3, h3⟩ := hB 3
  obtain ⟨B4, h4⟩ := hB 4
  have hB1 : 0 ≤ B1 := (norm_nonneg _).trans (h1 0)
  have hB2 : 0 ≤ B2 := (norm_nonneg _).trans (h2 0)
  have hB3 : 0 ≤ B3 := (norm_nonneg _).trans (h3 0)
  have hB4 : 0 ≤ B4 := (norm_nonneg _).trans (h4 0)
  set b1 := B1 / c
  set b2 := B2 / c
  set b3 := B3 / c
  set b4 := B4 / c
  have hb1 : 0 ≤ b1 := by positivity
  have hb2 : 0 ≤ b2 := by positivity
  have hb3 : 0 ≤ b3 := by positivity
  have hb4 : 0 ≤ b4 := by positivity
  refine ⟨6 * b1 ^ 4 + 12 * b1 ^ 2 * b2 + 3 * b2 ^ 2 + 4 * b1 * b3 + b4, by positivity,
    fun x v t hfar => ?_⟩
  set a : ℝ → ℝ := fun s => (P ∘ torusChart) (x + s • v) with ha
  have hF : ContDiff ℝ ∞ (P ∘ torusChart) := hS.contDiff
  have hacd : ContDiff ℝ ∞ a :=
    hF.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hat : c ≤ a t := hcl _ hfar
  set U : Set ℝ := {s | 0 < a s} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const hacd.continuous
  have hpos : ∀ y ∈ U, 0 < a y := fun y hy => hy
  have htU : t ∈ U := lt_of_lt_of_le hc hat
  have hL : ∀ (j : ℕ) (B : ℝ), (∀ y, ‖iteratedFDeriv ℝ j (P ∘ torusChart) y‖ ≤ B) →
      |kswL a j t| ≤ (B / c) * ‖v‖ ^ j := by
    intro j B hj
    have hd := ksw_iteratedDeriv_slice_le hF x v j t
    have hd' : |iteratedDeriv j a t| ≤ B * ‖v‖ ^ j :=
      hd.trans (by gcongr; exact hj _)
    unfold kswL
    rw [abs_div, abs_of_pos (lt_of_lt_of_le hc hat)]
    calc |iteratedDeriv j a t| / a t ≤ (B * ‖v‖ ^ j) / c := by
          apply div_le_div₀ ((abs_nonneg _).trans hd') hd' hc hat
      _ = _ := by ring
  have l1 := hL 1 B1 h1
  have l2 := hL 2 B2 h2
  have l3 := hL 3 B3 h3
  have l4 := hL 4 B4 h4
  rw [ksw_log_fourth_deriv hacd hUo hpos t htU]
  set w := ‖v‖ with hw
  have hw0 : 0 ≤ w := norm_nonneg _
  set x1 := kswL a 1 t
  set x2 := kswL a 2 t
  set x3 := kswL a 3 t
  set x4 := kswL a 4 t
  have e1 : |x1| ≤ b1 * w := by simpa using l1
  have e2 : |x2| ≤ b2 * w ^ 2 := l2
  have e3 : |x3| ≤ b3 * w ^ 3 := l3
  have e4 : |x4| ≤ b4 * w ^ 4 := l4
  have p1 : |x1| ^ 4 ≤ (b1 * w) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) e1 4
  have p2 : |x1| ^ 2 ≤ (b1 * w) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) e1 2
  have p3 : |x2| ^ 2 ≤ (b2 * w ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) e2 2
  have q2 : |x1| ^ 2 * |x2| ≤ (b1 * w) ^ 2 * (b2 * w ^ 2) :=
    mul_le_mul p2 e2 (abs_nonneg _) (by positivity)
  have q4 : |x1| * |x3| ≤ (b1 * w) * (b3 * w ^ 3) :=
    mul_le_mul e1 e3 (abs_nonneg _) (by positivity)
  have t1 : |6 * x1 ^ 4| = 6 * |x1| ^ 4 := by
    rw [abs_mul, abs_pow]; norm_num
  have t2 : |12 * x1 ^ 2 * x2| = 12 * (|x1| ^ 2 * |x2|) := by
    rw [abs_mul, abs_mul, abs_pow]; norm_num; ring
  have t3 : |3 * x2 ^ 2| = 3 * |x2| ^ 2 := by
    rw [abs_mul, abs_pow]; norm_num
  have t4 : |4 * x1 * x3| = 4 * (|x1| * |x3|) := by
    rw [abs_mul, abs_mul]; norm_num; ring
  have hsum : 6 * (b1 * w) ^ 4 + 12 * ((b1 * w) ^ 2 * (b2 * w ^ 2)) + 3 * (b2 * w ^ 2) ^ 2
      + 4 * ((b1 * w) * (b3 * w ^ 3)) + b4 * w ^ 4 =
      (6 * b1 ^ 4 + 12 * b1 ^ 2 * b2 + 3 * b2 ^ 2 + 4 * b1 * b3 + b4) * w ^ 4 := by ring
  have s1 := abs_le.1 (show |6 * x1 ^ 4| ≤ 6 * (b1 * w) ^ 4 by rw [t1]; linarith)
  have s2 := abs_le.1 (show |12 * x1 ^ 2 * x2| ≤ 12 * ((b1 * w) ^ 2 * (b2 * w ^ 2)) by
    rw [t2]; linarith)
  have s3 := abs_le.1 (show |3 * x2 ^ 2| ≤ 3 * (b2 * w ^ 2) ^ 2 by rw [t3]; linarith)
  have s4 := abs_le.1 (show |4 * x1 * x3| ≤ 4 * ((b1 * w) * (b3 * w ^ 3)) by rw [t4]; linarith)
  have s5 := abs_le.1 e4
  rw [abs_le]
  constructor <;> linarith [s1.1, s1.2, s2.1, s2.2, s3.1, s3.2, s4.1, s4.2, s5.1, s5.2]

end

end TiltedIsing.KSWDraft

