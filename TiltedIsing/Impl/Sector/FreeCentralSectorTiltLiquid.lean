-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorFourTerms

import TiltedIsing.Impl.Transfer.FreeWeightUniform

/-! # The four determinant terms at the actual logarithmic tilt -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge
open scoped BigOperators Classical Matrix

noncomputable section

/-- A bound on each log-weight increment in terms of the inverse period scale. -/
theorem freeSectorLogWeightTilt_abs_le (T : RGTorusShape) (H : ℝ)
    (hT : rgTorusShapeNorm T ≤ H) (t : ℝ × ℝ) (i : Fin 3) :
    |freeSectorLogWeightTilt T t i| ≤ 2 * (H / (T.scale : ℝ)) * ‖t‖ := by
  obtain ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩ := torusCut_inverse_bounds T H hT
  have hH := (abs_nonneg _).trans h₁₁
  have h (a b : ℝ) (ha : |a| ≤ H / (T.scale : ℝ)) (hb : |b| ≤ H / (T.scale : ℝ)) :
      |a * t.1 + b * t.2| ≤ 2 * (H / (T.scale : ℝ)) * ‖t‖ := by
    have ht₁ : |t.1| ≤ ‖t‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le t
    have ht₂ : |t.2| ≤ ‖t‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le t
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, two_mul, add_mul]
    exact add_le_add (mul_le_mul ha ht₁ (abs_nonneg _) hH)
      (mul_le_mul hb ht₂ (abs_nonneg _) hH)
  fin_cases i
  · change |(0 : ℝ)| ≤ _
    simp only [abs_zero]
    positivity
  · exact h _ _ h₁₁ h₂₁
  · change |-(T.basis.i₁₂ * t.1 + T.basis.i₂₂ * t.2)| ≤ _
    rw [abs_neg]
    exact h _ _ h₁₂ h₂₂

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. Compact density set and shape bound
precede a common threshold. All weights tilted by a parameter of norm at
most one stay in the liquid triangle and retain the normalized first weight. -/
theorem freeSectorTiltedWeights_liquid (K : Set OpenDensitySimplex) (hK : IsCompact K) (H : ℝ) :
    ∃ N₀ : ℕ, ∀ (T : RGTorusShape), N₀ ≤ (T.scale : ℕ) → rgTorusShapeNorm T ≤ H →
      ∀ ρ ∈ K, ∀ t : ℝ × ℝ, ‖t‖ ≤ 1 →
        let w := freeSectorTiltedWeights T ρ t
        w 0 = 1 ∧ 0 < w 1 ∧ 0 < w 2 ∧ 1 < w 1 + w 2 ∧
          w 1 < 1 + w 2 ∧ w 2 < 1 + w 1 := by
  by_cases hne : K.Nonempty
  · let b (ρ : OpenDensitySimplex) := freeWeights ρ 1
    let c (ρ : OpenDensitySimplex) := freeWeights ρ 2
    let gap (ρ : OpenDensitySimplex) := min (b ρ + c ρ - 1)
      (min (1 + c ρ - b ρ) (1 + b ρ - c ρ))
    have hb : Continuous b := Transfer.continuous_freeWeights 1
    have hc : Continuous c := Transfer.continuous_freeWeights 2
    have hg : Continuous gap := ((hb.add hc).sub continuous_const).min
      (((continuous_const.add hc).sub hb).min ((continuous_const.add hb).sub hc))
    obtain ⟨ρ₁, _, hmin⟩ := hK.exists_isMinOn hne hg.continuousOn
    obtain ⟨ρ₂, _, hmax⟩ := hK.exists_isMaxOn hne (hb.max hc).continuousOn
    let g := gap ρ₁
    let A := max (b ρ₂) (c ρ₂)
    obtain ⟨h₁, h₂, h₃⟩ := freeSectorWeights_triangle ρ₁
    have hgpos : 0 < g := lt_min (sub_pos.mpr h₁)
      (lt_min (sub_pos.mpr h₂) (sub_pos.mpr h₃))
    have hA : 0 < A := (Transfer.freeWeights_positive ρ₂ 1).trans_le (le_max_left _ _)
    let η := g / (4 * A)
    have hη : 0 < η := by dsimp [η]; positivity
    have hec : ContinuousAt Real.exp (0 : ℝ) := Real.continuous_exp.continuousAt
    obtain ⟨δ, hδ, hδexp⟩ := Metric.continuousAt_iff.mp hec η hη
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * H / δ)
    refine ⟨N₀, fun T hN hT ρ hρ t ht => ?_⟩
    let w := freeSectorTiltedWeights T ρ t
    have hn : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
    have hn' : (N₀ : ℝ) ≤ (T.scale : ℝ) := by exact_mod_cast hN
    have hlim : 2 * (H / (T.scale : ℝ)) < δ := by
      rw [← mul_div_assoc, div_lt_iff₀ hn]
      have h := (div_lt_iff₀ hδ).mp (hN₀.trans_le hn')
      linarith
    have hH : 0 ≤ H / (T.scale : ℝ) :=
      (abs_nonneg _).trans (torusCut_inverse_bounds T H hT).1
    have hchange (i : Fin 3) (hAi : freeWeights ρ i ≤ A) :
        |w i - freeWeights ρ i| ≤ g / 4 := by
      have htδ : |freeSectorLogWeightTilt T t i| < δ :=
        (freeSectorLogWeightTilt_abs_le T H hT t i).trans_lt
          ((mul_le_of_le_one_right (by positivity) ht).trans_lt hlim)
      have he : |Real.exp (freeSectorLogWeightTilt T t i) - 1| < η := by
        simpa only [Real.dist_eq, Real.exp_zero] using
          hδexp (by simpa only [Real.dist_eq, sub_zero] using htδ)
      have hi := Transfer.freeWeights_positive ρ i
      change |freeWeights ρ i * Real.exp (freeSectorLogWeightTilt T t i) - freeWeights ρ i| ≤ _
      rw [show freeWeights ρ i * Real.exp (freeSectorLogWeightTilt T t i) - freeWeights ρ i =
          freeWeights ρ i * (Real.exp (freeSectorLogWeightTilt T t i) - 1) by ring,
        abs_mul, abs_of_pos hi]
      exact (mul_le_mul hAi he.le (abs_nonneg _) hA.le).trans_eq (by
        dsimp [η]
        field_simp)
    have hmax' : max (b ρ) (c ρ) ≤ A := hmax hρ
    have hdiff₁ := abs_le.mp (hchange 1 ((le_max_left (b ρ) (c ρ)).trans hmax'))
    have hdiff₂ := abs_le.mp (hchange 2 ((le_max_right (b ρ) (c ρ)).trans hmax'))
    have hgap : g ≤ gap ρ := hmin hρ
    change w 0 = 1 ∧ 0 < w 1 ∧ 0 < w 2 ∧ 1 < w 1 + w 2 ∧
      w 1 < 1 + w 2 ∧ w 2 < 1 + w 1
    refine ⟨by simp [w, freeSectorTiltedWeights, show freeWeights ρ 0 = 1 from rfl,
      freeSectorLogWeightTilt],
      mul_pos (Transfer.freeWeights_positive ρ 1) (Real.exp_pos _),
      mul_pos (Transfer.freeWeights_positive ρ 2) (Real.exp_pos _), ?_, ?_, ?_⟩
    · linarith [hgap.trans (min_le_left (b ρ + c ρ - 1) _)]
    · linarith [(hgap.trans (min_le_right (b ρ + c ρ - 1) _)).trans
        (min_le_left (1 + c ρ - b ρ) _)]
    · linarith [(hgap.trans (min_le_right (b ρ + c ρ - 1) _)).trans
        (min_le_right (1 + c ρ - b ρ) (1 + b ρ - c ρ))]
  · exact ⟨0, fun _ _ _ ρ hρ => (hne ⟨ρ, hρ⟩).elim⟩

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. The compact density set and
shape bound determine the large-torus threshold for the exact sum of
four norms at the logarithmic tilts used by the Laplace comparison.
The identity uses the matching-cycle parity calculation. -/
theorem freeSectorTiltedPartition_eq_half_sum_gridNorm
    (K : Set OpenDensitySimplex) (hK : IsCompact K) (H : ℝ) :
    ∃ N₀ : ℕ, ∀ (T : RGTorusShape), N₀ ≤ (T.scale : ℕ) → rgTorusShapeNorm T ≤ H →
      ∀ ρ ∈ K, ∀ t : ℝ × ℝ, ‖t‖ ≤ 1 →
        freeSectorTiltedPartition T ρ t =
          (∑ τ : TorusParityClass, ‖∏ z ∈ freeSectorCharacterGrid T (freeSectorParityTwist τ),
            freeSectorWeightedGridSymbol (fun i => (freeSectorTiltedWeights T ρ t i : ℂ)) z‖) /
            2 := by
  obtain ⟨N₁, hL⟩ := freeSectorTiltedWeights_liquid K hK H
  obtain ⟨N₂, hP⟩ := freeSectorPartition_eq_half_sum_gridNorm H
  refine ⟨max N₁ N₂, fun T hN hT ρ hρ t ht => ?_⟩
  obtain ⟨h0, hb, hc, ha', hb', hc'⟩ := hL T ((le_max_left _ _).trans hN) hT ρ hρ t ht
  exact hP T ((le_max_right _ _).trans hN) hT (freeSectorTiltedWeights T ρ t) h0 hb hc ha' hb' hc'

end

end TiltedIsing.Impl.RG

end
