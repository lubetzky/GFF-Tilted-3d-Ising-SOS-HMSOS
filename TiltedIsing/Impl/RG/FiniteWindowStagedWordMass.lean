-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedWordTerms
import Mathlib.Tactic

/-! # The cost of a contraction term 

The contraction `t_s` of the `2p` legs `s` of a term `t` of `2n` legs (`exists_contractionTerm`),
rescaled by the field division `(1+z')⁻¹`, `‖z'‖ ≤ 1/201`, and read at the stage `j + 1`, costs at
most `(201/400)^{n-p} (A_word/H²)^p` times the stage-`j` cost of `t`, `A_word = 16 A`
(`stagedContraction_real`), for every `n`, `p ≤ n`, every number of derivatives. -/

@[expose] public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.RG MeasureTheory
open TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- **The cost of a contraction term** (PROVEN, `H > 0`, `‖z'‖ ≤ 1/201`). -/
theorem StagedTerm.mass_contraction_le {w : Window} {H : ℝ} (hH : 0 < H) (j : ℕ) {z' : ℂ}
    (hz' : ‖z'‖ ≤ 1 / 201) (t t' : StagedTerm w) (s : Finset (Fin t.f))
    (hseven : Even s.card) (hc : t'.coeff = t.coeff) (hf : t'.f = sᶜ.card)
    (hjet : ordinaryJetOrder t'.dirs + ∑ l ∈ s, (t.dirs l).length = ordinaryJetOrder t.dirs)
    (hK : t'.kernel.variation Set.univ ≤
      ENNReal.ofReal ((stagedCovConst * stagedScale j) ^ (s.card / 2) *
        (2 * stagedScale j) ^ ∑ l ∈ s, (t.dirs l).length) * t.kernel.variation Set.univ) :
    (t'.scale (((1 + z')⁻¹) ^ (t'.f / 2))).mass H (j + 1) ≤
      ENNReal.ofReal ((201 / 400) ^ (t.f / 2 - s.card / 2) *
        (stagedWordConst / H ^ 2) ^ (s.card / 2)) * t.mass H j := by
  obtain ⟨n, hn⟩ := t.even_f
  obtain ⟨p, hp⟩ := hseven
  have hsle : s.card ≤ t.f := by simpa using Finset.card_le_univ s
  have hcompl : sᶜ.card = t.f - s.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hpn : p ≤ n := by omega
  have hf2 : t'.f = 2 * (n - p) := by omega
  have hc2 : t'.f / 2 = n - p := by omega
  have htf : t.f = 2 * n := by omega
  have hsc : s.card / 2 = p := by omega
  have htf2 : t.f / 2 = n := by omega
  set dB := ∑ l ∈ s, (t.dirs l).length with hdB
  set b := ordinaryJetOrder t.dirs with hb
  have hdBb : dB ≤ b := by omega
  have hjet' : ordinaryJetOrder t'.dirs = b - dB := by omega
  have hdB4 : dB ≤ 4 * p := by
    have h1 : dB ≤ s.card • 2 :=
      Finset.sum_le_card_nsmul s _ 2 fun l _ => t.dirs_len l
    simp only [smul_eq_mul] at h1
    omega
  have hreal := stagedContraction_real (H := H) (s := stagedScale j) (A := stagedCovConst) hH
    (stagedScale_pos j) stagedCovConst_pos.le hz' n p b dB hpn hdBb hdB4
  have hWc : stagedWordConst / H ^ 2 = 16 * stagedCovConst / H ^ 2 := rfl
  rw [hsc, htf2, hWc]
  have hW' : (H * Real.sqrt (stagedScale (j + 1))) ^ t'.f *
      stagedScale (j + 1) ^ ordinaryJetOrder t'.dirs =
      (H * Real.sqrt (stagedScale j / 2)) ^ (2 * (n - p)) * (stagedScale j / 2) ^ (b - dB) := by
    rw [hjet', hf2, stagedScale_succ]
  have hW : (H * Real.sqrt (stagedScale j)) ^ t.f * stagedScale j ^ ordinaryJetOrder t.dirs =
      (H * Real.sqrt (stagedScale j)) ^ (2 * n) * stagedScale j ^ b := by
    rw [← hb, htf]
  have hnn : 0 ≤ ‖((1 + z')⁻¹) ^ (n - p)‖ := norm_nonneg _
  have hM0 : 0 ≤ (stagedCovConst * stagedScale j) ^ p * (2 * stagedScale j) ^ dB := by
    have := stagedCovConst_pos
    have := stagedScale_pos j
    positivity
  have hW'0 : 0 ≤ (H * Real.sqrt (stagedScale j / 2)) ^ (2 * (n - p)) *
      (stagedScale j / 2) ^ (b - dB) := by
    have := stagedScale_pos j
    positivity
  rw [StagedTerm.mass_scale]
  unfold StagedTerm.mass
  rw [hW', hW, hc, hc2]
  rw [hsc] at hK
  calc ‖((1 + z')⁻¹) ^ (n - p)‖ₑ * (‖t.coeff‖ₑ *
        (ENNReal.ofReal ((H * Real.sqrt (stagedScale j / 2)) ^ (2 * (n - p)) *
          (stagedScale j / 2) ^ (b - dB)) * t'.kernel.variation Set.univ))
      ≤ ‖((1 + z')⁻¹) ^ (n - p)‖ₑ * (‖t.coeff‖ₑ *
        (ENNReal.ofReal ((H * Real.sqrt (stagedScale j / 2)) ^ (2 * (n - p)) *
          (stagedScale j / 2) ^ (b - dB)) *
          (ENNReal.ofReal ((stagedCovConst * stagedScale j) ^ p * (2 * stagedScale j) ^ dB) *
            t.kernel.variation Set.univ))) := by gcongr
    _ = ‖t.coeff‖ₑ * (ENNReal.ofReal (‖((1 + z')⁻¹) ^ (n - p)‖ *
          ((H * Real.sqrt (stagedScale j / 2)) ^ (2 * (n - p)) * (stagedScale j / 2) ^ (b - dB)) *
          ((stagedCovConst * stagedScale j) ^ p * (2 * stagedScale j) ^ dB)) *
          t.kernel.variation Set.univ) := by
        rw [ENNReal.ofReal_mul (mul_nonneg hnn hW'0), ENNReal.ofReal_mul hnn, ofReal_norm]
        ring
    _ ≤ ‖t.coeff‖ₑ * (ENNReal.ofReal ((201 / 400) ^ (n - p) * (16 * stagedCovConst / H ^ 2) ^ p *
          ((H * Real.sqrt (stagedScale j)) ^ (2 * n) * stagedScale j ^ b)) *
          t.kernel.variation Set.univ) := by
        gcongr
    _ = ENNReal.ofReal ((201 / 400) ^ (n - p) * (16 * stagedCovConst / H ^ 2) ^ p) *
          (‖t.coeff‖ₑ * (ENNReal.ofReal ((H * Real.sqrt (stagedScale j)) ^ (2 * n) *
            stagedScale j ^ b) * t.kernel.variation Set.univ)) := by
        have h1 : 0 ≤ (201 / 400 : ℝ) ^ (n - p) * (16 * stagedCovConst / H ^ 2) ^ p := by
          have := stagedCovConst_pos
          positivity
        rw [ENNReal.ofReal_mul h1]
        ring

end

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
