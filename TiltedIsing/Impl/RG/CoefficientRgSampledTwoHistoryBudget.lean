-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledTwoHistoryPremise
import TiltedIsing.Impl.RG.CoefficientRgCriticalHistoryDirections
import Mathlib.Tactic

/-! # The terminal flat contribution in the compact sampled history estimate -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

private theorem historyWeight_mul_decay_le_one {a : ℝ}
    (ha : criticalHistoryExponent ≤ a) (j : ℕ) :
    criticalFlowHistoryWeight j * (2 : ℝ) ^ (-a * j) ≤ 1 := by
  unfold criticalFlowHistoryWeight
  rw [← Real.rpow_natCast (2 ^ criticalHistoryExponent) j,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_
  calc
    criticalHistoryExponent * j + -a * j = (criticalHistoryExponent - a) * j := by ring
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) (Nat.cast_nonneg j)

/-- The terminal reference estimate uses the activity radius to spend the
same cutoff part of the budget as the residual. This fixes the forcing
constant before the cutoff selection (§5.4.2 [`sec:critical-flow`]). -/
theorem coefficientRgSampledTwoHistory_of_residual_and_absorbedFlat
    (D : AdaptedInfraredCutoffData) (B : SourceCriticalHistory → ℕ → JetFlowLocalVector)
    {ε ρ δ A Cs Cd : ℝ} (hε : 0 < ε) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ)
    (hA : 0 ≤ A) (hCs : 0 ≤ Cs) (hCd : 0 ≤ Cd)
    (hflat : ∀ t : ℝ, |t| ≤ ε → ∀ j : ℕ,
      |normalizedPureReferenceBeta D (fun _ => t) j| ≤
        Cs * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j))
    (hdiff : ∀ j t t', |t| ≤ ε → |t'| ≤ ε →
      |normalizedPureReferenceBeta D (fun _ => t) j -
          normalizedPureReferenceBeta D (fun _ => t') j| ≤
        Cd * ε * |t - t'| * (2 : ℝ) ^ (-(1 / 4 : ℝ) * j))
    (hsize : Cs * ε ≤ A * infraredScale (criticalHalfCutoff D).shell 0)
    (hchange : (Cd * criticalFlowHistoryDecayConstant) * ε ≤
      A * infraredScale (criticalHalfCutoff D).shell 0)
    (hres : CoefficientRgSampledTwoHistoryBounds
      (fun H j => B H j - coefficientRgSampledTerminalFlat D H j)
      (infraredScale (criticalHalfCutoff D).shell 0) ε ρ δ A) :
    CoefficientRgSampledTwoHistoryBounds B (infraredScale (criticalHalfCutoff D).shell 0) ε ρ δ
      (A + A) := by
  let d := criticalHalfCutoff D
  let size := δ + ε * (ρ + infraredScale d.shell 0) + ε ^ 2
  let lip := ε + infraredScale d.shell 0 + δ / ε
  let f := fun j t => normalizedPureReferenceBeta D (fun _ => t) j
  let Q := coefficientRgSampledTerminalFlat D
  let R := fun H j => B H j - Q H j
  let c := criticalFlowHistoryDecayConstant
  have hs : 0 ≤ infraredScale d.shell 0 := (div_pos d.shell.dStar.property (by positivity)).le
  have hsq : ε * infraredScale d.shell 0 ≤ size := by dsimp [size]; nlinarith
  have hlip : infraredScale d.shell 0 ≤ lip := by dsimp [lip]; linarith [div_nonneg hδ hε.le]
  have hw (j : ℕ) : 0 ≤ criticalFlowHistoryWeight j := by unfold criticalFlowHistoryWeight; positivity
  have hsplit (H : SourceCriticalHistory) (j : ℕ) : B H j = R H j + Q H j :=
    (sub_add_cancel (B H j) (Q H j)).symm
  constructor
  · intro H hreal hsmall
    apply iSup_le
    intro j
    apply ENNReal.ofReal_le_ofReal
    have hQ : ‖Q H j‖ = |f j (H.lambda j)| := by
      simp [Q, f, coefficientRgSampledTerminalFlat, Prod.norm_def, Complex.norm_real]
    have hf := hflat (H.lambda j) (hsmall.1 j) j
    change |f j (H.lambda j)| ≤ _ at hf
    change criticalFlowHistoryWeight j * ‖B H j‖ ≤ (A + A) * size
    calc
      _ ≤ criticalFlowHistoryWeight j * (‖R H j‖ + ‖Q H j‖) := by
        rw [hsplit]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw j)
      _ ≤ A * size + A * size := by
        rw [mul_add]
        apply add_le_add
        · have hh := (le_iSup (fun i => ENNReal.ofReal (criticalFlowHistoryWeight i * ‖R H i‖)) j).trans
            (hres.1 H hreal hsmall)
          exact (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ A * size)).mp hh
        · rw [hQ]
          calc
            _ ≤ criticalFlowHistoryWeight j * (Cs * |H.lambda j| ^ 2 *
                (2 : ℝ) ^ (-(1 / 2 : ℝ) * j)) := mul_le_mul_of_nonneg_left hf (hw j)
            _ = (Cs * |H.lambda j| ^ 2) *
                (criticalFlowHistoryWeight j * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j)) := by ring
            _ ≤ Cs * |H.lambda j| ^ 2 := mul_le_of_le_one_right (by positivity)
              (historyWeight_mul_decay_le_one (by norm_num [criticalHistoryExponent]) j)
            _ ≤ Cs * ε ^ 2 := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (abs_nonneg _) (hsmall.1 j) 2) hCs
            _ = (Cs * ε) * ε := by ring
            _ ≤ (A * infraredScale d.shell 0) * ε :=
              mul_le_mul_of_nonneg_right hsize hε.le
            _ ≤ A * size := by
              rw [mul_assoc, mul_comm (infraredScale d.shell 0) ε]
              exact mul_le_mul_of_nonneg_left hsq hA
      _ = _ := by ring
  · intro H H' hreal hreal' hsmall hsmall' h₀
    apply iSup_le
    intro j
    change ENNReal.ofReal (criticalFlowHistoryWeight j * ‖B H j - B H' j‖) ≤
      ENNReal.ofReal ((A + A) * lip) * sourceCriticalHistoryDistance H H'
    have hQ : ‖Q H j - Q H' j‖ = |f j (H.lambda j) - f j (H'.lambda j)| := by
      simp [Q, f, coefficientRgSampledTerminalFlat, Prod.norm_def, ← Complex.ofReal_sub, Complex.norm_real]
    have hf := hdiff j (H.lambda j) (H'.lambda j) (hsmall.1 j) (hsmall'.1 j)
    change |f j (H.lambda j) - f j (H'.lambda j)| ≤ _ at hf
    have hQ' : criticalFlowHistoryWeight j * ‖Q H j - Q H' j‖ ≤
        (Cd * ε) * |H.lambda j - H'.lambda j| := by
      rw [hQ]
      calc
        _ ≤ criticalFlowHistoryWeight j * _ := mul_le_mul_of_nonneg_left hf (hw j)
        _ = (Cd * ε * |H.lambda j - H'.lambda j|) *
            (criticalFlowHistoryWeight j * (2 : ℝ) ^ (-(1 / 4 : ℝ) * j)) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity)
          (historyWeight_mul_decay_le_one (by norm_num [criticalHistoryExponent]) j)
    obtain ⟨hd, _, hl⟩ := coefficientRgComplexHistoryOfReal_direction_of_small hρ hsmall hsmall' h₀
    have hterminal : ENNReal.ofReal |H.lambda j - H'.lambda j| ≤
        ENNReal.ofReal c * sourceCriticalHistoryDistance H H' := by
      have h := hl j
      change ‖(H'.lambda j : ℂ) - (H.lambda j : ℂ)‖ ≤
        c * (sourceCriticalHistoryDistance H H').toReal at h
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at h
      rw [← ENNReal.ofReal_toReal hd.ne, ← ENNReal.ofReal_mul
        (show 0 ≤ c from inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le))]
      exact ENNReal.ofReal_le_ofReal h
    have hQdist : ENNReal.ofReal (criticalFlowHistoryWeight j * ‖Q H j - Q H' j‖) ≤
        ENNReal.ofReal (A * lip) * sourceCriticalHistoryDistance H H' := by
      refine (ENNReal.ofReal_le_ofReal hQ').trans ?_
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ Cd * ε)]
      refine (mul_le_mul_right hterminal _).trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ Cd * ε)]
      apply mul_le_mul_left
      apply ENNReal.ofReal_le_ofReal
      calc
        Cd * ε * c = (Cd * c) * ε := by ring
        _ ≤ A * infraredScale d.shell 0 := hchange
        _ ≤ A * lip := mul_le_mul_of_nonneg_left hlip hA
    have he : B H j - B H' j = (R H j - R H' j) + (Q H j - Q H' j) := by
      rw [hsplit H, hsplit H']
      abel
    calc
      _ ≤ ENNReal.ofReal (criticalFlowHistoryWeight j * ‖R H j - R H' j‖) +
          ENNReal.ofReal (criticalFlowHistoryWeight j * ‖Q H j - Q H' j‖) := by
        rw [← ENNReal.ofReal_add (mul_nonneg (hw j) (norm_nonneg _))
          (mul_nonneg (hw j) (norm_nonneg _)), ← mul_add, he]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw j))
      _ ≤ ENNReal.ofReal (A * lip) * sourceCriticalHistoryDistance H H' +
          ENNReal.ofReal (A * lip) * sourceCriticalHistoryDistance H H' :=
        add_le_add ((le_iSup (fun i => ENNReal.ofReal
          (criticalFlowHistoryWeight i * ‖R H i - R H' i‖)) j).trans
            (hres.2 H H' hreal hreal' hsmall hsmall' h₀)) hQdist
      _ = _ := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (mul_nonneg hA (hs.trans hlip)),
          ← add_mul]

end TiltedIsing.Impl.RG
