-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingSelectedPrefix
import TiltedIsing.Impl.Transfer.LastModeMovingUniformShellBounds
import all TiltedIsing.Impl.Transfer.LastModeShellAbsorption
import Mathlib.Tactic

/-! # Uniform nonvanishing for the two discarded-mode denominators -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge

/-- Choose the ratio threshold before the matched member and stopping index.
On the support of the successor cutoff the preceding cutoff equals one,
so the uniform active-denominator estimate applies to both discarded
denominators at the correct incoming normalization (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_uniformPrefixDenominatorsNonzero_of_smallRatios
    (F : DressedDispersionSourceExactZeroFamily) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (u : DressedSourceParameter F.s₀.1 F.bStar)
        {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
        (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup u →
        ∀ J, (∀ j < J, |M.bulk.referenceNormalization (j + 1) /
          M.bulk.referenceNormalization j - 1| ≤ ε) →
          LastModePrefixDenominatorsNonzero M J := by
  obtain ⟨ε, a, hε, _, ha, hden⟩ := lastMode_uniformActiveDenominator_lower_of_smallHistory F
  refine ⟨ε, hε, ?_⟩
  intro u β δ w Dk M hP J hratio
  unfold LastModePrefixDenominatorsNonzero
  intro D Z z j hj ν q hq hχ L R
  let z' k := if k = 0 then 0 else z (k - 1)
  have hZ (k : ℕ) : 0 < Z k := M.bulk.referenceNormalization_pos k
  have hZ₀ : Z 0 = 1 := by exact_mod_cast (show (Z 0 : ℂ) = 1 from M.torusHistory.Z_zero)
  have hz (k : ℕ) : Z (k + 1) = Z k * (1 + z' (k + 1)) := by
    simp only [z', Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    dsimp only [z]
    field_simp [(hZ k).ne']
    ring
  have hb (k : ℕ) (hk : k ≤ j) : |z' k| ≤ ε := by
    cases k with
    | zero => simpa [z'] using hε.le
    | succ k =>
        simpa only [z', Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] using
          (hratio k ((Nat.lt_of_succ_le hk).trans hj))
  have hplateau : adaptedInfraredCutoff D j q = 1 :=
    adaptedCutoff_prev_eq_one_of_succ_ne_zero D j q hχ
  have hqpos := (norm_pos_iff.mpr hq).trans_le (momentumProductNorm_le q)
  have hnonzero (v : ℝ) (hv : |v| ≤ ε) :
      (Z j : ℂ) * (1 + (v : ℂ)) * L + R ≠ 0 := by
    have h := (hden u M hP).2 z' Z hZ₀ hz j hb ν q hq
      (by rw [hplateau]; exact one_ne_zero) v hv
    rw [hplateau, Complex.ofReal_one, mul_one] at h
    exact norm_pos_iff.mp ((mul_pos (mul_pos ha (hZ j)) hqpos).trans_le h)
  constructor
  · simpa only [Complex.ofReal_zero, add_zero, mul_one] using
      hnonzero 0 (by simpa using hε.le)
  · have hv : |z j * adaptedInfraredCutoff D (j + 1) q| ≤ ε := by
      have hcut : 0 ≤ adaptedInfraredCutoff D (j + 1) q ∧
          adaptedInfraredCutoff D (j + 1) q ≤ 1 := infraredCutoff_value_bounds _ _
      rw [abs_mul, abs_of_nonneg hcut.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) hcut.2).trans (hratio j hj)
    simpa only [Complex.ofReal_mul] using hnonzero _ hv

end TiltedIsing.Impl.Transfer
