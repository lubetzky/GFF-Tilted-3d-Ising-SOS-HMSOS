-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopMixedClass
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentDepthMass
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import Mathlib.Tactic

/-! # The first mixed branch on the actual small prescribed prefix -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The original sampled children replace the chart-root fibres at
every first positive-shell branch on one small prescribed interval.
The bound is supplied by the inherited seed and one fresh insertion. -/
theorem printedPreparedShellOne_mixedBranch_hasSum (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a w z : ℝ), |a| < r → |w| < r → |z| ≤ 1 / 96 →
      ∀ {k : ℕ} (trees : Fin (k + 2) → Unit ⊕ ShellTree 0) (d : ℕ)
        (q : Probe 2 (2 * (d + 1))),
      let R := printedPreparedShellOneSeed D a z
      let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
      let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
      let O := (R.insert (preparedParentPrintedQuarticKernel D 1 (w : ℂ))).contract g
      let past : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
      let L (i : Fin (k + 2)) := printedPreparedSampledChildKernel D a 0 past w z (trees i)
      HasSum (fun v : {v : O.Ix // printedPreparedOutputTree (printedPreparedShellOneTree D a z) v =
          .inr (.inr ⟨k, trees⟩)} =>
        (O.term v.val).lowForm (2 * d) (preparedParentCellProbe D q))
        (∑' t : JetKernelOneStepColorDatum (k + 2),
          ((JetKernel.oneStepColorContraction g (k + 2) t L).smul
            (((k + 2).factorial : ℂ)⁻¹)).lowForm (2 * d) (preparedParentCellProbe D q)) := by
  obtain ⟨r₀, hr₀, H⟩ := printedPreparedShellOne_mixedBranch_hasSum_of_mass D
  obtain ⟨κ, bMin, hκ, hbMin, Hseed⟩ := printedPreparedShellOneSeed_joinedMass D
  obtain ⟨C, cap, hC, hcap, Hfresh⟩ := preparedParentPrintedQuarticKernel_normAt_le
  obtain ⟨c₁, cΓ, cap', hc₁, hcΓ, hcap', Hshell⟩ := printedPreparedPositiveShellControl D
  let γ : ℝ := 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hγ : 0 < γ := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  let b := max bMin (4 * Real.sqrt cΓ / γ)
  have hb : 0 < b := (zero_lt_one.trans_le hbMin).trans_le (le_max_left _ _)
  have hreserve : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    have h := (div_le_iff₀ hγ).mp (le_max_right bMin (4 * Real.sqrt cΓ / γ))
    have h' : 4 * Real.sqrt cΓ / b ≤ γ := (div_le_iff₀ hb).mpr (by simpa [mul_comm] using h)
    rw [mul_div_assoc] at h'
    linarith only [h', show γ = 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) from rfl]
  obtain ⟨A, r₁, hA, hr₁, Hseed⟩ := Hseed κ b hκ le_rfl (le_max_left _ _)
  let F := (1 / 2 + C * radius 1) * b ^ 4
  let J := (c₁ / cΓ) * (A + F)
  have hF : 0 ≤ F := by
    dsimp only [F]
    have hr : 0 < radius 1 := by unfold radius; positivity
    positivity
  have hJ : 0 ≤ J := mul_nonneg (div_nonneg hc₁.le hcΓ.le) (add_nonneg hA.le hF)
  refine ⟨min r₀ (min r₁ (1 / (1 + J))), lt_min hr₀ (lt_min hr₁ (by positivity)), ?_⟩
  intro a w z ha hw hz k trees d q R s g O past L
  let η := max |a| |w|
  have hη : 0 ≤ η := (abs_nonneg a).trans (le_max_left _ _)
  let l := infraredScale D 1
  have hl : 0 < l := div_pos D.dStar.property (by positivity)
  let Q : JetKernelTreeNormParameters := ⟨0, b, l, hb, hl⟩
  let W (i : ℕ) := if i = 0 then bareCoordinate a else w
  let Z (i : ℕ) := if i = 0 then 0 else z
  have hz' (i : ℕ) : |Z i| ≤ 1 / 96 := by
    by_cases hi : i = 0
    · simp [Z, hi]
    · simpa [Z, hi] using hz
  have hH : (fun i : Fin 2 => (W i.val, Z i.val)) = s := by
    funext i
    fin_cases i <;> simp [W, Z, s]
  obtain ⟨S⟩ := Hshell 0 le_rfl hcap'.le W Z hz' 0
  have S' : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ := by
    simpa only [Q, g, l, hH, zero_mul] using S
  have ha' : |a| < r₁ := ha.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hm := (Hseed a z ha' hz).2.2
  have hR : (∑' i, (R.term i).normAt 0 b l) ≤ ENNReal.ofReal (A * η) := by
    refine ((ENNReal.tsum_le_tsum fun i =>
      ((R.term i).normAt_le_of_spatialWeight_le hl.le hκ.le).trans
        (wickNormAt_le_joinedNormAt _ κ b l hκ.le hl.le)).trans hm).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_left _ _) hA.le)
  let B := preparedParentPrintedQuarticKernel D 1 (w : ℂ)
  have hB : B.normAt 0 b l ≤ ENNReal.ofReal (F * η) := by
    refine (Hfresh D 1 le_rfl 0 b hcap.le w).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_right _ _) hF)
  have hMass : (∑' i, ((R.insert B).term i).normAt 0 b l) ≤ ENNReal.ofReal ((A + F) * η) := by
    change (∑' i : Unit ⊕ R.Ix, ((R.insert B).term i).normAt 0 b l) ≤ _
    rw [ENNReal.summable.tsum_sum ENNReal.summable, tsum_fintype, Fintype.sum_unique]
    change B.normAt 0 b l + (∑' i, (R.term i).normAt 0 b l) ≤ _
    rw [add_mul, ENNReal.ofReal_add (mul_nonneg hA.le hη) (mul_nonneg hF hη),
      add_comm (ENNReal.ofReal (A * η))]
    exact add_le_add hB hR
  have hsmall : (c₁ / cΓ) * ((A + F) * η) ≤ 1 := by
    have hη' : η ≤ 1 / (1 + J) := (max_lt ha hw).le.trans
      ((min_le_right _ _).trans (min_le_right _ _))
    have hT := (le_div_iff₀ (by positivity : (0 : ℝ) < 1 + J)).mp hη'
    rw [← mul_assoc]
    change J * η ≤ 1
    nlinarith only [hη, hT]
  exact H a w z (ha.trans_le (min_le_left _ _)) hz trees d q Q S' hreserve _
    (mul_nonneg (add_nonneg hA.le hF) hη) hsmall hMass

end TiltedIsing.Impl.Reference.GMT17Printed
