-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticSelection
import all TiltedIsing.Impl.Reference.C3QuarticSelection
import TiltedIsing.Impl.Reference.C3QuarticBootstrap
import TiltedIsing.Impl.RG.CriticalFlowReferenceMemory
import Mathlib.Tactic

/-! # Quartic increment rate on the selected C.3 disc -/

@[expose] public section

open Filter Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- R0 with the half-rate bound of §5.7.1 [`sec:sharp-source-flow`] on the same complex disc.
The increment constant is chosen before the weight, dressed parameter, depth and coupling. -/
def Packet7C3SelectedR0WithQuarticIncrementRateAtCap (support S : ℝ) : Prop :=
  ∃ S' : ℝ, 0 < S' ∧ S' ≤ S ∧
    ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S' →
      ∃ R > 0, let D := packet7C3SelectedChart P
        (∃ B : ℝ, ∀ i j, ∀ g ∈ ball (0 : ℂ) R,
          ‖packet7C3ComplexQuartic (D i) (j + 1) g - packet7C3ComplexQuartic (D i) j g‖ ≤
            B * ‖g‖ * (2 : ℝ) ^ (-(j : ℝ) / 2)) ∧
        Packet7C3NativeCouplingSelection D ∧
          ∀ i, ∃ F inv : ℂ → ℂ, AnalyticOnNhd ℂ F (ball 0 R) ∧
            TendstoUniformlyOn (packet7C3ComplexQuartic (D i)) F atTop (ball 0 R) ∧
            F 0 = 0 ∧ HasDerivAt F 1 0 ∧ AnalyticAt ℂ inv 0 ∧
            (∀ᶠ g in 𝓝 0, inv (F g) = g) ∧ (∀ᶠ ell in 𝓝 0, F (inv ell) = ell)

private theorem packet7C3SelectedR0_quarticIncrementRate_of_flatBeta_and_restartEstimates
    (support : ℝ) (hsupport : 0 < support) {S SF rF CF : ℝ}
    (hSF : 0 < SF) (hFS : SF ≤ S) (hrF : 0 < rF) (hCF : 0 < CF)
    (hFlat : ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ SF →
      ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (z : ℂ), ‖z‖ < rF →
        ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => z)‖ ≤
          CF * ‖z‖^2 * ((2 : ℝ) ^ (-(1 / 2 : ℝ)))^j)
    (hRestart : ∃ Sᵤ > 0, ∀ (W : CoefficientRgCompactLiquidWeightSet)
      (s : {x : ℝ // 0 < x}) (b : ℝ) (P : VacuumPacketOneMember W support s b), s.val ≤ Sᵤ →
        Packet7C3NativeQuarticRestartEstimates (packet7C3SelectedChart P)) :
    Packet7C3SelectedR0WithQuarticIncrementRateAtCap support S := by
  obtain ⟨SM,rM,_,CM,hSM,hrM,_,hCM,hMemory⟩ :=
    physicalItem4_causalReferenceScalarBeta_difference_on_member support hsupport
  obtain ⟨Sᵤ,hSᵤ,hNative⟩ := hRestart
  refine ⟨min SF (min SM Sᵤ), lt_min hSF (lt_min hSM hSᵤ), (min_le_left _ _).trans hFS, ?_⟩
  intro W s c P hs
  have hsF := hs.trans (min_le_left _ _)
  have hsM := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsU := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨rR,εR,A,KR,hrR,hεR,hA,hKR,hData⟩ := hNative W s c P hsU
  let a := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  let b := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  have ha : 0 < a := by dsimp only [a]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have ha' : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hba : b < a := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hb' : b < 1 := hba.trans ha'
  let C := max (KR + CF) (CM * (1 - b)⁻¹)
  have hC : 0 < C := (add_pos_of_nonneg_of_pos hKR hCF).trans_le (le_max_left _ _)
  let B := (1 - a)⁻¹ + (1 - b/a)⁻¹
  have hB : 0 < B :=
    add_pos (inv_pos.mpr (sub_pos.mpr ha')) (inv_pos.mpr (sub_pos.mpr ((div_lt_one ha).mpr hba)))
  let ε := min (min εR rM) (min (rF/2) ((2*C*B)⁻¹))
  have hε : 0 < ε :=
    lt_min (lt_min hεR hrM) (lt_min (div_pos hrF (by norm_num)) (inv_pos.mpr (by positivity)))
  have hεR' : ε ≤ εR := (min_le_left _ _).trans (min_le_left _ _)
  have hεM : ε ≤ rM := (min_le_left _ _).trans (min_le_right _ _)
  have hεF : ε < rF := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hεB : ε ≤ (2*C*B)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have hfeedback : C * ε * B ≤ 1/2 := by
    calc
      _ ≤ C * (2*C*B)⁻¹ * B := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hεB hC.le) hB.le
      _ = _ := by field_simp
  let M := A + 2 * C * (1 + ε * A) / (1 - a)
  have hM : 0 < M := add_pos_of_nonneg_of_pos hA
    (div_pos (mul_pos (mul_pos (by norm_num) hC) (by positivity)) (sub_pos.mpr ha'))
  let R := min rR (ε / M)
  have hR : 0 < R := lt_min hrR (div_pos hε hM)
  have hsmall : M * R ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ hM).mp (min_le_right _ _)
  let D := packet7C3SelectedChart P
  have hInitial (i) (g : ℂ) (hg : g ∈ ball 0 R) :
      ‖packet7C3ComplexQuartic (D i) 0 g‖ ≤ A * ‖g‖ :=
    (hData i).2.2.2.1 g (ball_subset_ball (min_le_left _ _) hg)
  have hStep (i) (g : ℂ) (hg : g ∈ ball 0 R) (j : ℕ)
      (hprefix : ∀ k ≤ j, ‖packet7C3ComplexQuartic (D i) k g‖ ≤ ε) :
      ‖packet7C3ComplexQuartic (D i) (j+1) g - packet7C3ComplexQuartic (D i) j g‖ ≤
        C * (‖g‖ + ‖packet7C3ComplexQuartic (D i) j g‖^2) * a^j +
        C * ε * ∑ k ∈ Finset.range j, b^(j-k) *
          ‖packet7C3ComplexQuartic (D i) (k+1) g - packet7C3ComplexQuartic (D i) k g‖ := by
    have hDefect := (hData i).2.2.2.2 g (ball_subset_ball (min_le_left _ _) hg) j
      (fun k hk => (hprefix k hk).trans hεR')
    let q (k : ℕ) := packet7C3ComplexQuartic (D i) k g
    let β := coefficientRgComplexReferencePrefixBeta (D i) j
    let p : Fin (j+1) → ℂ := fun _ => q j
    let v : Fin (j+1) → ℂ := fun k => q k.val
    have hSmall (k : Fin (j+1)) : ‖v k‖ ≤ 3*ε :=
      (hprefix k.val (Nat.le_of_lt_succ k.isLt)).trans (by linarith)
    have hp : ‖p‖ ≤ 3*ε := (pi_norm_const_le (q j)).trans
      ((hprefix j le_rfl).trans (by linarith))
    have hFlat' : ‖β p‖ ≤ CF * ‖q j‖^2 * a^j :=
      hFlat W s c P hsF i j (q j) ((hprefix j le_rfl).trans_lt hεF)
    have hPrefix' : ‖β v - β p‖ ≤
        (CM * (1 - b)⁻¹) * ε * ∑ k ∈ Finset.range j, b^(j-k) * ‖q (k+1) - q k‖ := by
      have h := (hMemory W s c P hsM i.1 i.2 ε hε hεM j p v hp
        ((pi_norm_le_iff_of_nonneg (by positivity)).mpr hSmall)).2
      exact h.trans ((quarticPrefixMemory_le q (CM*ε) (by positivity)).trans_eq (by ring))
    change ‖q (j+1) - q j‖ ≤ C * (‖g‖ + ‖q j‖^2) * a^j +
      C * ε * ∑ k ∈ Finset.range j, b ^ (j-k) * ‖q (k+1) - q k‖
    have hFirst : KR * ‖g‖ + CF * ‖q j‖^2 ≤ C * (‖g‖ + ‖q j‖^2) := by
      have hKR' : KR ≤ C := (le_add_of_nonneg_right hCF.le).trans (le_max_left _ _)
      have hCF' : CF ≤ C := (le_add_of_nonneg_left hKR).trans (le_max_left _ _)
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hKR' (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hCF' (sq_nonneg _))
    calc
      _ = ‖((q (j+1) - q j) - β v) + (β v - β p) + β p‖ := by
        congr 1
        abel
      _ ≤ ‖(q (j+1) - q j) - β v‖ + ‖β v - β p‖ + ‖β p‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ KR * ‖g‖ * a^j +
          ((CM * (1 - b)⁻¹) * ε * ∑ k ∈ Finset.range j, b^(j-k) * ‖q (k+1) - q k‖) +
          CF * ‖q j‖^2 * a^j := add_le_add (add_le_add hDefect hPrefix') hFlat'
      _ = (KR * ‖g‖ + CF * ‖q j‖^2) * a^j +
          (CM * (1 - b)⁻¹) * ε * ∑ k ∈ Finset.range j, b^(j-k) * ‖q (k+1) - q k‖ := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hFirst (pow_nonneg ha.le _))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le)
          (Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg hb _) (norm_nonneg _)))

  refine ⟨R, hR, ?_, ?_⟩
  · refine ⟨2 * C * (1 + ε * A), fun i j g hg => ?_⟩
    have hworking : M * ‖g‖ ≤ ε :=
      (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hg).le hM.le).trans hsmall
    have hbound := (packet7C3_quarticBootstrap_of_prefixIncrementInequality
      (fun k => packet7C3ComplexQuartic (D i) k g)
      ha ha' hb hba hA hC.le hε.le (norm_nonneg g) (hInitial i g hg)
      hfeedback hworking (hStep i g hg) j).2
    have hrate : a^j = (2 : ℝ) ^ (-(j : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    simpa only [hrate] using hbound
  · exact packet7C3CouplingSelection_of_prefixIncrementInequality D ha ha' hb hba hA hC.le hε.le hR
      hfeedback hsmall
      (fun i j => ((hData i).1 j).mono (ball_subset_ball (min_le_left _ _)))
      (fun i => (hData i).2.1)
      (fun i j g hg => (hData i).2.2.1 j g (hg.trans_le (min_le_left _ _)))
      hInitial hStep

/-- The comparison, the GMT17 input and the ordinary restart estimates give
the selected C.3 coupling map and the all-depth increment rate on its disc. -/
theorem packet7C3SelectedR0_quarticIncrementRate_of_printedLocalizationV2_and_restartEstimates
    (support : ℝ) (hsupport : 0 < support) (S : ℝ) (hS : 0 < S)
    (hRestart : ∃ Sᵤ > 0, ∀ (W : CoefficientRgCompactLiquidWeightSet)
      (s : {x : ℝ // 0 < x}) (b : ℝ) (P : VacuumPacketOneMember W support s b), s.val ≤ Sᵤ →
        Packet7C3NativeQuarticRestartEstimates (packet7C3SelectedChart P))
    (hLocalization : GMT17Printed.ReferenceLocalizationComparisonV2
      (physicalPacketFourNativeCharts support S))
    (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    Packet7C3SelectedR0WithQuarticIncrementRateAtCap support S := by
  obtain ⟨SF,rF,CF,hSF,hFS,hrF,hCF,hFlat⟩ :=
    packet7C3Selected_complexFlatBeta_of_printedLocalizationV2
      support hsupport S hS hLocalization hPrinted
  exact packet7C3SelectedR0_quarticIncrementRate_of_flatBeta_and_restartEstimates
    support hsupport hSF hFS hrF hCF hFlat hRestart

end TiltedIsing.Impl.Reference
