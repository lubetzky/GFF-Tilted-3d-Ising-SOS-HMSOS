-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SelectedFamily
public import TiltedIsing.Impl.Reference.Geometric
public import TiltedIsing.Impl.RG.CriticalFlowReferenceDilationReadout
import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceScalarRadius
import Mathlib.Tactic

/-! # Dyadic comparison of the sampled reference's ordinary scalar ratios -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51 Packet7R1

private theorem referenceScalar_congr_prefix (D : AdaptedInfraredCutoffData)
    {l l' : ℕ → ℂ} (j : ℕ) (hl : ∀ k ≤ j, l k = l' k) :
    ∀ k ≤ j + 1, criticalComplexScalarHistory D l k = criticalComplexScalarHistory D l' k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero => simp only [criticalComplexScalarHistory]
    | succ n =>
      rw [criticalComplexScalarHistory_succ_eq_prefix, criticalComplexScalarHistory_succ_eq_prefix]
      congr 1
      exact Prod.ext (funext fun t => hl t (by have := t.isLt; omega))
        (funext fun t => ih t t.isLt (t.isLt.le.trans hk))

private theorem referenceScalar_halfCutoff_of_readouts
    (D : AdaptedInfraredCutoffData) (l : ℕ → ℂ) :
    let H := criticalHalfCutoff D
    let z := criticalComplexScalarHistory D l
    (∀ j, (criticalComplexCanonicalUnrescaled H (criticalComplexPureHistory l)
        (JetKernel.zero H.shell.p) z true j).localReadout (infraredScale H.shell (j + 1)) =
      (criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory l)
        (JetKernel.zero D.shell.p) z true j).localReadout (infraredScale D.shell (j + 1))) →
    ∀ j, criticalComplexScalarHistory H l j = z j := by
  intro H z h j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simp only [z, criticalComplexScalarHistory]
    | succ n =>
      have hp := criticalComplexCanonicalUnrescaled_congr_prefix H
        (criticalComplexPureHistory l) (JetKernel.zero H.shell.p)
        (z := criticalComplexScalarHistory H l) (z' := z) true n
        (fun k hk => ih k (Nat.lt_succ_of_le hk))
      change criticalComplexScalarHistory H l (n + 1) = criticalComplexScalarHistory D l (n + 1)
      rw [criticalComplexScalarHistory_eq_prescribedScalar, criticalComplexScalarHistory_eq_prescribedScalar]
      change criticalComplexPrescribedScalar H l (criticalComplexScalarHistory H l) n =
        criticalComplexPrescribedScalar D l z n
      unfold criticalComplexPrescribedScalar
      dsimp only
      rw [hp, sourceRGAction_localPart_mk, sourceRGAction_localPart_mk, h n]
      rfl

private theorem referenceScalar_halfCutoff_shellBounds
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) {κ c₁ cΓ : ℝ}
    (h : SourceRGShellBounds D (j + 1) κ c₁ cΓ
      (criticalComplexShells D (fun _ => z j) true (j + 1))) :
    SourceRGShellBounds (criticalHalfCutoff D) j κ c₁ cΓ
      (criticalComplexShells (criticalHalfCutoff D) z true j) := by
  have hm : criticalComplexShells (criticalHalfCutoff D) z true j =
      criticalComplexShells D (fun _ => z j) true (j + 1) := by
    funext w q
    rw [criticalComplexShells_reference_eq]
    have hr := physicalPacketFour_referenceMultiplier_rebase D (fun _ => z j) j w q
    rw [criticalComplexShells_reference_eq] at hr
    exact hr
  rw [hm]
  obtain ⟨⟨hSupport, hTree⟩, hSmooth⟩ := h
  refine ⟨⟨?_, ?_⟩, hSmooth⟩
  · intro w
    have ha : adaptedInfraredMomentumAnnulus (criticalHalfCutoff D) j =
        adaptedInfraredMomentumAnnulus D (j + 1) := by
      unfold adaptedInfraredMomentumAnnulus
      rw [criticalHalfCutoff_scale]
      rfl
    rw [ha]
    exact hSupport w
  · rw [criticalHalfCutoff_scale]
    exact hTree

/-- The recomputed scalar history of a small prescribed quartic profile is
invariant under halving the starting cutoff at equal depth. -/
theorem selectedReferenceScalar_halfCutoff (support : ℝ) (hsupport : 0 < support) :
    ∃ S r : ℝ, 0 < S ∧ 0 < r ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights × DressedSourceParameter s.val b) (l : ℕ → ℂ),
          (∀ k, ‖l k‖ ≤ r) → ∀ j,
          let D := packet7C3SelectedChart P i
          criticalComplexScalarHistory (criticalHalfCutoff D) l j =
            criticalComplexScalarHistory D l j := by
  obtain ⟨S, m, C, hS, hm, hC, hMember⟩ :=
    physicalPacketFour_referenceShellBounds_before_member support hsupport
  obtain ⟨r₀, hr₀, hScaling⟩ :=
    physicalPacketFour_referenceUnrescaled_dyadic_of_shellBounds C.κ_pos C.c₁_pos C.cΓ_pos
  obtain ⟨r₁, _, hr₁, _, hScalar⟩ := coefficientRgReferenceScalarHistory_le_of_shellControl
    C hC hm (by norm_num : (0 : ℝ) < 1/96) le_rfl
  let r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  refine ⟨S, r, hS, hr, ?_⟩
  intro W s b P hs i l hl j D
  obtain ⟨hLinear, hShell⟩ := hMember W s b P hs i.1 i.2
  let z := criticalComplexScalarHistory D l
  have hz (k : ℕ) : ‖z k‖ ≤ 1/96 :=
    (hScalar D l r hr.le (min_le_right _ _) hLinear hl
      (fun u hu k => (hShell (fun _ => u) k hu).1.2) k).2.le
  apply referenceScalar_halfCutoff_of_readouts
  intro k
  exact (hScaling D l z k r hr.le (min_le_left _ _) (fun t _ => hl t) (fun t _ => hz t)
    (fun t _ => referenceScalar_halfCutoff_shellBounds D z t (hShell (fun _ => z t) (t+1) (hz t)))
    (fun t _ => hShell z t (hz t))).localReadout

/-- On a small prescribed quartic history, shifting by one shell costs the
first endpoint and the changes of the remaining quartics with scalar
memory at rate two to the power minus three quarters. -/
theorem selectedReferenceScalar_adjacent_le (support : ℝ) (hsupport : 0 < support) :
    ∃ S r C : ℝ, 0 < S ∧ 0 < r ∧ 0 < C ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights × DressedSourceParameter s.val b) (l : ℕ → ℂ)
          (e : ℝ), 0 < e → e ≤ r → (∀ k, ‖l k‖ ≤ e) → ∀ j,
          let D := packet7C3SelectedChart P i
          let z := criticalComplexScalarHistory D l
          ‖z (j+2) - z (j+1)‖ ≤ C * e *
            (decay (3/4) ^ (j+1) * ‖l 0‖ +
              ∑ k ∈ Finset.range (j+1), decay (3/4) ^ (j-k) * ‖l (k+1) - l k‖) := by
  obtain ⟨S₁, r₁, hS₁, hr₁, hHalf⟩ := selectedReferenceScalar_halfCutoff support hsupport
  obtain ⟨S₂, r₂, C, _, hS₂, hr₂, hC, _, hDiff⟩ :=
    physicalItem4_causalReferenceScalarBeta_difference_on_member support hsupport
  refine ⟨min S₁ S₂, min r₁ r₂, C, lt_min hS₁ hS₂, lt_min hr₁ hr₂, hC, ?_⟩
  intro W s b P hs i l e he her hl j D z
  let l₀ (k : ℕ) := if k = 0 then 0 else l (k-1)
  let p : Fin (j+2) → ℂ := fun k => l₀ k
  let q : Fin (j+2) → ℂ := fun k => l k
  have hp : ‖p‖ ≤ 3*e := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => by
    have hp' : ‖l₀ k‖ ≤ e := by
      dsimp only [l₀]
      split_ifs
      · simpa only [norm_zero] using he.le
      · exact hl _
    exact hp'.trans (by linarith)
  have hq : ‖q‖ ≤ 3*e := (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    fun k => (hl k).trans (by linarith)
  have hp' : criticalComplexScalarHistory D (physicalT2ExtendPrefix p) (j+2) = z (j+1) := by
    rw [referenceScalar_congr_prefix D (j+1) (l' := l₀)
      (fun k hk => by simp only [physicalT2ExtendPrefix, dite_eq_left hk, p]) _ le_rfl]
    rw [physicalPacketFour_referenceRatios_restart D l₀ (ite_eq_left rfl) (j+1)]
    have hshift : (fun k => l₀ (k+1)) = l := by
      funext k
      simp [l₀]
    rw [hshift]
    exact hHalf W s b P (hs.trans (min_le_left _ _)) i l
      (fun k => (hl k).trans (her.trans (min_le_left _ _))) (j+1)
  have hq' : criticalComplexScalarHistory D (physicalT2ExtendPrefix q) (j+2) = z (j+2) :=
    referenceScalar_congr_prefix D (j+1)
      (fun k hk => by simp only [physicalT2ExtendPrefix, dite_eq_left hk, q]) _ le_rfl
  have h := (hDiff W s b P (hs.trans (min_le_right _ _)) i.1 i.2 e he
    (her.trans (min_le_right _ _)) (j+1) p q hp hq).1
  change ‖criticalComplexScalarHistory D (physicalT2ExtendPrefix q) (j+2) -
    criticalComplexScalarHistory D (physicalT2ExtendPrefix p) (j+2)‖ ≤ _ at h
  rw [hp', hq'] at h
  refine h.trans_eq ?_
  have hm (k : ℕ) : memory (3/4) (j+1) k = decay (3/4) ^ (j+1-k) := by
    unfold memory decay
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [hm, p, q]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.sub_zero, l₀, ite_eq_left rfl, sub_zero, Fin.val_succ,
    Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, Nat.add_sub_add_right]
  rw [mul_add, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro k _
    ring

/-- A linear initial bound and half-rate quartic increments give half-rate
increments of the recomputed reference divisor. -/
theorem selectedReferenceDivisor_halfRate_of_quartic_increments
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S r C : ℝ, 0 < S ∧ 0 < r ∧ 0 < C ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights × DressedSourceParameter s.val b) (l : ℕ → ℂ)
          (e : ℝ), 0 < e → e ≤ r → (∀ k, ‖l k‖ ≤ e) →
          ∀ {G A Q : ℝ}, 0 ≤ G → 0 ≤ A → 0 ≤ Q → ‖l 0‖ ≤ A * G →
          (∀ k, ‖l (k+1) - l k‖ ≤ Q * G * decay (1/2)^k) → ∀ j,
          let D := packet7C3SelectedChart P i
          let ζ j := 1 + criticalComplexScalarHistory D l (j+1)
          ‖ζ (j+1) - ζ j‖ ≤
            (C * e * (A + Q / (1 - decay (1/4)))) * G * decay (1/2)^j := by
  obtain ⟨S, r, C, hS, hr, hC, hShift⟩ := selectedReferenceScalar_adjacent_le support hsupport
  refine ⟨S, r, C, hS, hr, hC, ?_⟩
  intro W s bSrc P hs i l e he her hl G A Q hG hA hQ hInit hInc j D ζ
  let a := decay (1/2)
  let b := decay (3/4)
  have ha : 0 < a := decay_pos _
  have hb : 0 ≤ b := (decay_pos _).le
  have hratio : b/a = decay (1/4) := by dsimp [a, b]; rw [decay_div]; norm_num
  have hba : b < a := (div_lt_one ha).mp (hratio.trans_lt (decay_lt_one (by norm_num)))
  have hEdge : b^(j+1) * ‖l 0‖ ≤ A * G * a^j := by
    have hpow : b^(j+1) ≤ a^j := by
      rw [pow_succ]
      exact (mul_le_of_le_one_right (pow_nonneg hb _) (decay_lt_one (by norm_num)).le).trans
        (pow_le_pow_left₀ hb hba.le _)
    exact (mul_le_mul hpow hInit (norm_nonneg _) (pow_nonneg ha.le _)).trans_eq (mul_comm _ _)
  have hSum : (∑ k ∈ Finset.range (j+1), b^(j-k) * ‖l (k+1) - l k‖) ≤
      Q * G * (a^j / (1 - decay (1/4))) := by
    calc
      _ ≤ ∑ k ∈ Finset.range (j+1), (Q * G) * (b^(j-k) * a^k) :=
        Finset.sum_le_sum fun k _ => by
          rw [← mul_left_comm]
          exact mul_le_mul_of_nonneg_left (hInc k) (pow_nonneg hb _)
      _ ≤ _ := by
        rw [← Finset.mul_sum, ← hratio]
        exact mul_le_mul_of_nonneg_left (geometric_convolution_le ha hb hba j) (mul_nonneg hQ hG)
  dsimp only [ζ]
  rw [add_sub_add_left_eq_sub]
  calc
    _ ≤ C * e * _ := hShift W s bSrc P hs i l e he her hl j
    _ ≤ C * e * (A * G * a^j + Q * G * (a^j / (1 - decay (1/4)))) :=
      mul_le_mul_of_nonneg_left (add_le_add hEdge hSum) (mul_nonneg hC.le he.le)
    _ = _ := by change _ = (C * e * (A + Q / (1 - decay (1/4)))) * G * a^j; ring

end TiltedIsing.Impl.Reference
