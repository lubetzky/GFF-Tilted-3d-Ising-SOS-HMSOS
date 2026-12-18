-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePureTrackSymbol
public import TiltedIsing.Impl.Reference.PlaneCanonicalRunBounds
import TiltedIsing.Impl.Reference.JointStepGuards
import TiltedIsing.Impl.RG.CriticalFlowReferenceTerminal
import Mathlib.Tactic

/-! # Pure plane kinetic readout on the selected prescribed prefix -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem selectedPureTrack_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b)
    {θ Γ κ₀ a Q : ℝ} (hθ : 0 < θ) (hΓ : 1 ≤ Γ) (hκ₀ : 0 < κ₀)
    (ha : 0 < a) (hQ : 0 ≤ Q) :
    ∃ κ A δ : ℝ, 0 < κ ∧ κ ≤ κ₀ ∧ 0 < A ∧
      a + 4 * Real.sqrt Γ ≤ A ∧ a + A/4 ≤ A ∧ Γ ≤ (A/4)^2 ∧ 0 < δ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ),
        let D := packet7C3SelectedChart P i
        let z := nativeStepRatio D g
        let base := nativePositionOrdinaryTrackSeedLabels
        let labels (j : ℕ) := (nativePositionTrackLabels base j).2
        let U := nativePositionPlaneTrack base D g w 0 (nativePositionPlanePureQuarticSeed D g)
        ‖g‖ < δ → (∀ j, ‖z j‖ ≤ 1/201) →
        (∀ j, ‖packet7C3ComplexQuartic D j g‖ ≤ Q * ‖g‖) →
        ∀ k,
          let R := ((2 : ℝ)^k)⁻¹
          let E := nativeJetPlaneFamilyMass ((labels k).degree 0) κ A R R
            ((labels k).directions 0) (U k 0)
          E < ⊤ ∧ ENNReal.ofReal θ * E ≤ 1/2 := by
  obtain ⟨_, Γt, κt, _, hΓt, hκt, hTrack⟩ := selectedPositionPlaneTrack_ordinaryRemainder_le P
  let κ := min κ₀ κt
  have hκ : 0 < κ := lt_min hκ₀ hκt
  let A := max (4 * (a + 4 * Real.sqrt Γ))
    (max (16 * Real.sqrt Γt) (Real.sqrt (2048 * Γt * nativePositionPlaneTrimConstant κ)))
  have hA₀ : 0 < 4 * (a + 4 * Real.sqrt Γ) := by positivity
  have hA : 0 < A := hA₀.trans_le (le_max_left ..)
  have hΓA : a + 4 * Real.sqrt Γ ≤ A :=
    (by linarith [Real.sqrt_nonneg Γ] : a + 4 * Real.sqrt Γ ≤ 4 * (a + 4 * Real.sqrt Γ)).trans
      (le_max_left ..)
  have hA4 : a + A/4 ≤ A := by
    have h : 4 * (a + 4 * Real.sqrt Γ) ≤ A := le_max_left ..
    linarith [Real.sqrt_nonneg Γ]
  have hΓ4 : Γ ≤ (A/4)^2 := by
    have h : 4 * (a + 4 * Real.sqrt Γ) ≤ A := le_max_left ..
    rw [← Real.sq_sqrt (zero_le_one.trans hΓ)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg Γ) (by linarith) 2
  have hTrim : 512 * Γt / A^2 * nativePositionPlaneTrimConstant κ ≤ 1/4 := by
    have h : Real.sqrt (2048 * Γt * nativePositionPlaneTrimConstant κ) ≤ A :=
      (le_max_right ..).trans (le_max_right ..)
    have hsquare := (Real.sqrt_le_iff.mp h).2
    have hAsq : 0 < A^2 := sq_pos_of_pos hA
    rw [div_mul_eq_mul_div, div_le_iff₀ hAsq]
    nlinarith
  let Q' := Q / s.val^2
  let B := A^4 * Q'
  have hQ' : 0 ≤ Q' := by positivity
  have hB : 0 ≤ B := mul_nonneg (by positivity) hQ'
  obtain ⟨M, d, hM, hd, hBound⟩ := hTrack κ hκ (min_le_right ..) A hA
    ((le_max_left ..).trans (le_max_right ..)) hTrim Q' B hQ' hB
  let δ := min d ((1/2) / (θ * (2*M)))
  have hprod : 0 < θ * (2*M) := by positivity
  refine ⟨κ, A, δ, hκ, min_le_left .., hA, hΓA, hA4, hΓ4,
    lt_min hd (div_pos (by norm_num) hprod), ?_⟩
  intro i g w D z base labels U hg hz hq k
  have hζ k : nativeDivisor D g (k+1) ≠ 0 ∧ ‖(nativeDivisor D g (k+1))⁻¹‖ ≤ 17/16 := by
    rw [nativeDivisor_eq_one_add_stepRatio]
    refine ⟨?_, norm_inv_one_add_le_of_small ((hz k.succ).trans (by norm_num))⟩
    exact ne_zero_of_norm_sub_one_lt_one (by
      change ‖1 + z k.succ - 1‖ < 1
      simpa using (hz k.succ).trans_lt (by norm_num : (1 : ℝ)/201 < 1))
  have hSeed : nativeJetPlaneFamilyMass (base.2.degree 0) κ A 1 1 (base.2.directions 0)
      (nativePositionPlanePureQuarticSeed D g 0) ≤ ENNReal.ofReal (B * ‖g‖) := by
    rw [nativePositionPlanePureQuarticSeed_mass, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold B
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (selected_quartic_div_sqrtDisc_sq_le P i hQ 0 (hq 0))
      (by positivity)
  have hSeedSplit : nativePositionPlaneIrrelevantMass base.2 κ A 1 0
        (nativePositionPlanePureQuarticSeed D g) +
      nativePositionPlaneRelevantMass base.2 κ A 1 0 (nativePositionPlanePureQuarticSeed D g) ≤
        ENNReal.ofReal (B * ‖g‖) := by
    rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]
    exact hSeed
  let seed := nativePositionPlanePureQuarticSeed D g
  let b₁ := nativePositionPlaneIrrelevantMass base.2 κ A 1 0 seed
  let b₂ := nativePositionPlaneRelevantMass base.2 κ A 1 0 seed
  have hb₁ : b₁ ≤ ENNReal.ofReal (B * ‖g‖) :=
    (show b₁ ≤ b₁+b₂ from le_self_add).trans hSeedSplit
  have hb₂ : b₂ ≤ ENNReal.ofReal (B * ‖g‖) :=
    (show b₂ ≤ b₁+b₂ from le_add_self).trans hSeedSplit
  have hBase m l k : (base.2.directions m l k).length ≤ 2 := Nat.zero_le _
  have hSmall k : ‖nativeStepRatio D g (0+k)‖ ≤ 1/2 := by
    rw [Nat.zero_add]
    exact (hz k).trans (by norm_num)
  have hDiv k : ‖((packet7C3NativeOrdinaryHistory D g).normalization (0+k))⁻¹‖ ≤ 17/16 := by
    rw [packet7C3NativeOrdinaryHistory_normalization_eq, Nat.zero_add]
    exact (hζ k).2
  have hQuart k : ‖((packet7C3NativeOrdinaryHistory D g).localCoefficients (0+k+1)).quartic /
        ((packet7C3Parameters D).sqrtDisc : ℂ)^2‖ ≤ Q' * ‖g‖ :=
    selected_quartic_div_sqrtDisc_sq_le P i hQ (0+k+1) (hq (0+k+1))
  have hM' := hBound i g w 0 base seed (hg.trans_le (min_le_left ..)) hBase
    hSmall hDiv hQuart (by simpa using hb₁) (by simpa using hb₂) k
  simp only
  rw [nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]
  have hu := add_le_add hM'.1 hM'.2
  simp only [Nat.zero_add] at hu
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hu
  refine ⟨hu.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  refine (mul_le_mul' le_rfl hu).trans ?_
  rw [← ENNReal.ofReal_mul hθ.le]
  have hs := (lt_div_iff₀ hprod).mp
    (hg.trans_le (min_le_right ..))
  rw [show θ * (M * ‖g‖ + M * ‖g‖) = ‖g‖ * (θ * (2*M)) by ring]
  exact (ENNReal.ofReal_le_ofReal hs.le).trans (by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp)

/-- On the selected chart and on the ordinary quartic and ratio guards,
the raw pure plane kinetic contact gives the canonical prescribed scalar. -/
theorem selectedPositionPlanePureTrack_kinetic_eq_prefixScalar_of_prefixGuards
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ Q : ℝ, 0 ≤ Q → ∃ δ > 0,
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ),
        let D := packet7C3SelectedChart P i
        let z := nativeStepRatio D g
        let base := nativePositionOrdinaryTrackSeedLabels
        let labels (j : ℕ) := (nativePositionTrackLabels base j).2
        let U := nativePositionPlaneTrack base D g w 0 (nativePositionPlanePureQuarticSeed D g)
        ‖g‖ < δ → (∀ j, ‖z j‖ ≤ 1/201) →
        (∀ j, ‖packet7C3ComplexQuartic D j g‖ ≤ Q * ‖g‖) →
        ∀ j, -(Complex.I * nativePositionShellTaylorContacts (labels j)
          (nativePositionShellGeometryP D g j) nativePositionTrimGeometryP (nativeDivisor D g j)
          1 (U j) 0 (nativePositionKineticLabel true 1)) =
          criticalComplexPrefixScalar D j
            (fun k => packet7C3ComplexQuartic D k.val g, fun k => z k.val) := by
  obtain ⟨S, m, C, hS, hm, hCalc, hShell⟩ :=
    physicalPacketFour_referenceShellBounds_before_member support hsupport
  obtain ⟨κK, ρK, ε, hκK, hρK, hε, hRes, hCan⟩ :=
    nativeOrdinaryHistory_canonicalBounds_of_shellBounds C.κ_pos C.c₁_pos C.cΓ_pos
  refine ⟨S, hS, ?_⟩
  intro W b s P hcap Q hQ
  obtain ⟨θ, Γ, κ₀, a, hθ, hΓ, hκ₀, ha, hScalar⟩ :=
    selectedPositionPlanePureTrack_kinetic_eq_prefixScalar_of_activity P
  obtain ⟨κ, A, d, hκ, hκcap, hA, hΓA, hA4, hΓ4, hd, hActivity⟩ :=
    selectedPureTrack_activity P hθ hΓ hκ₀ ha hQ
  let δ := min d (ε / max 1 Q)
  have hMax : 0 < max 1 Q := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨δ, lt_min hd (div_pos hε hMax), ?_⟩
  intro i g w D z base labels U hg hz hq j
  have hz' k : ‖z k‖ ≤ 1/96 := (hz k).trans (by norm_num)
  have hq' k : ‖packet7C3ComplexQuartic D k g‖ ≤ ε := by
    have he := ((lt_div_iff₀ hMax).mp (hg.trans_le (min_le_right ..))).le
    rw [mul_comm] at he
    exact (hq k).trans
      ((mul_le_mul_of_nonneg_right (le_max_right 1 Q) (norm_nonneg g)).trans he)
  have hζ k : nativeDivisor D g (k+1) ≠ 0 ∧ ‖(nativeDivisor D g (k+1))⁻¹‖ ≤ 17/16 := by
    rw [nativeDivisor_eq_one_add_stepRatio]
    refine ⟨?_, norm_inv_one_add_le_of_small ((hz k.succ).trans (by norm_num))⟩
    exact ne_zero_of_norm_sub_one_lt_one (by
      change ‖1 + z k.succ - 1‖ < 1
      simpa using (hz k.succ).trans_lt (by norm_num : (1 : ℝ)/201 < 1))
  have hPlane := hActivity i g w (hg.trans_le (min_le_left ..)) hz hq
  have hCanon := hCan D g hq' hz' (fun k => (hShell W s b P hcap i.1 i.2).2 z k (hz' k))
  exact hScalar i g w hκ hκcap hA hΓA hA4 hΓ4 hκK hρK hRes
    (fun k => (hz k).trans (by norm_num))
    (fun k => ⟨(hζ k).1, (hζ k).2.trans (by norm_num)⟩)
    hPlane (fun k => (hCanon k).1)
    (fun k => ⟨(hCanon k).2.1, (hCanon k).2.2.1, (hCanon k).2.2.2.1⟩)
    (fun k => ⟨(hCanon k).2.2.2.2.1, (hCanon k).2.2.2.2.2.1, (hCanon k).2.2.2.2.2.2.1⟩)
    (fun k => (hCanon k).2.2.2.2.2.2.2) j

end TiltedIsing.Impl.Reference.Packet7R1
