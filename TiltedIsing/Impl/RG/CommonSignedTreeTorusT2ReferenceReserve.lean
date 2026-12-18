-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2Reference
import TiltedIsing.Impl.RG.CoefficientRgReferenceSampledOutput
import TiltedIsing.Impl.RG.JetKernelReadoutChart
import TiltedIsing.Impl.RG.JetKernelReadoutBound
import TiltedIsing.Impl.RG.ReferenceLatticeGMT20Bridge
import Mathlib.Tactic

/-! # Uniform magnitude of the readout on the moving member -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51
open scoped ENNReal

/-- Bound the actual pure-quartic reference scalar on the supplied prefix,
with the physical kinetic unit and the field coordinates kept fixed. -/
theorem physicalT2_referenceMagnitude_of_member (support : ℝ) (hsupport : 0 < support) :
    ∃ S η r K M : ℝ, 0 < S ∧ 0 < η ∧ η ≤ 1/96 ∧ 0 < r ∧ 0 < K ∧ 0 < M ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let A := movingNativeChart (P.O i y)
          (∀ w a, ‖(physicalKernelChart A false).unitJet w a‖ ≤ M) ∧
          ∀ (j : ℕ) (quartic ratio : Fin (j+1) → ℂ) (e : ℝ),
            0 ≤ e → e ≤ r →
            (∀ k, ‖quartic k‖ ≤ e) → (∀ k, ‖ratio k‖ ≤ η) →
            ‖physicalT2ReferenceScalar A j quartic ratio‖ ≤ K*e
    := by
  obtain ⟨S₀, η₀, κ₀, c₁, cΓ, hS₀, hη₀, hκ₀, hc₁, hcΓ, hShell⟩ :=
    physicalT2_referenceShell_of_member support hsupport
  obtain ⟨I, M, S₁, _, _, _, _, hI, hM, hS₁, _, _, _, _, hChart⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound support hsupport
  obtain ⟨κ, ρ, r, B, hκ, _, hρ, hr, hB, hOut⟩ :=
    coefficientRgComplexReferenceOutput_normAt_le_of_shellControl hκ₀ hc₁ hcΓ
  obtain ⟨C, hC, hRead⟩ := jetLocalReadout_norm_bound κ hκ
  let K := I * (C * ρ⁻¹^2 * B)
  have hK : 0 < K := by
    have hρ' : 0 < ρ := zero_lt_one.trans_le hρ
    dsimp [K]
    positivity
  let η := min η₀ (1/96)
  refine ⟨min S₀ S₁, η, r, K, 2*M, lt_min hS₀ hS₁, lt_min hη₀ (by norm_num),
    min_le_right _ _, hr, hK, by positivity, ?_⟩
  intro W s b P hP i y A
  let O := P.O i y
  let D := physicalNativeShellChart A
  obtain ⟨hInv, hMap, _, _⟩ :=
    hChart i.val (P.fast i) rfl (P.support_eq i).le (hP.trans (min_le_right _ _)) y O (P.chart i y)
  have hInv' : ‖A.A.symm.toContinuousLinearMap‖ ≤ I := hInv
  have hMap' : ‖A.A.toContinuousLinearMap‖ ≤ M := hMap
  have hBasis (a : Fin 2) : ‖jetMomentumBasis a‖ = 1 := by
    fin_cases a <;> norm_num [jetMomentumBasis, Prod.norm_def, Real.norm_eq_abs]
  refine ⟨?_, ?_⟩
  · intro w a
    change ‖linearDispersion A.shell w (jetMomentumBasis a)‖ ≤ 2*M
    rw [adaptedLinearDispersion_norm]
    have h := A.A.toContinuousLinearMap.le_opNorm (jetMomentumBasis a)
    change ‖A.A (jetMomentumBasis a)‖ ≤
      ‖A.A.toContinuousLinearMap‖ * ‖jetMomentumBasis a‖ at h
    rw [hBasis, mul_one] at h
    have h₂ : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
    exact (momentumNorm_le_sqrt_two_mul_productNorm _).trans
      (mul_le_mul h₂ (h.trans hMap') (norm_nonneg _) (by norm_num))
  intro j quartic ratio e he her hq hz
  let l := physicalT2ExtendPrefix quartic
  let z := physicalT2ExtendPrefix ratio
  let U := criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory l) (.zero D.shell.p) z true j
  let t := infraredScale D.shell (j+1)
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have hl (k : ℕ) (hk : k ≤ j) : ‖l k‖ ≤ e := by
    simpa only [l, physicalT2ExtendPrefix, dite_eq_left hk] using hq ⟨k, Nat.lt_succ_of_le hk⟩
  have hz' (k : ℕ) (hk : k ≤ j) : ‖z k‖ ≤ 1/96 := by
    simpa only [z, physicalT2ExtendPrefix, dite_eq_left hk] using
      (hz ⟨k, Nat.lt_succ_of_le hk⟩).trans (min_le_right _ _ : η ≤ 1/96)
  have hControl (k : ℕ) (hk : k ≤ j) :
      Nonempty (JetKernelTreeShellControl (sourceRGShellPairing D (criticalComplexShells D z true k))
        κ₀ (infraredScale D.shell k) c₁ cΓ) := by
    let h : Hist k := fun a => ((0, 0, 0), z a)
    have hCap (a : Fin (k+1)) : ‖(h a).2‖ ≤ η₀ := by
      have ha := (Nat.le_of_lt_succ a.isLt).trans hk
      simpa only [h, z, physicalT2ExtendPrefix, dite_eq_left ha] using
        (hz ⟨a, Nat.lt_succ_of_le ha⟩).trans (min_le_left _ _ : η ≤ η₀)
    have hC := hShell W s b P (hP.trans (min_le_left _ _)) i y k h hCap
    have heq : (physicalKernelChart A true).mult k h = criticalComplexShells D z true k := by
      have hp (a : ℕ) (ha : a ≤ k) : physicalShellRatio h a = z a := by
        simp only [physicalShellRatio, dite_eq_left ha, h]
      change criticalComplexShells D (physicalShellRatio h) true k = _
      funext w q
      simp only [criticalComplexShells, hp k le_rfl,
        criticalComplexCumulativeNormalization_congr_prefix (k-1)
          (fun a ha => hp a (ha.trans (Nat.sub_le _ _)))]
    exact heq ▸ hC.1.2
  have hU : U.normAt κ ρ t ≤ ENNReal.ofReal (B*e) := hOut D l z j e he her hl hz' hControl
  have hR := (hRead D.shell.p U ρ t hρ ht (hU.trans_lt ENNReal.ofReal_lt_top)).trans
    (mul_le_mul_right hU (ENNReal.ofReal (C * ρ⁻¹^2)))
  have hMag : ((U.localReadout t).magnitude : ℝ) ≤ (C * ρ⁻¹^2) * (B*e) := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ C * ρ⁻¹^2)] at hR
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hR
  have hSlope : ‖(U.localReadout t).slope 0 0‖ ≤ (C * ρ⁻¹^2) * (B*e) := by
    apply le_trans _ hMag
    have hh := jetFlowLocalEncode_norm_le_magnitude (U.localReadout t)
    let v := jetFlowLocalEncode (U.localReadout t)
    exact (norm_le_pi_norm (v.2.1 0) 0).trans
      ((norm_le_pi_norm v.2.1 0).trans ((norm_fst_le v.2).trans ((norm_snd_le v).trans hh)))
  let L := linearDispersion A.shell 0 (jetMomentumBasis 0)
  have hL : 1 ≤ I * ‖L‖ := by
    let q := jetMomentumBasis 0
    have h := A.A.symm.toContinuousLinearMap.le_opNorm (A.A q)
    change ‖A.A.symm (A.A q)‖ ≤ ‖A.A.symm.toContinuousLinearMap‖ * ‖A.A q‖ at h
    rw [A.A.symm_apply_apply, hBasis] at h
    change 1 ≤ I * ‖linearDispersion A.shell 0 q‖
    rw [adaptedLinearDispersion_norm]
    exact h.trans (mul_le_mul hInv' (momentumProductNorm_le _) (norm_nonneg _) hI.le)
  have hL' : 0 < ‖L‖ := norm_pos_iff.mpr (physicalSlopeUnit A).ne_zero
  change ‖(U.localReadout t).slope 0 0 / L‖ ≤ _
  rw [norm_div]
  apply (div_le_iff₀ hL').mpr
  calc
    _ ≤ (C * ρ⁻¹^2) * (B*e) := hSlope
    _ ≤ (I * ‖L‖) * ((C * ρ⁻¹^2) * (B*e)) := le_mul_of_one_le_left (by positivity) hL
    _ = K*e*‖L‖ := by dsimp [K]; ring

end TiltedIsing.Impl.RG.Packet3
