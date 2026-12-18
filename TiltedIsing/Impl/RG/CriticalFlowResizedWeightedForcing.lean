-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowResizedEndpointForcing
public import TiltedIsing.Impl.RG.CriticalFlowResizedCurvatureMarks
public import TiltedIsing.Impl.RG.CriticalFlowTailContraction
import TiltedIsing.Impl.RG.CoefficientRgPhysicalS2Symmetry
import TiltedIsing.Impl.RG.CoefficientRgComplexReferenceReadout
import TiltedIsing.Impl.RG.CriticalFlowComplexShellInterpolation
import Mathlib.Tactic

/-! # Weighted nonreference force on the fixed native chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51
open scoped ENNReal

private theorem packetFour_resizedCurvatureRatio_le_historyDecay : (2 / 3 : ℝ) ≤ criticalHistoryDecay := by
  have h : criticalHistoryDecay = (1 / 2 : ℝ) ^ (8 : ℝ)⁻¹ := by
    unfold criticalHistoryDecay criticalHistoryExponent
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [h, Real.le_rpow_inv_iff_of_pos (by norm_num : (0 : ℝ) ≤ 2 / 3)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) < 8)]
  norm_num [← Real.rpow_natCast]

/-- The complex force with the pure reference contribution removed
has the weighted bound on the fixed native chart. The initial trim,
quadratic change, and curvature change are compared at common field
ratios. The constants and weights are chosen before the member, endpoint
and shell depth (the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem physicalPacketFour_weightedNonreferenceForcing_on_resizes
    (support : ℝ) (hsupport : 0 < support) (κmax : {x : ℝ // 0 < x}) :
    ∃ S e₀ C : ℝ, 0 < S ∧ 0 < e₀ ∧ 0 < C ∧
      ∃ κ ρ : ℝ, 0 < κ ∧ κ ≤ κmax.val ∧ 1 ≤ ρ ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let base := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (cut : {x : ℝ // 0 < x}) (hcut : cut.val ≤ base.shell.dStar.val),
          let D := criticalResizeCutoff base cut hcut
          ∀ (V : JetKernel D.shell.p) (e δ : ℝ), 0 < e → e ≤ e₀ → 0 ≤ δ → δ ≤ e ^ 2 →
          (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt
            κ ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal δ →
          ∀ H : SourceCriticalComplexHistory, H.InDomain (2 * e) →
            ∀ j, ‖sourceCriticalComplexNonreferenceBeta D V H j‖ ≤
              C * (δ + e ^ 2 + e * infraredScale D.shell 0) * criticalTailRatio ^ j := by
  obtain ⟨S₀, e₀, Cq, K, hS₀, he₀, hCq, hKκ, hEndpoint⟩ :=
    physicalPacketFour_endpointForcing_on_resizes support hsupport κmax
  obtain ⟨S₁, e₁, Ccurv, hS₁, he₁, hCcurv, hCurvature⟩ :=
    physicalPacketFour_curvatureMarks_on_resizes support hsupport
  obtain ⟨a, S₂, σ, c₁, cΓ, _, e₂, B, ha, hS₂, hσ, hc₁, hcΓ, _, he₂, hB, hShell⟩ :=
    physicalPacketFour_curvatureShells_on_resizes support hsupport
  obtain ⟨u, v, e₃, hu, hv, he₃, hPhases⟩ :=
    criticalComplexCanonicalUnrescaled_referenceSymbolPhases hσ hc₁ hcΓ
  let A := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  let M := max Ccurv (max K.calculusMemoryConstant Cq)
  let Q := 2 * M + 4 * M * (1 - A / criticalHistoryDecay)⁻¹ + 4 * B
  let α := max 4 (3 * K.cS)⁻¹
  let r := min e₀ (min e₁ (min e₂ (min e₃ (min a (min (1/96)
    (min B⁻¹ (Real.sqrt (K.ε₀ / α))))))))
  have hα : 0 < α := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr : 0 < r := lt_min he₀ (lt_min he₁ (lt_min he₂ (lt_min he₃ (lt_min ha
    (lt_min (by norm_num) (lt_min (inv_pos.mpr hB)
      (Real.sqrt_pos.mpr (div_pos K.epsilon_pos hα))))))))
  have hA : 0 ≤ A := Real.rpow_nonneg (by norm_num) _
  have hM : 0 < M := hCcurv.trans_le (le_max_left _ _)
  have hAdecay : A < criticalHistoryDecay := Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    (by norm_num [criticalHistoryExponent] : -(3 / 4 : ℝ) < -criticalHistoryExponent)
  have hgap : 0 < 1 - A / criticalHistoryDecay :=
    sub_pos.mpr ((div_lt_one criticalTailRatio_pos).mpr hAdecay)
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  refine ⟨min S₀ (min S₁ S₂), min (r/2) (1/2), Q * α,
    lt_min hS₀ (lt_min hS₁ hS₂), lt_min (by positivity) (by norm_num), mul_pos hQ hα,
    K.κ, K.ρ, K.κ_pos, hKκ, K.rho_ge_one, ?_⟩
  intro W s b P hs i y base cut hcut D V e δ he her hδ hδe hV H hH
  let x := 2 * e
  let d k := D.shell.dStar.val * (2 / 3 : ℝ) ^ k
  let z := criticalComplexScalarHistory D H.lambda
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx₁ : x ≤ 1 := by dsimp [x]; linarith [her.trans (min_le_right _ _)]
  have hxR : x ≤ r := by dsimp [x]; linarith [her.trans (min_le_left _ _)]
  have hCaps := hxR
  simp only [r, le_min_iff] at hCaps
  obtain ⟨hx₀, hxCurv, hxScalar, hxPhase, hxa, hx96, hxB, hxTrim⟩ := hCaps
  have hδ' : 0 ≤ α * δ := mul_nonneg hα.le hδ
  have hδK : α * δ ≤ K.ε₀ := by
    have hsquare := pow_le_pow_left₀ hx hxTrim 2
    rw [Real.sq_sqrt (div_nonneg K.epsilon_pos.le hα.le)] at hsquare
    have heSq : e ^ 2 ≤ x ^ 2 := by dsimp [x]; nlinarith [sq_nonneg e]
    exact (mul_le_mul_of_nonneg_left (hδe.trans (heSq.trans hsquare)) hα.le).trans_eq
      (by field_simp)
  have hV' : (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt
      K.κ K.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * K.cS * (α * δ)) := by
    refine hV.trans (ENNReal.ofReal_le_ofReal ?_)
    have hc : 0 < 3 * K.cS := by positivity [K.cS_pos]
    have ha' : 1 ≤ 3 * K.cS * α := by
      rw [mul_comm, ← div_le_iff₀ hc, one_div]
      exact le_max_right _ _
    simpa only [mul_assoc, one_mul] using mul_le_mul_of_nonneg_right ha' hδ
  obtain ⟨hScalar, hShells⟩ := hShell W s b P
    (hs.trans ((min_le_right _ _).trans (min_le_right _ _))) i y cut hcut
  have hz₀ k : ‖z k‖ ≤ B * x ^ 2 := hScalar H.lambda x hx hxScalar hH.2 k
  have hz k : ‖z k‖ ≤ x := by
    have hw : x * B ≤ 1 := (le_div_iff₀ hB).mp (by simpa only [one_div] using hxB)
    exact (hz₀ k).trans (by nlinarith only [mul_le_mul_of_nonneg_right hw hx])
  have hS k := (hShells z (fun i => (hz i).trans hxa) k).2.1
  have hRef : CoefficientRgComplexReferenceReadoutAt D H := by
    apply CoefficientRgComplexReferenceReadoutAt.of_referenceSlope
    intro j w k
    let U := criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory H.lambda)
      (JetKernel.zero D.shell.p) z true j
    obtain ⟨hf, hrot, hreflect⟩ := hPhases D H.lambda z j x hx hxPhase
      (fun k _ => hH.2 k) (fun k _ => (hz k).trans hx96) (fun k _ => hS k)
    obtain ⟨c, hc⟩ := hf.referenceCommonSlope_of_symbolPhases hu hv hrot hreflect
    have hne : linearDispersion D.shell 0 (jetMomentumBasis 0) ≠ 0 := by
      intro hz
      have hh : D.shell.differential 0 (jetMomentumBasis 0) = D.shell.differential 0 0 := by
        rw [map_zero]
        exact hz
      have bad := (D.shell.differential_bijective 0).1 hh
      simp [jetMomentumBasis] at bad
    have heq : z (j + 1) = c := by
      have ht := criticalComplexScalarHistory_step D H.lambda j
      change z (j + 1) = (U.localReadout (infraredScale D.shell (j + 1))).slope 0 0 /
        linearDispersion D.shell 0 (jetMomentumBasis 0) at ht
      rwa [hc, mul_div_cancel_right₀ _ hne] at ht
    change (jetFlowLocalEncode ((U.normalize (1 + z (j + 1))).localReadout
      (infraredScale D.shell (j + 1)))).2.1 w k = _
    rw [U.localReadout_normalize]
    change (1 + z (j + 1))⁻¹ * (U.localReadout (infraredScale D.shell (j + 1))).slope w k =
      z (j + 1) * linearDispersion D.shell w (jetMomentumBasis k) / (1 + z (j + 1))
    rw [hc, ← heq, div_eq_mul_inv, mul_comm]
  have hd k : d k ≤ infraredScale D.shell 0 * criticalHistoryDecay ^ k := by
    simpa [d, infraredScale] using mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) packetFour_resizedCurvatureRatio_le_historyDecay k)
      D.shell.dStar.property.le
  have hjet : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num) _
  have hjetA : jetFlowDecay ≤ A := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hendpoint := hEndpoint W s b P (hs.trans (min_le_left _ _)) i y cut hcut V H z x (α * δ)
    hx hx₀ hδ' hδK hH hz hV'
  have hmarked (j : ℕ) : ‖sourceCriticalComplexNonreferenceBeta D V H j‖ ≤
      2 * M * (α * δ * A ^ j + x * ∑ k ∈ Finset.range (j + 1), A ^ (j - k) * (‖H.q k‖ + d k)) +
        (4 * B) * x ^ 2 * ‖H.q j‖ := by
    apply sourceCriticalComplexNonreferenceBeta_le_of_shellMarks D V H j A x (α * δ) M (4 * B) d
      ((hz _).trans (hx96.trans (by norm_num))) (by nlinarith only [hz₀ (j + 1)])
      (hRef.reference_mass j) (hRef.reference_slope j)
    · have hh := (hendpoint j).1
      rw [mul_assoc] at hh
      exact hh.trans (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hjet hjetA j) hδ')
        (mul_nonneg hδ' (pow_nonneg hjet _)) hM.le)
    · exact (hendpoint j).2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hx)
        (Finset.sum_nonneg (fun k _ => mul_nonneg (pow_nonneg hA _) (norm_nonneg _))))
    · intro k hk t ht
      obtain ⟨w, hw, hn⟩ := hCurvature W s b P
        (hs.trans ((min_le_right _ _).trans (min_le_left _ _))) i y cut hcut
        H.lambda x hx hxCurv hH.2 j k hk t ht
      have hdk : 0 ≤ d k := mul_nonneg D.shell.dStar.property.le (pow_nonneg (by norm_num) _)
      refine ⟨w, hw, hn.trans ?_⟩
      exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hjet hjetA (j-k)) hdk)
        (mul_nonneg (pow_nonneg hjet _) hdk) (mul_nonneg hM.le hx)
  have hs₀ : 0 ≤ infraredScale D.shell 0 := (div_pos D.shell.dStar.property (by positivity) :
    0 < infraredScale D.shell 0).le
  have hq k : ‖H.q k‖ ≤ 1 * x * criticalHistoryDecay ^ k := by
    rw [one_mul, criticalHistoryDecay_pow, ← div_eq_mul_inv]
    exact (le_div_iff₀ (criticalFlowHistoryWeight_positive k)).mpr
      (by simpa only [x, mul_comm] using hH.1 k)
  have hh := criticalBeta_complexBound_of_comparison (sourceCriticalComplexNonreferenceBeta D V H)
    (fun k => ‖H.q k‖) d A criticalHistoryDecay 1 x (α * δ) (infraredScale D.shell 0)
    (2 * M) (4 * B) hA criticalTailRatio_pos hAdecay (by norm_num) hx hx₁ hδ' hs₀
    (by positivity) (by positivity) hq hd hmarked
  intro j
  have hj : 0 ≤ criticalTailRatio ^ j := pow_nonneg criticalTailRatio_pos.le _
  have hα₄ : (4 : ℝ) ≤ α := le_max_left _ _
  have hsum : α * δ + x ^ 2 + x * infraredScale D.shell 0 ≤
      α * (δ + e ^ 2 + e * infraredScale D.shell 0) := by
    dsimp only [x]
    nlinarith only [mul_le_mul_of_nonneg_right hα₄ (sq_nonneg e),
      mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ α by linarith) (mul_nonneg he.le hs₀)]
  have hjbound : ‖sourceCriticalComplexNonreferenceBeta D V H j‖ ≤
      Q * (α * δ + x ^ 2 + x * infraredScale D.shell 0) * criticalTailRatio ^ j := by
    exact (hh j).trans_eq (by change _ = _ * _ * criticalHistoryDecay ^ j; dsimp only [Q]; ring)
  refine hjbound.trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hQ.le) hj).trans_eq (by ring)

end TiltedIsing.Impl.RG.Packet3
