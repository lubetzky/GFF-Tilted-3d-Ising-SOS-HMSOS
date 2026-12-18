-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowPrintedAdapterRevised
public import TiltedIsing.Impl.RG.CriticalFlowFixedDispersionStatement
public import TiltedIsing.Impl.Reference.C3SelectedFamily
import all TiltedIsing.Impl.Reference.C3QuarticFlatContinuation
import TiltedIsing.Impl.RG.CoefficientRgCausalReferencePrescribedAnalytic
import TiltedIsing.Impl.RG.CoefficientRgCausalTwoHistoryReadout
import TiltedIsing.Impl.RG.CoefficientRgComplexReferenceCommonSlope
import TiltedIsing.Impl.RG.CriticalFlowReferenceTrimReality
import TiltedIsing.Impl.RG.JetKernelBetaNormalization
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2CanonicalRestriction

/-! # Complex flat cancellation on the selected printed comparison charts

§5.7.1 [`sec:sharp-source-flow`]. The signed complex reference recursion agrees
with the real quartic at every real prefix. Use the printed trajectory
to pin its flat limit and the complex dyadic comparison to bound its tail.
-/

public section

open Filter Metric
open scoped Topology ComplexConjugate

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem quarticReference_eq_real_of_commonSlope
    (D : AdaptedInfraredCutoffData) (j : ℕ) (v : Fin (j+1) → ℝ) :
    let l := criticalExtendPrefix v
    let L : ℕ → ℂ := fun k => l k
    CoefficientRgComplexReferenceSlopeAt D (criticalComplexPureHistory L) →
    (∀ k, 1 + criticalComplexScalarHistory D L (k+1) ≠ 0) →
    coefficientRgComplexReferencePrefixBeta D j (fun i => (v i : ℂ)) =
      (normalizedPureReferenceBeta D l j : ℂ) := by
  intro l L hSlope hGuard
  have hRe := normalizedPureReferenceBeta_eq_re_complexPrefix_of_commonSlope D j v hSlope hGuard
  have hL : criticalExtendComplexPrefix (fun i => (v i : ℂ)) = L := by
    funext k
    by_cases hk : k < j+1 <;>
      simp only [L, l, criticalExtendComplexPrefix, criticalExtendPrefix, hk, dite_true, dite_false,
        Complex.ofReal_zero]
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D l)
  have hz : criticalComplexScalarHistory D L = fun k => (R.z k : ℂ) :=
    funext (criticalComplexScalarHistory_eq_canonical_of_commonSlope D l hSlope hGuard)
  let Q := ((criticalCanonicalReferenceUnrescaled D l R.z j).localReadout
    (infraredScale D.shell (j+1))).quartic
  have hQ : conj Q = Q := (criticalCanonicalReferenceUnrescaled_localReadout_real D l R.z j).2.2
  have hForm : coefficientRgComplexReferencePrefixBeta D j (fun i => (v i : ℂ)) =
      (1 + (R.z (j+1) : ℂ))⁻¹ ^ 2 * Q - (l j : ℂ) := by
    rw [coefficientRgComplexReferencePrefixBeta_eq_output, hL]
    unfold criticalComplexOutputReadout
    rw [hz, coefficientRgComplexReferenceUnrescaled_ofReal D l R.z R.z_zero,
      JetKernel.localReadout_normalize]
    rfl
  have hConj : conj (coefficientRgComplexReferencePrefixBeta D j (fun i => (v i : ℂ))) =
      coefficientRgComplexReferencePrefixBeta D j (fun i => (v i : ℂ)) := by
    rw [hForm]
    simp only [map_sub, map_mul, map_pow, map_inv₀, map_add, map_one, Complex.conj_ofReal, hQ]
  exact (Complex.conj_eq_iff_re.mp hConj).symm.trans (congrArg Complex.ofReal hRe.symm)

/-- The reference flat increment has the half-rate bound, uniformly on the
 chart family below a common scale cap. -/
private theorem packet7C3Selected_flatBeta_of_printedLocalizationV2
    (support : ℝ) (hsupport : 0 < support) (S : ℝ) (hS : 0 < S)
    (hLocalization : GMT17Printed.ReferenceLocalizationComparisonV2
      (physicalPacketFourNativeCharts support S))
    (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S' r C : ℝ, 0 < S' ∧ S' ≤ S ∧ 0 < r ∧ 0 < C ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S' →
        ∀ i : W.weights × DressedSourceParameter s.val b,
          ∀ (t : ℝ), |t| ≤ r → ∀ j : ℕ,
            |normalizedPureReferenceBeta (packet7C3SelectedChart P i) (fun _ => t) j| ≤
              C * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (j : ℝ)) := by
  have hTrajectory := physicalPacketFour_trajectoryComparison_of_printedLocalizationV2
    support hsupport S hS hLocalization hPrinted
  obtain ⟨S', r, C, hS', hr, hC, hflat⟩ :=
    physicalPacketFour_flatReferenceCancellation_of_trajectoryComparison support hsupport hTrajectory
  refine ⟨min S' S, r, C, lt_min hS' hS, min_le_right _ _, hr, hC, ?_⟩
  intro W s b P hs i
  exact hflat W s b P (hs.trans (min_le_left _ _)) i.1 i.2

private theorem packet7C3Selected_complexFlatBeta_of_realLimit
    (support : ℝ) (hsupport : 0 < support) {S₄ r₄ : ℝ} (hS₄ : 0 < S₄) (hr₄ : 0 < r₄)
    (hLimit : ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S₄ →
      ∀ (i : W.weights × DressedSourceParameter s.val b) (t : ℝ), |t| ≤ r₄ →
        Tendsto (normalizedPureReferenceBeta (packet7C3SelectedChart P i) (fun _ => t)) atTop (𝓝 0)) :
    ∃ S' r C : ℝ, 0 < S' ∧ S' ≤ S₄ ∧ 0 < r ∧ 0 < C ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S' →
        ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (z : ℂ), ‖z‖ < r →
          ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => z)‖ ≤
            C * ‖z‖^2 * ((2 : ℝ) ^ (-(1/2 : ℝ)))^j := by
  obtain ⟨S₁,m,K,hS₁,hm,hK,hMember⟩ := physicalPacketFour_referenceShellBounds_before_member support hsupport
  obtain ⟨S₂,r₂,hS₂,hr₂,hSame⟩ := physicalPacketFour_referencePrefixBeta_sameDepth_on_member support hsupport
  obtain ⟨S₃,r₃,B,hS₃,hr₃,hB,hShift⟩ := physicalPacketFour_referenceBeta_dyadicShift_of_sameDepth support hsupport
  obtain ⟨rA,hrA,hAnalytic⟩ := coefficientRgComplexReferencePrefixes_analytic_of_shellControl K hK hm
    (show (0 : ℝ) < 1/96 by norm_num) le_rfl
  obtain ⟨rQ,hrQ,hReadout⟩ := coefficientRgComplexReferenceReadout_uniform_of_shellBounds K hK hm
  obtain ⟨rZ,_,hrZ,_,hScalar⟩ := coefficientRgReferenceScalarHistory_le_of_shellControl K hK hm
    (show (0 : ℝ) < 1/96 by norm_num) le_rfl
  let a := (2 : ℝ) ^ (-(1/2 : ℝ))
  have ha : 0 ≤ a := Real.rpow_nonneg (by norm_num) _
  have ha' : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let r := min rA (min rQ (min rZ (min r₂ (min r₃ r₄))))
  have hr : 0 < r := lt_min hrA (lt_min hrQ (lt_min hrZ (lt_min hr₂ (lt_min hr₃ hr₄))))
  have hrle : r ≤ rA ∧ r ≤ rQ ∧ r ≤ rZ ∧ r ≤ r₂ ∧ r ≤ r₃ ∧ r ≤ r₄ := by
    simp only [r, min_le_iff, le_refl, or_true, true_or, and_self]
  refine ⟨min S₁ (min S₂ (min S₃ S₄)), r, B/(1-a), lt_min hS₁ (lt_min hS₂ (lt_min hS₃ hS₄)),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)), hr,
    div_pos hB (sub_pos.mpr ha'), ?_⟩
  intro W s b P hs i
  let D := packet7C3SelectedChart P i
  let β j (z : ℂ) := coefficientRgComplexReferencePrefixBeta D j (fun _ => z)
  obtain ⟨hLin,hShell⟩ := hMember W s b P (hs.trans (min_le_left _ _)) i.1 i.2
  have hTree (u : ℂ) (hu : ‖u‖ ≤ 1/96) (k : ℕ) := (hShell (fun _ => u) k hu).1.2
  have hA (j : ℕ) : AnalyticOnNhd ℂ (β j) (ball 0 r) := by
    intro x hx
    have hz : (fun _ : Fin (j+1) => x) ∈ ball 0 (4*r) :=
      mem_ball_zero_iff.mpr ((pi_norm_const_le x).trans_lt
        ((mem_ball_zero_iff.mp hx).trans_le (by linarith)))
    exact (hAnalytic D r hr hrle.1 hLin hTree j _ hz).comp (analyticAt_pi_iff.mpr fun _ => analyticAt_id)
  have hStep (j : ℕ) (z : ℂ) (hz : ‖z‖ < r) :
      ‖β (j+1) z - β j z‖ ≤ B * ‖z‖^2 * a^j :=
    hShift W s b P (hs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      i.1 i.2 z (hz.le.trans hrle.2.2.2.2.1)
      (fun k => hSame W s b P (hs.trans ((min_le_right _ _).trans (min_le_left _ _))) i.1 i.2 k _
        ((pi_norm_const_le z).trans (hz.le.trans hrle.2.2.2.1))) j
  refine quarticFlat_norm_le_of_dyadic_and_realLimit β hr hB.le ha ha' hA hStep ?_
  intro t ht htr
  have ht' : |t| ≤ r := by rw [abs_of_pos ht]; exact htr.le
  have hReal (j : ℕ) : β j t = (normalizedPureReferenceBeta D (fun _ => t) j : ℂ) := by
    let v : Fin (j+1) → ℝ := fun _ => t
    let l := criticalExtendPrefix v
    let L (k : ℕ) : ℂ := l k
    have hL (k : ℕ) : ‖L k‖ ≤ r := by
      by_cases hk : k < j+1
      · simpa only [L, l, v, criticalExtendPrefix, dite_eq_left hk, Complex.norm_real, Real.norm_eq_abs] using ht'
      · simp only [L, l, criticalExtendPrefix, dite_eq_right hk, Complex.ofReal_zero, norm_zero, hr.le]
    have hSlope := (hReadout D (criticalComplexPureHistory L) r hr.le hrle.2.1 hLin hL hShell).reference_slope
    have hGuard (k : ℕ) : 1 + criticalComplexScalarHistory D L (k+1) ≠ 0 := by
      have hZ := (hScalar D L r hr.le hrle.2.2.1 hLin hL hTree (k+1)).2
      have hnorm := norm_one_add_ge (x := criticalComplexScalarHistory D L (k+1))
      intro he
      rw [he, norm_zero] at hnorm
      linarith
    have hprefix (k : ℕ) (hk : k ≤ j) : l k = t := dite_eq_left (Nat.lt_succ_of_le hk)
    exact (quarticReference_eq_real_of_commonSlope D j v hSlope hGuard).trans
      (congrArg Complex.ofReal (normalizedPureReferenceBeta_congr_quarticPrefix D j hprefix))
  have h := hLimit W s b P
    (hs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    i t (ht'.trans hrle.2.2.2.2.2)
  simpa only [hReal, Function.comp_def, D, Complex.ofReal_zero] using
    (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp h

/-- The signed complex flat beta on the charts has the
uniform half-rate bound from the printed comparison and the genuine
printed GMT17 Proposition 10 trajectory. -/
theorem packet7C3Selected_complexFlatBeta_of_printedLocalizationV2
    (support : ℝ) (hsupport : 0 < support) (S : ℝ) (hS : 0 < S)
    (hLocalization : GMT17Printed.ReferenceLocalizationComparisonV2
      (physicalPacketFourNativeCharts support S))
    (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S' r C : ℝ, 0 < S' ∧ S' ≤ S ∧ 0 < r ∧ 0 < C ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S' →
        ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (z : ℂ), ‖z‖ < r →
          ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => z)‖ ≤
            C * ‖z‖^2 * ((2 : ℝ) ^ (-(1/2 : ℝ)))^j := by
  obtain ⟨S₄,r₄,C,hS₄,hS₄S,hr₄,_,hFlat⟩ :=
    packet7C3Selected_flatBeta_of_printedLocalizationV2 support hsupport S hS hLocalization hPrinted
  have hLimit (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b) (hs : s.val ≤ S₄)
      (i : W.weights × DressedSourceParameter s.val b) (t : ℝ) (ht : |t| ≤ r₄) :
      Tendsto (normalizedPureReferenceBeta (packet7C3SelectedChart P i) (fun _ => t)) atTop (𝓝 0) := by
    let a := (2 : ℝ) ^ (-(1/2 : ℝ))
    have ha : 0 ≤ a := Real.rpow_nonneg (by norm_num) _
    have ha' : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one ha ha').const_mul (C * |t|^2)
    rw [mul_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun j => ?_) hlim
    rw [Real.norm_eq_abs, ← Real.rpow_natCast a, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact hFlat W s b P hs i t ht j
  obtain ⟨S',r,C',hS',hS'₄,hr,hC',h⟩ :=
    packet7C3Selected_complexFlatBeta_of_realLimit support hsupport hS₄ hr₄ hLimit
  exact ⟨S',r,C',hS',hS'₄.trans hS₄S,hr,hC',h⟩

/-- The prescribed real flat beta tends to zero on the eligible resizes.
The scale cap and amplitude radius are chosen before the native member. -/
@[expose] def Packet7C3RealFlatLimitOnResizes (support : ℝ) : Prop :=
    ∃ S R : ℝ, 0 < S ∧ 0 < R ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let B := packet7C3SelectedChart P (i, y)
          ∀ (cut : {x : ℝ // 0 < x}) (hcut : cut.val ≤ B.shell.dStar.val),
            ∀ t : ℝ, |t| ≤ R →
              Tendsto (normalizedPureReferenceBeta (criticalResizeCutoff B cut hcut) (fun _ => t))
                atTop (𝓝 0)

/-- A real flat limit on the eligible resizes suffices for the selected-chart
complex half-rate, by taking the identity resize on each native chart. -/
theorem packet7C3Selected_complexFlatBeta_of_realLimit_on_resizes
    (support : ℝ) (hsupport : 0 < support) (hResizeLimit : Packet7C3RealFlatLimitOnResizes support) :
    ∃ S' r C : ℝ, 0 < S' ∧ 0 < r ∧ 0 < C ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S' →
        ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (z : ℂ), ‖z‖ < r →
          ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => z)‖ ≤
            C * ‖z‖^2 * ((2 : ℝ) ^ (-(1/2 : ℝ)))^j := by
  obtain ⟨S,r,hS,hr,hLimit⟩ := hResizeLimit
  have hSelected (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b) (hs : s.val ≤ S)
      (i : W.weights × DressedSourceParameter s.val b) (t : ℝ) (ht : |t| ≤ r) :
      Tendsto (normalizedPureReferenceBeta (packet7C3SelectedChart P i) (fun _ => t)) atTop (𝓝 0) := by
    let D := packet7C3SelectedChart P i
    have hResize (G : AdaptedInfraredCutoffData) : criticalResizeCutoff G G.shell.dStar le_rfl = G := by
      cases G
      rfl
    have h := hLimit W s b P hs i.1 i.2 D.shell.dStar le_rfl t ht
    change Tendsto (normalizedPureReferenceBeta (criticalResizeCutoff D D.shell.dStar le_rfl)
      (fun _ => t)) atTop (𝓝 0) at h
    rw [hResize] at h
    exact h
  obtain ⟨S',r',C,hS',_,hr',hC,h⟩ :=
    packet7C3Selected_complexFlatBeta_of_realLimit support hsupport hS hr hSelected
  exact ⟨S',r',C,hS',hr',hC,h⟩

end TiltedIsing.Impl.Reference
