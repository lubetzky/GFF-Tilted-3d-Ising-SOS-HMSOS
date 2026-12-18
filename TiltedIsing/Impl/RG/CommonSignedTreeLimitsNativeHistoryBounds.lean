-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowResizedShells
public import TiltedIsing.Impl.RG.CriticalFlowResizedReference
public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3HistoryBounds
import TiltedIsing.Impl.RG.CriticalFlowReference
import TiltedIsing.Impl.RG.CriticalFlowComplexRealShells
import TiltedIsing.Impl.RG.JetKernelFiniteHistoryMaps
import TiltedIsing.Impl.RG.CoefficientRgUniformReferencePrefix
import Mathlib.Tactic

/-! # Scalar normalization and sampled trees on the native packet chart

The native-chart analogue of `physicalPacketFive_c3HistoryBounds_of_initialTrim`:
on `physicalNativeShellChart (movingNativeChart (P.O i y))` for a member `P`,
the causal scalar normalization is quadratically small along a small quartic history,
and every prescribed sampled tree representation holds under the initial trim. -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51
open scoped ENNReal

/-- The local coefficients of the outer prescribed history are bounded by the
history smallness radius (public copy of a private lemma). -/
theorem nativeHistoryLocal_le
    (H : SourceCriticalHistory) (ζ : ℕ → ℂ) {ε r : ℝ} (hr : 0 ≤ r)
    (h : SourceCriticalHistorySmall H ε r) (k : ℕ) :
    ((criticalOuterHistory (sourceCriticalPrescribedHistory H ζ)).localCoefficients k).magnitude ≤ ε := by
  have hε : 0 ≤ ε := hr.trans h.2.2.2
  have hw : 1 ≤ criticalFlowHistoryWeight k := one_le_pow₀
    (Real.one_le_rpow (by norm_num) (by norm_num [criticalHistoryExponent]))
  have hq : ‖H.q k‖ ≤ r := by
    have hi := (le_iSup (fun i => ENNReal.ofReal (criticalFlowHistoryWeight i * ‖H.q i‖)) k).trans h.2.1
    exact (le_mul_of_one_le_left (norm_nonneg _) hw).trans ((ENNReal.ofReal_le_ofReal_iff hr).mp hi)
  apply (jetFlowLocalDecode_magnitude_le_norm
    ((fun w => (H.q k).1 w / 2), (fun w i => (H.q k).2 (w, i)), (H.lambda k : ℂ))).trans
  change max ‖fun w => (H.q k).1 w / 2‖
    (max ‖fun w i => (H.q k).2 (w, i)‖ ‖(H.lambda k : ℂ)‖) ≤ ε
  refine max_le ((pi_norm_le_iff_of_nonneg hε).mpr fun w => ?_)
    (max_le ((pi_norm_le_iff_of_nonneg hε).mpr fun w => (pi_norm_le_iff_of_nonneg hε).mpr fun a => ?_) ?_)
  · rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact (div_le_self (norm_nonneg _) (by norm_num)).trans
      ((norm_le_pi_norm _ w).trans ((norm_fst_le _).trans (hq.trans h.2.2.2)))
  · exact (norm_le_pi_norm _ (w, a)).trans ((norm_snd_le _).trans (hq.trans h.2.2.2))
  · simpa only [Complex.norm_real, Real.norm_eq_abs] using h.1 k

/-- The resize of a chart to its own upper scale is the chart itself. -/
theorem criticalResizeCutoff_self (D : AdaptedInfraredCutoffData) :
    criticalResizeCutoff D D.shell.dStar le_rfl = D := rfl

/-- On the native chart of every member below a common scale, the
causal scalar normalization is quadratically small along small quartic
histories, and every prescribed sampled tree representation holds once the
initial trim is bounded. -/
theorem physicalPacketFour_nativeHistoryBounds_of_initialTrim
    (support : ℝ) (hsupport : 0 < support) (κmax : {x : ℝ // 0 < x}) :
    ∃ (S e₀ L : ℝ) (K : JetFlowConstants),
      0 < S ∧ 0 < e₀ ∧ 0 < L ∧ K.κ ≤ κmax.val ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let D := physicalNativeShellChart (movingNativeChart (P.O i y))
          (∀ (l : CriticalQuarticHistory) (e : ℝ), 0 < e → e ≤ e₀ →
            (∀ j, |l j| ≤ e) →
            let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D l)
            (∀ j, 0 < R.Z j) ∧ ∀ j, |R.z j| ≤ L * e ^ 2) ∧
          ∀ (V : JetKernel D.shell.p) (H : SourceCriticalHistory) (e u δ κ ρ : ℝ),
            0 < e → e ≤ e₀ → 0 ≤ u →
            SourceCriticalHistorySmall H e u →
            0 ≤ δ → δ ≤ e → κ ≤ K.κ → 0 ≤ ρ → ρ ≤ K.ρ →
            (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt
              K.κ K.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * K.cS * δ) →
            let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
            let Dh := criticalHalfCutoff D
            let g := criticalCausalShells Dh (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false)
              R.z R.Z false
            let h := criticalOuterHistory
              (sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j + 1) : ℂ)))
            ∀ j, ConditionalRenormalizedTreesSampledRepresentationStatement D g h V κ ρ j := by
  obtain ⟨a, S, κs, c₁, cΓ, _, _, _, ha, hS, hκs, hc₁, hcΓ, _, _, _, hShell⟩ :=
    physicalPacketFour_curvatureShells_on_resizes support hsupport
  obtain ⟨T, m, C, hT, hm, _, hReference⟩ :=
    packetFour_referenceShellBounds_on_resizes support hsupport
  let I := {u : (W : CoefficientRgCompactLiquidWeightSet) ×
    (s : {x : ℝ // 0 < x}) × (b : ℝ) ×
    VacuumPacketOneMember W support s b × W.weights × DressedSourceParameter s.val b //
      u.2.1.val ≤ T}
  let D (u : I) := physicalNativeShellChart
    (movingNativeChart (u.val.2.2.2.1.O u.val.2.2.2.2.1 u.val.2.2.2.2.2))
  have hReferenceAt (u : I) := hReference u.val.1 u.val.2.1 u.val.2.2.1 u.val.2.2.2.1 u.property
    u.val.2.2.2.2.1 u.val.2.2.2.2.2 (D u).shell.dStar le_rfl
  obtain ⟨rScalar, L, hrScalar, hL, hAd⟩ :=
    criticalReference_admissible_of_shellBounds D C.κ_pos C.c₁_pos C.cΓ_pos hm
      (fun u => (hReferenceAt u).1) (fun u => (hReferenceAt u).2)
  obtain ⟨κcalc, hκcalc, hChoose⟩ := @jetFlow_choose_calculus_constants coefficientRgReferenceSampler
  let k : {x : ℝ // 0 < x} := ⟨min κcalc (min κs κmax.val), lt_min hκcalc (lt_min hκs κmax.property)⟩
  obtain ⟨K, hKκ, hK₁, hKΓ, hK⟩ := hChoose k (min_le_left _ _) c₁ cΓ hc₁ hcΓ
  have hκShell : K.κ ≤ κs := hKκ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hκMax : K.κ ≤ κmax.val := hKκ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨rTree, hrTree, hrK, hSmall⟩ := referencePlanar_preabsorption_smallness K
  refine ⟨min S T, min rScalar (min a rTree), L, K, lt_min hS hT,
    lt_min hrScalar (lt_min ha hrTree), hL, hκMax, ?_⟩
  intro W s b P hs i y O
  let u : I := ⟨⟨W, s, b, P, i, y⟩, hs.trans (min_le_right _ _)⟩
  have scalar (l : CriticalQuarticHistory) (e : ℝ) (he : 0 < e) (her : e ≤ rScalar)
      (h : ∀ j, |l j| ≤ e) := hAd u l e e he her he.le le_rfl h
  constructor
  · intro l e he her hl R
    obtain ⟨hZ, hN, _⟩ := scalar l e he (her.trans (min_le_left _ _)) hl
    exact ⟨hN, fun j => by simpa only [(hZ j).1, Complex.norm_real, Real.norm_eq_abs] using (hZ j).2.1⟩
  · intro V H e v δ κ ρ he her hv hH hδ hδe hκ hρ hρK hTrim R Dh g h j
    obtain ⟨hZ, hN, _⟩ := scalar H.lambda e he (her.trans (min_le_left _ _)) hH.1
    have hRatio (j : ℕ) : |R.z j| ≤ e := by
      simpa only [(hZ j).1, Complex.norm_real, Real.norm_eq_abs] using (hZ j).2.2.1.le
    have hRun (j : ℕ) : SourceRGShellBounds O j K.κ K.c₁ K.cΓ (g j) := by
      change SourceRGShellBounds O j K.κ K.c₁ K.cΓ
        (criticalCausalShells (criticalHalfCutoff O)
          (criticalMatchingShell (criticalHalfCutoff O) (adaptedInfraredCutoff O 0) false)
          R.z (criticalCumulativeNormalization R.z) false j)
      rw [← criticalComplexShells_ofReal O R.z R.z_zero false j]
      have hb := ((hShell W s b P (hs.trans (min_le_left _ _)) i y O.shell.dStar le_rfl).2
        (fun k => (R.z k : ℂ)) (fun k => by
          simpa only [Complex.norm_real, Real.norm_eq_abs] using
            (hRatio k).trans (her.trans ((min_le_right _ _).trans (min_le_left _ _)))) j).1
      obtain ⟨⟨hSupp, ⟨hTree⟩⟩, hSmooth⟩ := hb
      rw [hK₁, hKΓ]
      exact ⟨⟨hSupp, coefficientRgReferenceTreeControl_of_smallerWeight hTree K.κ_pos.le hκShell⟩, hSmooth⟩
    have hNorm (k : ℕ) : ‖h.normalization k - 1‖ ≤ e := by
      simpa only [h, criticalOuterHistory, sourceCriticalPrescribedHistory, add_sub_cancel_left,
        Complex.norm_real, Real.norm_eq_abs] using hRatio (k + 1)
    have heTree := her.trans ((min_le_right _ _).trans (min_le_right _ _) : _ ≤ rTree)
    have heK := heTree.trans hrK
    have he96 := heK.trans (K.epsilon_le.trans (min_le_left _ _))
    have hρpos := zero_lt_one.trans_le K.rho_ge_one
    have hLocal := nativeHistoryLocal_le H (fun k => 1 + (R.z (k + 1) : ℂ)) hv hH
    have hFlow : ReferencePlanarP115MarkedTreeFlow O K (sourceRGIntegration O g) h j e δ := by
      refine ⟨hδe, heK, ?_, fun k _ => hNorm k,
        referencePlanar_markedTree_normalization_reserve K h j e heK (fun k _ => hNorm k),
        ?_, fun k _ => hLocal k, fun k _ => hSmall e δ hδ hδe heTree k⟩
      · intro k _
        exact (hRun k).1.2.some.oneStepEstimate K.ρ e (h.normalization k) hρpos he96
      · intro k _ U
        rw [← coefficientRgReferenceSampler_trim, ← infraredScale_succ]
        exact @JetFlowCalculusBounds.trim_bound coefficientRgReferenceSampler K hK
          O.shell k (coefficientRgReferenceSampler_valid O (k + 1)) O.shell.p U
    exact sourceRG_sampledTreeRepresentation_of_shellControl O g h V K j hδ hκ hρ hρK
      hFlow (fun k _ => (hRun k).1.2) hTrim j le_rfl

end TiltedIsing.Impl.RG.Packet3
