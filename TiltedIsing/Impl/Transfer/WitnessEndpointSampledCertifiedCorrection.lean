-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalMember
public import TiltedIsing.Impl.RG.CoefficientRgSampledRecursion
public import TiltedIsing.Impl.Transfer.HmsosSampledNormalizationProducer
import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedCutoffModes
import TiltedIsing.Impl.Transfer.LastModeF54SampledCounterterm
import all TiltedIsing.Impl.Transfer.LastModeMovingF54CausalShift
import Mathlib.Tactic

/-! # The finite marked counterterm from the certified sampled history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge

/-- The local correction for the signed finite restart uses the actual
sampled output and the prescribed jet of the same endpoint. -/
@[expose] noncomputable def witnessSampledCertifiedGridCorrection
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
    (H : SourceCriticalHistory) (j : ℕ) : JetKernel D.shell.p :=
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
  let P := criticalOuterHistory (sourceCriticalPrescribedHistory H
    (fun k => 1 + (R.z (k + 1) : ℂ)))
  let Dh := criticalHalfCutoff D
  let g := criticalCausalShells Dh
    (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
  let s := infraredScale D.shell j
  let U := coefficientRgSampledIntegratedKernel D g P V j
  (JetKernel.localize D.shell.p s (P.localCoefficients j)).add
    ((JetKernel.localize D.shell.p s (U.localReadout s)).smul (-1))

/-- The canonical sampled covariance vanishes outside its active cutoff.
The support statement follows from the history's normalization recursion. -/
theorem witnessSampledCertifiedShells_support
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalHistory) :
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let Dh := criticalHalfCutoff D
    let g := criticalCausalShells Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
    ∀ j w q, adaptedInfraredCutoff D j q = 0 → g j w q = 0 := by
  intro R Dh g j w q hq
  rw [show g j = _ from criticalCausalShells_eq_outer D R.z R.Z R.z_zero R.Z_zero false j]
  exact jetWickAdaptedRunningMultiplier_eq_zero_of_cutoff_eq_zero D j w _ _ _ false q hq

/-- The ratio used by the finite shell rescaling is the adjacent ratio
of the canonical normalization of the certified history. -/
theorem witnessSampledCertifiedZ_ratio
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalHistory) :
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    (∀ j, 0 < R.Z j) →
      (fun j => (R.Z (j + 1) : ℂ) / (R.Z j : ℂ)) = fun j => 1 + (R.z (j + 1) : ℂ) := by
  intro R hZ
  funext j
  rw [(R.step j).2, Complex.ofReal_mul, mul_comm,
    mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (hZ j).ne'),
    Complex.ofReal_add, Complex.ofReal_one]

/-- The correction is local, so it can be periodized at every shell
weight before the torus or boundary character is fixed. -/
theorem witnessSampledCertifiedGridCorrection_finiteAt
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
    (H : SourceCriticalHistory) (j : ℕ) (κ ρ : ℝ) :
    (witnessSampledCertifiedGridCorrection D V H j).FiniteAt κ ρ (infraredScale D.shell j) := by
  unfold witnessSampledCertifiedGridCorrection
  exact (JetKernel.localize_finiteAt _ _ _ _ _).add
    ((JetKernel.localize_finiteAt _ _ _ _ _).smul (-1))
    (div_pos D.shell.dStar.property (by positivity)).le

set_option backward.isDefEq.respectTransparency false in
/-- At the signed first step the local subtraction cancels, and at
each later scale it is the negative kinetic jet. This is determined by
the certified compensated interaction and its own forward equation,
with its adjacent reference ratios (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]).
The identity applies before the choice of a torus, twist or mark. -/
theorem witnessSampledCertifiedGridCorrection_eq_of_tunedHistory
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
    (H : SourceCriticalHistory) (MP : CoefficientRgMatchedFlowParameters) (β : ℝ)
    (hHistory : LastModeSampledTunedHistoryAt D V H MP β) (hV : V.PhysicalReal) :
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    witnessSampledCertifiedGridCorrection D V H 0 = JetKernel.zero D.shell.p ∧
    ∀ j, witnessSampledCertifiedGridCorrection D V H (j + 1) =
      JetKernel.localize D.shell.p (infraredScale D.shell (j + 1))
        ⟨fun _ => 0, fun w i => -(R.z (j + 1) : ℂ) *
          linearDispersion D.shell w (jetMomentumBasis i) / (1 + (R.z (j + 1) : ℂ)), 0⟩ := by
  intro R
  obtain ⟨hstep, hinit, hreal, _, _⟩ := hHistory
  let Dh := criticalHalfCutoff D
  let P := sourceCriticalPrescribedHistory H (fun k => 1 + (R.z (k + 1) : ℂ))
  let g := criticalCausalShells Dh
    (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
  constructor
  · change V.localReadout (infraredScale Dh.shell 0) = P.localCoefficients 0 at hinit
    unfold witnessSampledCertifiedGridCorrection
    dsimp only [coefficientRgSampledIntegratedKernel]
    change (JetKernel.localize D.shell.p (infraredScale D.shell 0)
        ((criticalOuterHistory P).localCoefficients 0)).add
      ((JetKernel.localize D.shell.p (infraredScale D.shell 0)
        (V.localReadout (infraredScale D.shell 0))).smul (-1)) = JetKernel.zero D.shell.p
    rw [criticalOuterHistory_localize, ← hinit]
    have hs : infraredScale D.shell 0 ≠ 0 := (div_pos D.shell.dStar.property (by positivity)).ne'
    have hsh : infraredScale Dh.shell 0 ≠ 0 := (div_pos Dh.shell.dStar.property (by positivity)).ne'
    rw [localize_readout_eq_of_scales V hsh hs]
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.add, JetKernel.smul, JetKernel.zero]
  · intro j
    let s := infraredScale D.shell (j + 1)
    let sh := infraredScale Dh.shell (j + 1)
    let U := coefficientRgSampledIntegratedKernel D g (criticalOuterHistory P) V (j + 1)
    let L := U.localReadout sh
    obtain ⟨hm, hv, hq⟩ :=
      lastMode_sampledCounterterm_readout_of_forwardStep D V H hreal hV hstep j
    change (∀ w, (P.localCoefficients (j + 1)).nu w = L.nu w) at hm
    change (∀ w i, (P.localCoefficients (j + 1)).slope w i - L.slope w i =
      -(R.z (j + 1) : ℂ) * linearDispersion D.shell w (jetMomentumBasis i) / P.normalization j) at hv
    change (P.localCoefficients (j + 1)).quartic = L.quartic at hq
    have hs : s ≠ 0 := (div_pos D.shell.dStar.property (by positivity)).ne'
    have hsh : sh ≠ 0 := (div_pos Dh.shell.dStar.property (by positivity)).ne'
    change (JetKernel.localize D.shell.p s ((criticalOuterHistory P).localCoefficients (j + 1))).add
      ((JetKernel.localize D.shell.p s (U.localReadout s)).smul (-1)) = _
    rw [criticalOuterHistory_localize, localize_readout_eq_of_scales U hs hsh]
    change (JetKernel.localize D.shell.p sh (P.localCoefficients (j + 1))).add
      ((JetKernel.localize D.shell.p sh L).smul (-1)) =
      JetKernel.localize D.shell.p s
        ⟨fun _ => 0, fun w i => -(R.z (j + 1) : ℂ) *
          linearDispersion D.shell w (jetMomentumBasis i) / P.normalization j, 0⟩
    apply JetKernel.ext_value
    funext n a x
    simp only [JetKernel.localize, JetKernel.add, JetKernel.smul, JetKernel.finSum, hm, hq,
      mul_zero, neg_one_mul, ← sub_eq_add_neg, add_sub_add_right_eq_sub, add_sub_add_left_eq_sub]
    rw [show (∑ w : Fin 2, (jetLocalQuadratic D.shell.p w JetMultiIndex.zero 0).value n a x) = 0 by
      simp [jetLocalQuadratic, JetKernel.onsite]]
    rw [zero_add, show (jetLocalQuartic D.shell.p 0).value n a x = 0 by
      simp [jetLocalQuartic, JetKernel.onsite], add_zero, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hv i.1 i.2]
    simp only [jetLocalQuadratic, JetKernel.onsite]
    split_ifs <;> ring

set_option backward.isDefEq.respectTransparency false in
/-- The compensated interaction of an admitted member on the compact
first step is real, so the signed finite restart correction is determined
by its certified history. This uses the exact covariance and exterior
multiplier of the first step (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessSampledCertifiedGridCorrection_eq_of_realizedMember
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] {A : RGAdmissible Ξ}
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
    (MP : CoefficientRgMatchedFlowParameters)
    {β : ℝ} (hβ : β ∈ A.betaRange) {ξ : Ξ} (hξ : ξ ∈ A.parameterRange)
    (v : W) (m : LastModeSampledNormalizationMember (S.exactZero v))
    (hm : LastModeRealizedSampledMemberAt hβ hξ (S.family v) MP S.s.val S.sites m) :
    let D := m.chart
    let V := m.interaction
    let H := m.history
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    witnessSampledCertifiedGridCorrection D V H 0 = JetKernel.zero D.shell.p ∧
    ∀ j, witnessSampledCertifiedGridCorrection D V H (j + 1) =
      JetKernel.localize D.shell.p (infraredScale D.shell (j + 1))
        ⟨fun _ => 0, fun w i => -(R.z (j + 1) : ℂ) *
          linearDispersion D.shell w (jetMomentumBasis i) / (1 + (R.z (j + 1) : ℂ)), 0⟩ := by
  obtain ⟨_, _, _, _, hH, Q, L, packing, hsep, hAnchor, hV, _⟩ := hm
  have hpoints : m.chart.shell.p = movingFirstStepFermiPoints (S.exactZero v).toFast m.param := by
    funext ν
    fin_cases ν
    · exact m.centers_eq.1
    · exact m.centers_eq.2
  have hExt (k : ℝ × ℝ) := (S.exterior_eq v m.param k).trans
    (congrArg (fun w => firstStepFamilyPeriodicExternal w firstParametersProfile.toFun
      (2 * S.constants.scale) k) (S.weights_eq v).symm)
  have hV' := hV.trans (congrArg (fun s => coefficientRgCompensatedInitialInteraction
    (movingFirstStepPhysicalInteraction Q L packing (S.family v) m.param S.sites MP.a MP.c MP.r
      m.chart.shell.p hsep hAnchor).toJetKernel s m.param.val)
    (congrArg Subtype.val (S.s_eq v)).symm)
  obtain ⟨hReal, _⟩ := lastMode_sampledSeedGeometry_of_realizedInteraction Q L packing
    (S.family v) m.param S.sites (S.exactZero v) m.param m.chart m.interaction hpoints
    (S.covariance_eq v m.param) hExt MP.a MP.c MP.r hsep hAnchor hV'
  exact witnessSampledCertifiedGridCorrection_eq_of_tunedHistory m.chart m.interaction m.history
    MP β hH hReal

end TiltedIsing.Impl.Transfer
