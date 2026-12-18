-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingF54PlanarKineticChart
public import TiltedIsing.Impl.Transfer.LastModeMovingSampledShellReadout
import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumBulkCorrection
import Mathlib.Tactic

/-! # Replacement of the canonical outgoing chart after kinetic absorption -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Grassmann

private theorem localize_readout_eq_of_scales
    {p : Fin 2 → ℝ × ℝ} (U : JetKernel p) {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    JetKernel.localize p s (U.localReadout s) = JetKernel.localize p t (U.localReadout t) := by
  have hrem := sourceRGRemainder_eq_of_scales U hs ht
  apply JetKernel.ext_value
  funext n a x
  have h := congrArg (fun K : JetKernel p => K.value n a x) hrem
  simp only [sourceRGRemainder, JetKernel.add, JetKernel.smul] at h
  linear_combination -h

private theorem periodizedChart_sub_localCorrection
    {p : Fin 2 → ℝ × ℝ}
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (phase : (n : ℕ) → (Fin (n + 2) → JetLeg) → Fin (n + 1) → AddChar Γ ℂ)
    (hphase : ∀ n α i γ, ‖phase n α i γ‖ = 1)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (P L I : JetKernel p) (hL : L.FiniteAt κ ρ s) (hI : I.FiniteAt κ ρ s)
    (hinput : (P.add I).FiniteAt κ ρ s) (hQ : (P.add (L.smul (-1))).FiniteAt κ ρ s) :
    let chart (K : JetKernel p) (hK : K.FiniteAt κ ρ s) :=
      K.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hK
    chart (P.add I) hinput - chart (P.add (L.smul (-1))) hQ = chart L hL + chart I hI := by
  intro chart
  let Q := P.add (L.smul (-1))
  have he : P.add I = (L.add I).add Q := by
    apply JetKernel.ext_value
    funext n a x
    change P.value n a x + I.value n a x =
      L.value n a x + I.value n a x + (P.value n a x + (-1 : ℂ) * L.value n a x)
    ring
  have hLI := hL.add hI hs.le
  have hLIQ := hLI.add hQ hs.le
  have hsub : (⟨P.add I, hinput⟩ : {K : JetKernel p // K.FiniteAt κ ρ s}) =
      ⟨(L.add I).add Q, hLIQ⟩ := Subtype.ext he
  apply sub_eq_iff_eq_add.mpr
  calc
    chart (P.add I) hinput = chart ((L.add I).add Q) hLIQ :=
      congrArg (fun K => chart K.val K.property) hsub
    _ = chart (L.add I) hLI + chart Q hQ :=
      witnessLastMode_periodizedChart_add _ _ Γ phase hphase κ ρ s hκ hρ hs hLI hQ hLIQ
    _ = _ := congrArg (· + chart Q hQ)
      (witnessLastMode_periodizedChart_add L I Γ phase hphase κ ρ s hκ hρ hs hL hI hLI)

set_option backward.isDefEq.respectTransparency false in
private theorem f54_shift_of_periodizedCorrection
    (D : AdaptedInfraredCutoffData) (j : ℕ)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (W : RenormalizedQuasiparticleInteraction)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ)
    (g : SourceRGNormalizedShells) (K P : JetKernel D.shell.p) (ζ : ℂ)
    (correction : FiniteVolumeJetChart Γ) :
    letI := jetF54SamplingKernel D
    let s := infraredScale D.shell (j + 1)
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let U := (sourceRGGaussianStep D g j K).normalize ζ
    let I := U.trim D.shell (j + 1)
    let L := JetKernel.localize D.shell.p s (U.localReadout s)
    let Q := P.add (L.smul (-1))
    ∀ (hU : U.FiniteAt κ ρ s) (hI : I.FiniteAt κ ρ s)
      (hinput : (P.add I).FiniteAt κ ρ s) (hQ : Q.FiniteAt κ ρ s),
    let phase (n : ℕ) (a : Fin (n + 2) → JetLeg) (i : Fin (n + 1)) :=
      (if (a i.succ).1.val % 2 = 0 then (τ (infraredLabelFlavor (a i.succ).1))⁻¹
        else τ (infraredLabelFlavor (a i.succ).1)).compAddMonoidHom Γ.subtype
    ∀ (hphase : ∀ n α i γ, ‖phase n α i γ‖ = 1),
    let chart (V : JetKernel D.shell.p) (hV : V.FiniteAt κ ρ s) :=
      V.periodizedChart Γ phase hphase κ ρ s hκ.le hρ hs hV
    chart Q hQ = correction →
    let shift := chart (P.add I) hinput - correction - chart U hU
    let active := finiteVolumeAdaptedActiveModes D (j + 1)
      (fun i => finiteVolumeBBFGridMomentum Γ τ (grid i))
    WitnessGridChartBalanced shift ∧
      ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
        (finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ ρ s shift) = 0 := by
  intro s hs U I L Q hU hI hinput hQ phase hphase chart hcorr shift active
  have hL : L.FiniteAt κ ρ s := JetKernel.localize_finiteAt _ _ _ _ _
  have hsum : chart (P.add I) hinput - chart Q hQ = chart L hL + chart I hI :=
    periodizedChart_sub_localCorrection Γ phase hphase κ ρ s hκ.le hρ hs P L I hL hI hinput hQ
  have hsEq : shift = chart L hL + chart I hI - chart U hU :=
    congrArg (· - chart U hU) (hcorr ▸ hsum)
  rw [hsEq]
  exact lastMode_sampledShell_shift_on_outgoingGrid_of_finiteOutput Γ D j W τ hτ grid
    g K ζ κ ρ hκ hρ hU hI

set_option backward.isDefEq.respectTransparency false in
private theorem causalCorrection_periodized_of_outputReadout
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (j : ℕ)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) :
    let D := M.infrared
    let Dh := criticalHalfCutoff D
    let H := M.bulk.flow.history
    let full := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false
    let reference := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) true
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let g := criticalCausalShells Dh full R.z R.Z false
    let V := M.bulk.initialInteraction
    let prescribed := sourceCriticalPrescribedHistory H (fun k => 1 + (R.z (k + 1) : ℂ))
    let s := infraredScale D.shell (j + 1)
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    ∀ U : JetKernel D.shell.p,
    SourceCriticalForwardStep (sourceSampledCausalCriticalBeta D V) H →
    M.bulk.referenceNormalization = R.Z →
    V.PhysicalReal → SourceCriticalHistoryReal H →
    (coefficientRgSampledIntegratedKernel D g (criticalOuterHistory prescribed) V (j + 1)).localReadout (infraredScale Dh.shell (j + 1)) =
        U.localReadout (infraredScale Dh.shell (j + 1)) →
    let phase (n : ℕ) (a : Fin (n + 2) → JetLeg) (i : Fin (n + 1)) :=
      (if (a i.succ).1.val % 2 = 0 then (τ (infraredLabelFlavor (a i.succ).1))⁻¹
        else τ (infraredLabelFlavor (a i.succ).1)).compAddMonoidHom Γ.subtype
    ∀ (hphase : ∀ n α i γ, ‖phase n α i γ‖ = 1),
    let chart (K : JetKernel D.shell.p) (hK : K.FiniteAt κ ρ s) :=
      K.periodizedChart Γ phase hphase κ ρ s hκ.le hρ hs hK
    let correction := witnessGridChartAlternating Γ τ hτ κ ρ s hρ hs
      (lastMode_causalLinearCorrectionChart Γ τ D.shell κ ρ s
        (M.torusHistory.z (j + 1) / (1 + M.torusHistory.z (j + 1))))
    let P := JetKernel.localize D.shell.p s ((criticalOuterHistory prescribed).localCoefficients (j + 1))
    let L := JetKernel.localize D.shell.p s (U.localReadout s)
    let Q := P.add (L.smul (-1))
    ∃ hQ : Q.FiniteAt κ ρ s, chart Q hQ = correction := by
  intro D Dh H full reference R g V prescribed s hs U hstep hZ hV hH hreadout
    phase hphase chart correction P L Q
  let t := infraredScale Dh.shell (j + 1)
  let raw := coefficientRgSampledIntegratedKernel D g (criticalOuterHistory prescribed) V (j + 1)
  let X := JetKernel.localize Dh.shell.p t (prescribed.localCoefficients (j + 1))
  let Y := JetKernel.localize Dh.shell.p t (raw.localReadout t)
  let B := X.add (Y.smul (-1))
  obtain ⟨hf, he⟩ : ∃ hf : B.FiniteAt κ ρ s, chart B hf = correction :=
    M.localCorrection_periodized_eq_of_causalStep j Γ τ hτ κ ρ s hκ.le hρ hs hstep hZ hV hH hphase
  have hP : P = X := criticalOuterHistory_localize D prescribed (j + 1)
  have hL : L = Y :=
    (localize_readout_eq_of_scales U hs.ne' (div_pos Dh.shell.dStar.property (by positivity)).ne').trans
      (congrArg (JetKernel.localize D.shell.p t) hreadout.symm)
  have hQB : Q = B :=
    congrArg₂ (fun K J : JetKernel D.shell.p => K.add (J.smul (-1))) hP hL
  refine ⟨hQB.symm ▸ hf, ?_⟩
  have hsub : (⟨Q, hQB.symm ▸ hf⟩ : {K : JetKernel D.shell.p // K.FiniteAt κ ρ s}) =
      ⟨B, hf⟩ := Subtype.ext hQB
  exact (congrArg (fun K => chart K.val K.property) hsub).trans he

set_option backward.isDefEq.respectTransparency false in
/-- On the outgoing grid, the bounded input with the causal kinetic
correction removed represents the normalized output of the preceding shell.
The planar comparison uses the local readout of the raw causal output (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMatchedDispersion.f54CausalShift_of_outputReadout
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (j : ℕ)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (W : RenormalizedQuasiparticleInteraction)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) :
    let D := M.infrared
    let Dh := criticalHalfCutoff D
    let H := M.bulk.flow.history
    let full := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false
    let reference := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) true
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let g := criticalCausalShells Dh full R.z R.Z false
    let V := M.bulk.initialInteraction
    let prescribed := sourceCriticalPrescribedHistory H (fun k => 1 + (R.z (k + 1) : ℂ))
    let A := criticalOuterHistory prescribed
    letI := jetF54SamplingKernel D
    let G := sourceRGIntegration D g
    let U := G.flowOutput D.shell A V j
    let I := G.irrelevantFlow D.shell A V (j + 1)
    let input := G.flowInput D.shell A V (j + 1)
    let s := infraredScale D.shell (j + 1)
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    SourceCriticalForwardStep (sourceSampledCausalCriticalBeta D V) H →
    M.bulk.referenceNormalization = R.Z →
    V.PhysicalReal → SourceCriticalHistoryReal H →
    (coefficientRgSampledIntegratedKernel D g (criticalOuterHistory prescribed) V (j + 1)).localReadout (infraredScale Dh.shell (j + 1)) =
        U.localReadout (infraredScale Dh.shell (j + 1)) →
    ∀ (hU : U.FiniteAt κ ρ s) (hI : I.FiniteAt κ ρ s) (hinput : input.FiniteAt κ ρ s),
    let phase (n : ℕ) (a : Fin (n + 2) → JetLeg) (i : Fin (n + 1)) :=
      (if (a i.succ).1.val % 2 = 0 then (τ (infraredLabelFlavor (a i.succ).1))⁻¹
        else τ (infraredLabelFlavor (a i.succ).1)).compAddMonoidHom Γ.subtype
    ∀ (hphase : ∀ n α i γ, ‖phase n α i γ‖ = 1),
    let chart (K : JetKernel D.shell.p) (hK : K.FiniteAt κ ρ s) :=
      K.periodizedChart Γ phase hphase κ ρ s hκ.le hρ hs hK
    let correction := witnessGridChartAlternating Γ τ hτ κ ρ s hρ hs
      (lastMode_causalLinearCorrectionChart Γ τ D.shell κ ρ s
        (M.torusHistory.z (j + 1) / (1 + M.torusHistory.z (j + 1))))
    let shift := chart input hinput - correction - chart U hU
    let active := finiteVolumeAdaptedActiveModes D (j + 1)
      (fun i => finiteVolumeBBFGridMomentum Γ τ (grid i))
    WitnessGridChartBalanced shift ∧
      ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
        (finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ ρ s shift) = 0 := by
  intro D Dh H full reference R g V prescribed A G U I input s hs hstep hZ hV hH hreadout
    hU hI hinput phase hphase chart correction shift active
  letI := jetF54SamplingKernel D
  let P := JetKernel.localize D.shell.p s (A.localCoefficients (j + 1))
  obtain ⟨hQ, hcorr⟩ := causalCorrection_periodized_of_outputReadout M j Γ τ hτ κ ρ hκ hρ U
    hstep hZ hV hH hreadout hphase
  exact f54_shift_of_periodizedCorrection D j Γ W τ hτ grid κ ρ hκ hρ
    g (G.flowInput D.shell A V j) P (A.normalization j) correction
    hU hI hinput hQ hphase hcorr

end TiltedIsing.Impl.Transfer
