-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledStopAlignment
public import TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalMember
public import TiltedIsing.Impl.Dimers.TorusPressureZeroControl
import Mathlib.Tactic

/-! # Joint physical selection and framed sampled readout

The framed premise mirrors the sampled normalization readout with its
physical frame. The finite witness lives on the same compensated member,
causal history, and zero-source partition as the normalization.
-/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Dimers Lozenge Filter Topology
open scoped FirstSourceGaussianBanach

/-- View the canonical law's compact weights in the normalized coordinates
used by the sampled normalization selection. -/
theorem hmsosCanonicalSampledWeights_compact (W : CoefficientRgCompactLiquidWeightSet) :
    IsCompact (pressureWeightCoordinates '' W.weights) := by
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  rw [Set.image_image]
  let coords (z : Fin 3 → ℝ) : ℝ × ℝ × ℝ := (z 0, z 1, z 2)
  have hc : Continuous coords :=
    (continuous_apply 0).prodMk ((continuous_apply 1).prodMk (continuous_apply 2))
  convert W.coordinates_compact.image hc using 1
  rw [Set.image_image]
  rfl

/-- The certificates of a single stopped witness, including the partition
formula at the bulk dispersion and scalar of the same member
(§5.5.2 [`sec:finite-volume-sources`]). -/
@[expose] def HmsosSampledStoppedFrameWitness
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ}
    (hβ : β ∈ D.betaRange) {ξ : Ξ} (hξ : ξ ∈ D.parameterRange)
    {F : DressedDispersionSourceExactZeroFamily}
    (w : NormalizedLiquidWeight) (M : LastModeSampledNormalizationMember F)
    (lo : ℝ) (C : JetFlowConstants) (δ Cr Cu : ℝ)
    {T : RGTorusShape} (hT : T ∈ D.tori) {y : Fin 3 → ℂ} (hy : IsUnitTwist y)
    (S : LastModeMovingCoordinates T y) : Prop :=
  let P := F.physicalSetup M.param
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet M.chart M.history.lambda)
  let Δ := lastMode_sampledBulkScalar M.chart M.interaction M.history C.ρ C.cΓ M.ultravioletScalar
  (⟨S.family, S.member⟩ : Σ G : DressedDispersionSourceFastFamily,
    DressedSourceParameter G.s₀.val G.bStar) = ⟨F.toFast, M.param⟩ ∧
  lo ≤ (T.scale : ℝ) * infraredScale M.chart.shell (S.J + 1) ∧
  (T.scale : ℝ) * infraredScale M.chart.shell (S.J + 1) ≤ 2 * lo ∧
  (∀ j ≤ S.J + 1, ∀ ν, adaptedInfraredCutoff M.chart j (S.q ν) = 1) ∧
  S.scale = (Real.sqrt ((T.scale : ℝ) / R.Z S.J) : ℂ) ∧
  (∀ ν, rgFourierProjection (M.chart.shell.p ν + S.q ν) = S.mode ν ∧
    ‖S.q ν‖ = dist (S.mode ν) (rgFourierProjection (M.chart.shell.p ν))) ∧
  ∃ data : WitnessLastModeZeroSource T y (rgDressedFourierDispersion P) Δ
    (rgBerezin D β hβ ξ hξ T hT w.toLiquidHoneycombWeights y hy.1 (fun _ => 0)) (Cr * δ),
    data.plusZero = rgFourierProjection (M.chart.shell.p 0) ∧
    data.minusZero = rgFourierProjection (M.chart.shell.p 1) ∧
    data.plusMode = S.mode 0 ∧ data.minusMode = S.mode 1 ∧
    let bare (ν : Fin 2) :=
      let L := linearDispersion M.chart.shell ν (S.q ν)
      (T.scale : ℂ) * (L + (localDispersion M.chart.shell ν (S.q ν) - L) / (R.Z S.J : ℂ))
    ∃ up um v : ℂ, ‖up‖ + ‖um‖ + ‖v‖ ≤ Cu * δ ∧
      data.action = (bare 0 + up) • pair 0 0 + (bare 1 + um) • pair 1 1 +
        v • (pair 0 0 * pair 1 1) ∧ LastModeSampledFourierPrefactor data

/-- Framed finite readout at one member and one common size cutoff. -/
@[expose] def HmsosSampledStoppedReadoutWithFrameAt
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ}
    (hβ : β ∈ D.betaRange) {ξ : Ξ} (hξ : ξ ∈ D.parameterRange)
    {F : DressedDispersionSourceExactZeroFamily}
    (w : NormalizedLiquidWeight) (M : LastModeSampledNormalizationMember F)
    (N₀ : ℕ) (lo : ℝ) (C : JetFlowConstants) (δ Cr Cu : ℝ) : Prop :=
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet M.chart M.history.lambda)
  (∀ j, 0 < R.Z j) ∧ (∀ j, |R.z (j + 1)| ≤ 1 / 4) ∧
  ∀ T (hT : T ∈ D.tori), N₀ ≤ T.scale → ∀ y (hy : IsUnitTwist y),
    ∃ S : LastModeMovingCoordinates T y, HmsosSampledStoppedFrameWitness hβ hξ w M lo C δ Cr Cu hT hy S

/-- The uniform framed-readout premise, with the size cutoff before the
parameter, weight, realized member, torus and twist (Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] def HmsosSampledStoppedReadoutsWithFrameFor
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (W : Set NormalizedLiquidWeight) (F : W → DressedDispersionSourceExactZeroFamily)
    (lo : ℝ)
    (Ready : ∀ (β : ℝ), β ∈ D.betaRange → ∀ ξ : Ξ, ξ ∈ D.parameterRange →
      ∀ w : W, LastModeSampledNormalizationMember (F w) → Prop)
    (C : JetFlowConstants) (δ : ℝ → ℝ) (Cr Cu : ℝ) : Prop :=
  ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ D.betaRange), ∃ N₀ : ℕ,
    ∀ ξ (hξ : ξ ∈ D.parameterRange) (w : W) (M : LastModeSampledNormalizationMember (F w)),
      Ready β hβ ξ hξ w M → HmsosSampledStoppedReadoutWithFrameAt hβ hξ w.val M N₀ lo C (δ β) Cr Cu

/-- Apply the framed readout to the realized sampled member on the selected
first-step family. The member is fixed before choosing either the torus
or its twist. Its compensated interaction and tuned history are retained
as part of the realization (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]; Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosSampledStoppedReadoutWithFrame_of_realizedMemberFamily
    [LinearOrder FieldOccurrence]
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (F : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
    (MP : CoefficientRgMatchedFlowParameters)
    {lo : ℝ} {C : JetFlowConstants} {Cr Cu : ℝ}
    (hMember : HmsosRealizedSampledMemberFamily K hK F MP)
    (hFrame : HmsosSampledStoppedReadoutsWithFrameFor ((FH K hK).slice 0) W F.exactZero lo
      (fun _ hβ _ hξ w M =>
        LastModeRealizedSampledMemberAt hβ hξ (F.family w) MP F.s.val F.sites M)
      C (coefficientRgMovingScale MP.Cd MP.cd) Cr Cu) :
    ∀ᶠ β : ℝ in atTop,
    let D := (FH K hK).slice β
    ∀ (hβ : β ∈ D.betaRange), ∃ N₀ : ℕ,
      ∀ ξ (hξ : ξ ∈ D.parameterRange) (w : W),
        ∃ M : LastModeSampledNormalizationMember (F.exactZero w),
          LastModeRealizedSampledMemberAt hβ hξ (F.family w) MP F.s.val F.sites M ∧
          HmsosSampledStoppedReadoutWithFrameAt hβ hξ w.val M N₀ lo C
            (coefficientRgMovingScale MP.Cd MP.cd β) Cr Cu := by
  filter_upwards [hMember, hFrame] with β hMember hFrame
  dsimp only
  intro hβ
  obtain ⟨N₀, hN₀⟩ := hFrame hβ
  refine ⟨N₀, ?_⟩
  intro ξ hξ w
  obtain ⟨M, hM⟩ := hMember hβ ξ hξ w
  exact ⟨M, hM, hN₀ ξ hξ w M hM⟩

/-- The finite frame reads the bulk setup and the initial adapted cutoff
of the realized member on the selected compensated first step
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledStoppedFrame_physicalCutoff_of_realized
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ}
    {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (F : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
    (MP : CoefficientRgMatchedFlowParameters)
    {w : W} {M : LastModeSampledNormalizationMember (F.exactZero w)}
    {lo : ℝ} {C : JetFlowConstants} {δ Cr Cu : ℝ}
    {T : RGTorusShape} {hT : T ∈ D.tori} {y : Fin 3 → ℂ} {hy : IsUnitTwist y}
    {S : LastModeMovingCoordinates T y}
    (hM : LastModeRealizedSampledMemberAt hβ hξ (F.family w) MP F.s.val F.sites M)
    (hFrame : HmsosSampledStoppedFrameWitness hβ hξ w.val M lo C δ Cr Cu hT hy S) :
    sourceFastSetup S.family S.member = (F.exactZero w).physicalSetup M.param ∧
    adaptedInfraredCutoff M.chart 0 =
      physicalDispersionAdaptedCutoff (sourceFastSetup S.family S.member) ∧
    M.chart.shell.dStar.val = F.s.val := by
  obtain ⟨hScale, _, hA, hχ, _⟩ := hM
  have hSetup : sourceFastSetup S.family S.member = (F.exactZero w).physicalSetup M.param :=
    congrArg (fun x : Σ G : DressedDispersionSourceFastFamily,
      DressedSourceParameter G.s₀.val G.bStar => sourceFastSetup x.1 x.2) hFrame.1
  refine ⟨hSetup, ?_, hScale⟩
  rw [hSetup]
  exact lastMode_sampledInitialCutoff_of_physicalChart (F.exactZero w) M.param M.chart
    (hScale.trans (congrArg Subtype.val (F.s_eq w)).symm) hA hχ

/-- The sampled source prefix includes the bare annulus. The common frame
gives both endpoints of the comparison's `stopScale` interval and the
squared rescaling used by the sourced retained-polynomial identity
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem HmsosSampledStoppedFrameWitness.prefixStop
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ}
    {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    {F : DressedDispersionSourceExactZeroFamily}
    {w : NormalizedLiquidWeight} {M : LastModeSampledNormalizationMember F}
    {lo : ℝ} {C : JetFlowConstants} {δ Cr Cu : ℝ}
    {T : RGTorusShape} {hT : T ∈ D.tori} {y : Fin 3 → ℂ} {hy : IsUnitTwist y}
    {S : LastModeMovingCoordinates T y}
    (hFrame : HmsosSampledStoppedFrameWitness hβ hξ w M lo C δ Cr Cu hT hy S)
    {d m : ℕ} (G : HmsosCanonicalSampledSourcePrefix d m) (hJ : G.J = S.J + 1)
    (hZ : ∀ j, 0 <
      (criticalCausalNormalization (criticalCanonicalNormalizationJet M.chart M.history.lambda)).Z j) :
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet M.chart M.history.lambda)
    (R.Z (G.J - 1) : ℂ) ≠ 0 ∧ S.scale ^ 2 = (T.scale : ℂ) / (R.Z (G.J - 1) : ℂ) ∧
      (lo / 2 ≤ (T.scale : ℝ) * infraredScale M.chart.shell (G.J + 1) ∧
        (T.scale : ℝ) * infraredScale M.chart.shell (G.J + 1) ≤ 2 * (lo / 2)) := by
  obtain ⟨_, hlo, hhi, _, hscale, _, _⟩ := hFrame
  obtain ⟨hidx, hlo', hhi'⟩ := hmsosSampledPrefix_stopIndices S M.chart.shell G hJ lo hlo hhi
  intro R
  rw [hidx]
  refine ⟨Complex.ofReal_ne_zero.mpr (hZ S.J).ne', ?_, hlo', hhi'⟩
  rw [hscale, ← Complex.ofReal_pow, Real.sq_sqrt (div_nonneg (by positivity) (hZ S.J).le)]
  push_cast
  rfl

end TiltedIsing.Impl.Transfer
