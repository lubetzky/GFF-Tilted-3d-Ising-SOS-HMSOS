-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WitnessMovingNormCanonical
public import TiltedIsing.Impl.RG.WitnessMovingProducerFramed
import TiltedIsing.Impl.Transfer.LastModeF54SampledFramedStop
import TiltedIsing.Impl.RG.BulkFirstStepRates
import Mathlib.Tactic

/-! # The canonical normalization bound on the diagonal slices from the diagonal seed (producer route)

`hmsosSampledFramedNormalization_of_preflight`
(`TiltedIsing/Impl/Transfer/HmsosLastModeFramedNormalization.lean`) concludes, for the HMSOS slice,
the framed stopped readouts and both canonical partition bounds at the realized sampled members of
the selected first step. The theorem below is the same conclusion slice by slice, from the diagonal
seed `Packet6MovingMarkedSeedOn` (the hypothesis already used for the member numerator
`packet6MovingMemberNumeratorOn_of_framedSeedOn`): the same members, the same frame `B`, the same
bulk scalar. The partition bounds hold on the tori of the slice satisfying `Tgood`, for which the
four-character reconstruction is supplied by `hrec`.
-/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped Classical BigOperators ENNReal TiltedIsing.Impl.RG.FirstSourceGaussianBanach

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- Diagonal framed stopped readouts from the diagonal seed, then the canonical partition bounds
at the same members: `cl, cu` precede `beta`; the size cutoff `N` follows `beta` and precedes the
slope, weight, member and torus. -/
theorem packet6MovingCanonicalNormalizationOn_of_framedSeedOn
    (sl : ℝ → RGAdmissible (ℝ × ℝ)) (H : ℝ) (hH : 0 < H)
    (hDle : ∀ β, β ∈ (sl β).betaRange → (sl β).shapeConstant ≤ H)
    (hshape : ∀ β, β ∈ (sl β).betaRange → ∀ T ∈ (sl β).tori, rgTorusShapeNorm T ≤ H)
    (Tgood : RGTorusShape → Prop)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
    (F : W → DressedDispersionSourceExactZeroFamily) (s : {x : ℝ // 0 < x})
    (hscale : ∀ w, (F w).s₀.val = s.val)
    (hchart : ∀ w, (F w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights)
    (hrec : ∀ β, β ∈ (sl β).betaRange → ∀ T ∈ (sl β).tori, Tgood T → ∀ w : W,
      RgFourCharacterReconstruction T w.val.toLiquidHoneycombWeights)
    (B : LastModeSampledFrameCalculus H) (hFrame : B.Supports F s)
    (cut : W → TorusFirstStepCutoff)
    (MP : CoefficientRgMatchedFlowParameters) (uvRate amplitude Cuv : ℝ)
    (hRate : 0 < uvRate) (hAmp : 0 ≤ amplitude) (hCuv : 0 ≤ Cuv)
    (Ready : ∀ (β : ℝ), β ∈ (sl β).betaRange → ∀ ξ : ℝ × ℝ, ξ ∈ (sl β).parameterRange →
      ∀ w : W, LastModeSampledNormalizationMember (F w) → Prop)
    (hmember : Packet6MovingMarkedSeedOn sl H W F s cut B MP uvRate amplitude Cuv Ready) :
    ∃ cl cu : ℝ, 0 < cl ∧ 0 < cu ∧ ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (sl β).betaRange), ∃ N : ℕ,
      ∀ ξ (hξ : ξ ∈ (sl β).parameterRange) (w : W) (M : LastModeSampledNormalizationMember (F w)),
        Ready β hβ ξ hξ w M →
        let Dk := rgDressedFourierDispersion ((F w).physicalSetup M.param)
        let Δ := lastMode_sampledBulkScalar M.chart M.interaction M.history
          B.flow.ρ B.flow.cΓ M.ultravioletScalar
        ∀ (T : RGTorusShape) (hT : T ∈ (sl β).tori), Tgood T → N ≤ (T.scale : ℕ) →
          let Z := ∑' P : RGTorusPerfectEdgeMatching T,
            interactingWitnessCanonicalWeight ((sl β).torusCoefficient β ξ T hT)
              w.val.toLiquidHoneycombWeights P
          let bulk := rgDeletedDeterminantNormalization T Dk Δ
          cl * bulk ≤ Z ∧ Z ≤ cu * bulk := by
  have hlo := B.lo_pos
  have hStop := lastMode_sampledCompactStopAt_of_forwardBound W hW F s hscale hchart
    H B.lo hH hlo (fun w M hs hχ => (hFrame w M hs hχ).1)
  have hseed : ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (sl β).betaRange), ∃ N : ℕ,
      ∀ ξ (hξ : ξ ∈ (sl β).parameterRange) (w : W) (M : LastModeSampledNormalizationMember (F w)),
      Ready β hβ ξ hξ w M →
      let D := M.chart
      let P := (F w).physicalSetup M.param
      ∃ cut : TorusFirstStepCutoff, D.shell.dStar.val = s.val ∧ D.shell.chi = honeycombShellCutoff ∧
      adaptedInfraredCutoff D 0 = physicalDispersionAdaptedCutoff P ∧
      cut.cutoff.weights = w.val.toLiquidHoneycombWeights ∧
      P.mu = kasteleynSymbol cut.cutoff.weights ∧
      (∀ k, physicalDispersionCutoff P k ≠ 0 →
        firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun
          (2 * cut.cutoff.d.val) k = 1) ∧
      M.interaction.PhysicalReal ∧
      (∃ RQI : RenormalizedQuasiparticleInteraction,
        RQI.fermiPoint = D.shell.p ∧
        (∀ q, momentumNorm (D.A q) ≤ 2 * infraredScale D.shell 0 → momentumNorm q ≤ RQI.radius) ∧
        RQI.radius ≤ jetEnlargedSamplingRadius D 0) ∧
      LastModeSampledTunedHistory M MP β ∧
      ∀ T (hT : T ∈ (sl β).tori), N ≤ T.scale → ∀ y, IsUnitTwist y →
        ∀ S : LastModeMovingCoordinates T y,
          (⟨S.family, S.member⟩ : Σ G : DressedDispersionSourceFastFamily,
            DressedSourceParameter G.s₀.val G.bStar) = ⟨(F w).toFast, M.param⟩ →
          LastModeSampledUltravioletReadout hT β ξ S cut M MP B.flow B.vacuum uvRate amplitude Cuv := by
    filter_upwards [hmember] with β hmem hβ
    obtain ⟨N, hN⟩ := hmem hβ
    exact ⟨N, fun ξ hξ w M hReady => ⟨cut w, hN ξ hξ w M hReady⟩⟩
  obtain ⟨Cr, Cu, hCr, hCu, hread⟩ :=
    packet6_sampledStoppedReadoutsWithFrameOn_of_shells_and_memberCutoffAndUltraviolet sl H hH hshape
      W F s B.lo B.inverseBound B.planarGram B.ratioCap B.flow B.vacuum hlo B.inverseBound_ge_one
      B.planarGram_pos B.ratioCap_pos B.flowCalculus B.vacuumCalculus B.spatial_eq B.degree_le
      B.gram_eq hStop (fun w M hs hχ => (hFrame w M hs hχ).2) MP uvRate amplitude Cuv hRate hAmp
      hCuv Ready hseed
  obtain ⟨cl, cu, hcl, hcu, hnorm⟩ := packet6_canonicalNormalizationOn_of_stoppedReadoutsWithFrame
    sl H hH hDle hshape Tgood W hW F s.val B.lo s.property hlo (fun w => (hscale w).ge) hchart
    Ready B.flow (coefficientRgMovingScale MP.Cd MP.cd)
    (firstBulkRate_tendsto_zero MP.Cd MP.cd MP.cd_pos) hrec Cr Cu hread
  exact ⟨cl, cu, hcl, hcu, hnorm⟩

end

end TiltedIsing.Impl.RG.Weak51

