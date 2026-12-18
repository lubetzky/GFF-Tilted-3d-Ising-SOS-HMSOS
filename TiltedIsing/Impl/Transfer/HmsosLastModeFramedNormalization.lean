-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosLastModeTupleZeroSource
public import TiltedIsing.Impl.Transfer.HmsosCanonicalLawTwistedAlgebra
import TiltedIsing.Impl.RG.BulkFirstStepRates
import TiltedIsing.Impl.RG.HmsosRgShapeCollection
import TiltedIsing.Impl.Transfer.InteractingWitnessFourCharacter
import all TiltedIsing.Impl.Transfer.HmsosCanonicalLawTwistedAlgebra

/-! # Canonical normalization on the certified sampled frame -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge Filter
open scoped Topology

/-- The physical preflight supplies the framed stop and both canonical
partition bounds with a common size cutoff. The scale for the bounds is
computed from the same sampled member and scalar as the partition identity
in the framed stop (Proposition 5.37 [`prop:last-mode-source-formula`]; Lemma 5.38 [`lem:deleted-determinant-comparison`]; eq. (5.51) [`eq:canonical-normalization-bound`]). -/
theorem hmsosSampledFramedNormalization_of_preflight
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
    (extExponent extBound : ℝ) (hExtBound : 0 < extBound)
    (B : LastModeSampledFrameCalculus ((FH K hK).slice 0).shapeConstant)
    (MP : CoefficientRgMatchedFlowParameters)
    (S : HmsosSampledNormalizationFirstStep W
      (hmsosSampledNormalizationFrameCutoffCap hexistence hparity K hK W hW
        MP.c extExponent extBound hExtBound B).val extExponent extBound) :
    let G := hmsosSampledNormalizationFrameGuards hexistence hparity K hK W hW
      MP.c extExponent extBound hExtBound B S
    G.flow.κ ≤ G.spatialCap.val → B.Supports S.exactZero S.s →
    4 * B.degreeCeiling.val * Real.sqrt S.s.val ≤ MP.c.val → MP.cd < G.trimRate.val →
    ∃ Cr Cu cl cu : ℝ, 0 ≤ Cr ∧ 0 ≤ Cu ∧ 0 < cl ∧ 0 < cu ∧
      ∀ᶠ β : ℝ in atTop, ∀ hb : β ∈ ((FH K hK).slice β).betaRange, ∃ N : ℕ,
        ∀ ξ (hξ : ξ ∈ (FH K hK).parameterRange) (v : W)
          (m : LastModeSampledNormalizationMember (S.exactZero v)),
          LastModeRealizedSampledMemberAt hb hξ (S.family v) MP S.s.val S.sites m →
          let hξβ := coefficientRgMemSliceParameterRange (FH K hK) hξ β
          let δ := coefficientRgMovingScale MP.Cd MP.cd β
          let D := rgDressedFourierDispersion ((S.exactZero v).physicalSetup m.param)
          let Δ := lastMode_sampledBulkScalar m.chart m.interaction m.history
            B.flow.ρ B.flow.cΓ m.ultravioletScalar
          LastModeSampledStoppedReadoutWithFrameAt hb hξβ v.val m N B.lo B.flow δ Cr Cu ∧
          ∀ T (hT : T ∈ ((FH K hK).slice β).tori), N ≤ (T.scale : ℕ) →
            let M := hmsosCanonicalSourceNormalization T D Δ
            let Z := ∑' σ : RGTorusPerfectEdgeMatching T,
              interactingWitnessCanonicalWeight (((FH K hK).slice β).torusCoefficient β ξ T hT)
                v.val.toLiquidHoneycombWeights σ
            cl * M ≤ Z ∧ Z ≤ cu * M := by
  intro G hκ hShells hSize hRate
  let A := (FH K hK).slice 0
  let Ready (β : ℝ) (hb : β ∈ A.betaRange) (ξ : ℝ × ℝ) (hx : ξ ∈ A.parameterRange)
      (v : W) (m : LastModeSampledNormalizationMember (S.exactZero v)) :=
    LastModeRealizedSampledMemberAt hb hx (S.family v) MP S.s.val S.sites m
  obtain ⟨Cr, Cu, hCr, hCu, hframe⟩ :=
    hmsosSampledPhysicalReadoutsWithFrameFor_of_preflight hexistence hparity K hK W hW
      MP.c extExponent extBound hExtBound B S MP rfl hκ hShells hSize hRate
  have hrec (T : RGTorusShape) (hT : T ∈ A.tori) (v : W) :
      RgFourCharacterReconstruction T v.val.toLiquidHoneycombWeights := by
    let p := hmsosRgShapePeriods T hT
    exact rgFourCharacterReconstruction_of_diagonal hparity p.1 p.2.1 p.2.2
      (hmsosRgShapePeriods_lattice T hT) v.val.toLiquidHoneycombWeights
  obtain ⟨cl, cu, hcl, hcu, hnorm⟩ := lastMode_canonicalNormalization_of_sampledStoppedReadoutsFor
    A W hW S.exactZero S.s.val B.lo S.s.property B.lo_pos
    (fun v => (congrArg Subtype.val (S.s_eq v)).ge) S.chart_eq Ready B.flow
    (coefficientRgMovingScale MP.Cd MP.cd) (firstBulkRate_tendsto_zero MP.Cd MP.cd MP.cd_pos)
    hrec Cr Cu hframe.toReadoutsFor
  refine ⟨Cr, Cu, cl, cu, hCr, hCu, hcl, hcu, ?_⟩
  filter_upwards [hframe, hnorm] with β hframe hnorm hb
  obtain ⟨Nf, hf⟩ := hframe hb
  obtain ⟨Nz, hz⟩ := hnorm hb
  refine ⟨max Nf Nz, fun ξ hξ v m hm => ?_⟩
  refine ⟨?_, fun T hT hN => hz ξ hξ v m hm T hT ((le_max_right Nf Nz).trans hN)⟩
  obtain ⟨hZ, hratio, hstop⟩ := hf ξ hξ v m hm
  exact ⟨hZ, hratio, fun T hT hN => hstop T hT ((le_max_left Nf Nz).trans hN)⟩

/-- At the certified tuple every eligible output admits a sampled
member with the displayed symbol, a framed zero-source partition identity,
and both canonical partition bounds at that member's normalization.
These share a cutoff chosen before the output and the twist
(Proposition 5.37 [`prop:last-mode-source-formula`]; eq. (5.51) [`eq:canonical-normalization-bound`]; Proposition 5.42 [`prop:interacting-central-sector`]). -/
theorem hmsosLastModeFramedNormalization_of_tupleCertificate
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (Q : Set OpenDensitySimplex)
    (MP : CoefficientRgMatchedFlowParameters) (C₀ c₀ C₁ : ℝ)
    (hcert : HmsosLastModeTupleCertificate K hK Q MP C₀ c₀ C₁) :
    ∃ (W : Set NormalizedLiquidWeight) (extExponent extBound : ℝ) (hExtBound : 0 < extBound)
      (hW : IsCompact W) (B : LastModeSampledFrameCalculus ((FH K hK).slice 0).shapeConstant)
      (S : HmsosSampledNormalizationFirstStep W
        (hmsosSampledNormalizationFrameCutoffCap hexistence hparity K hK W hW
          MP.c extExponent extBound hExtBound B).val extExponent extBound)
      (Cr Cu cl cu : ℝ),
      MP.s₀ = S.s ∧ MP.bStar = S.b.val ∧ 0 ≤ Cr ∧ 0 ≤ Cu ∧ 0 < cl ∧ 0 < cu ∧
      ∀ᶠ β : ℝ in atTop, ∀ hb : β ∈ ((FH K hK).slice β).betaRange, ∃ N : ℕ,
        ∀ ξ (hξ : ξ ∈ (FH K hK).parameterRange) (ρ : OpenDensitySimplex), ρ ∈ Q →
        ∀ (w : LiquidHoneycombWeights) (P : PhysicalDispersionSetup),
          let hξβ := coefficientRgMemSliceParameterRange (FH K hK) hξ β
          CoefficientRgTunedOutput ((FH K hK).slice β) β hb ξ hξβ
            MP ρ (max C₀ MP.Cd) (min c₀ MP.cd) C₁ w P →
          ∃ (v : W) (m : LastModeSampledNormalizationMember (S.exactZero v)),
            v.val.toLiquidHoneycombWeights = w ∧
            LastModeRealizedSampledMemberAt hb hξ (S.family v) MP S.s.val S.sites m ∧
            (∀ k ∈ momentumSquare, physicalDressedDispersion P k =
              physicalDressedDispersion ((S.exactZero v).physicalSetup m.param) k) ∧
            let D := rgDressedFourierDispersion ((S.exactZero v).physicalSetup m.param)
            let Δ := lastMode_sampledBulkScalar m.chart m.interaction m.history
              B.flow.ρ B.flow.cΓ m.ultravioletScalar
            LastModeSampledStoppedReadoutWithFrameAt hb hξβ v.val m N B.lo B.flow
              (coefficientRgMovingScale MP.Cd MP.cd β) Cr Cu ∧
            ∀ T (hT : T ∈ ((FH K hK).slice β).tori), N ≤ (T.scale : ℕ) →
              let M := hmsosCanonicalSourceNormalization T D Δ
              let Z := ∑' σ : RGTorusPerfectEdgeMatching T,
                interactingWitnessCanonicalWeight (((FH K hK).slice β).torusCoefficient β ξ T hT) w σ
              cl * M ≤ Z ∧ Z ≤ cu * M := by
  obtain ⟨W, hW, extExponent, extBound, hExtBound, B, S, hs, hbStar, hRate, hκ, hShells,
    hSize, hcover⟩ := hcert hexistence hparity
  have hSize' : 4 * B.degreeCeiling.val * Real.sqrt S.s.val ≤ MP.c.val := by
    rw [← hs]
    exact hSize
  obtain ⟨Cr, Cu, cl, cu, hCr, hCu, hcl, hcu, hframe⟩ :=
    hmsosSampledFramedNormalization_of_preflight hexistence hparity K hK W hW
      extExponent extBound hExtBound B MP S hκ hShells hSize' hRate
  refine ⟨W, extExponent, extBound, hExtBound, hW, B, S, Cr, Cu, cl, cu,
    hs, hbStar, hCr, hCu, hcl, hcu, ?_⟩
  filter_upwards [hcover, hframe] with β hcover hframe hb
  obtain ⟨N, hN⟩ := hframe hb
  refine ⟨N, ?_⟩
  intro ξ hξ ρ hρ w P hξβ ht
  obtain ⟨v, hw, m, hm, hD⟩ := hcover hb ξ hξ ρ hρ w P ht
  obtain ⟨hread, hnorm⟩ := hN ξ hξ v m hm
  refine ⟨v, m, hw, hm, hD, hread, fun T hT hsize => ?_⟩
  rw [← hw]
  exact hnorm T hT hsize

end TiltedIsing.Impl.Transfer
