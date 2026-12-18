-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTheoremConditional

/-! # Interface sorting and physical GFF transfer helpers

The physical-transfer proof step is the proof of Theorem 6.3 [`thm:interface-gff-complete`]. This file records two
pieces directly supported by the current interface APIs: the sorting and
no-bubble conclusions extracted from the joint decoder, and the application
of the generic physical-height transfer to an actual common-root coupling.
The displacement-tail estimates that produce the hypotheses remain an
upstream source input. -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge

/-- The conclusion of the proof of Theorem 6.3 [`thm:interface-gff-complete`] (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]: sorting
identities and absence of bubbles), on the joint-limit carrier, for the decoder of the proof of Theorem 6.3 [`thm:interface-gff-complete`]: a
measurable decoder which, under the horizontal-face-conditioned law, (i) outputs a history with all
three sorting identities with the domain of the Tetris maps, the rooting `φ(0) = 0` and both spin
phases reaching their respective infinite vertical ends (the bubble-free condition), (ii) decodes the
reference of the base tiling (`InterfaceDecoderReferenceSurface`), and (iii) agrees with the actual
finite-volume construction (`InterfaceDecoderFiniteVolumeAgreement P Q decode`, `P` the actual joint
law `interfaceJointLawFamily`, `Q` the rooted physical law).  Clauses (ii) and (iii) are what exclude
the constant flat-interface decoder, which satisfies (i) alone. -/
def InterfaceSortingAndNoBubbleStatement
    (P : ℕ+ → ProbabilityMeasure InterfaceJointLimitConfiguration)
    (Q : ℕ+ → Measure InterfacePhysicalHistory)
    (μJ : ProbabilityMeasure InterfaceJointLimitConfiguration) : Prop :=
  ∃ decode : InterfaceJointLimitConfiguration → InterfacePhysicalHistory,
    Measurable decode ∧
      (∀ᵐ config ∂(ProbabilityTheory.cond (μJ : Measure InterfaceJointLimitConfiguration)
          interfaceJointHorizontalFace),
        InterfacePhysicalHistorySourceValid (decode config) ∧
          InterfacePhysicalHistoryRooted (decode config) ∧
          InterfaceTwoPhaseInfiniteEnds (decode config).interface) ∧
      InterfaceDecoderReferenceSurface μJ decode ∧
      InterfaceDecoderFiniteVolumeAgreement P Q decode

/-- The sorting identities and no-bubble event are the corresponding fields of the decoded
joint-history statement. The decoder's almost-sure assertion is already simultaneous over its whole
infinite carrier. -/
theorem interfaceSortingIdentities_from_jointDecoder
    (P : ℕ+ → ProbabilityMeasure InterfaceJointLimitConfiguration)
    (Q : ℕ+ → Measure InterfacePhysicalHistory)
    (μJ : ProbabilityMeasure InterfaceJointLimitConfiguration)
    (hdecode : InterfaceJointPhysicalDecoderContent P Q μJ) :
    InterfaceSortingAndNoBubbleStatement P Q μJ := by
  rcases hdecode with ⟨decode, hmeasurable, hvalid, _hlocal, _hcov, href, hfv⟩
  exact ⟨decode, hmeasurable, hvalid, href, hfv⟩

/-- The first and second physical displacements in a decoded history,
`R₁=H−φ` and `R₂=S−H`, from Lemma 6.13 [`lem:lower-displacement-tails`], §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. -/
noncomputable def interfacePhysicalDisplacementOne (h : InterfacePhysicalHistory)
    (z : ℤ × ℤ) : ℤ :=
  interfacePhysicalHistoryHeight 1 h z - interfacePhysicalHistoryHeight 2 h z

/-- The second physical displacement `R₂=S−H`. -/
noncomputable def interfacePhysicalDisplacementTwo (h : InterfacePhysicalHistory)
    (z : ℤ × ℤ) : ℤ :=
  interfacePhysicalHistoryHeight 0 h z - interfacePhysicalHistoryHeight 1 h z

/-- The exact correction identity used in the proof of Theorem 6.3 [`thm:interface-gff-complete`]:
`S−φ=R₁+R₂` pointwise. -/
theorem interfacePhysicalHistory_height_correction
    (h : InterfacePhysicalHistory) :
    (fun z => interfacePhysicalHistoryHeight 0 h z -
        interfacePhysicalHistoryHeight 2 h z) =
      (fun z => interfacePhysicalDisplacementOne h z +
        interfacePhysicalDisplacementTwo h z) := by
  funext z
  simp [interfacePhysicalDisplacementOne, interfacePhysicalDisplacementTwo,
    interfacePhysicalHistoryHeight]

/-- Apply the generic physical-height transfer to the actual diagonal law,
Palm reference law, reference slopes, and common-root coupling. Its output is
the source the proof of Theorem 6.3 [`thm:interface-gff-complete`] common-lift GFF with amplitude
`σ_d/ρ₃` and map `L_d A⁻¹` (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfaceGffTransfer_commonRoot
    (hTransfer : InterfacePhysicalHeightTransferStatement)
    (L : StationaryErgodicLozengeLaw)
    (hMix : HmsosMixingLozengeLaw L)
    (hHeightMoment : HmsosDiagonalHeightSecondMoment L)
    (μd μφ : ProbabilityMeasure (ℤ × ℤ → ℤ))
    (hμd : (μd : Measure (ℤ × ℤ → ℤ)) = L.measure.map matchingHeight)
    (hμφ : (μφ : Measure (ℤ × ℤ → ℤ)) =
      (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight)
    (hSlopes : ∀ i : Fin 2,
      Integrable (fun φ =>
        ((φ (physicalSlopeBaseStep i) - φ 0 : ℤ) : ℝ))
          (μφ : Measure (ℤ × ℤ → ℤ)) ∧
      (∫ φ, ((φ (physicalSlopeBaseStep i) - φ 0 : ℤ) : ℝ)
        ∂(μφ : Measure (ℤ × ℤ → ℤ))) =
          -lozengeOrientationDensity L i.castSucc /
            lozengeOrientationDensity L 2)
    (σd : ℝ)
    (Ld A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2))
    (hA : HmsosPhysicalCoordinateMap L A)
    (hDiagonalGff : HmsosHasLocalSobolevGffLimit μd σd Ld 1)
    (Q : ProbabilityMeasure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ)))
    (hQfst : (Q : Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))).map Prod.fst =
      (μφ : Measure (ℤ × ℤ → ℤ)))
    (hDisplacement : HmsosStationaryErgodicDisplacement
      ((Q : Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))).map
        hmsosTransferDisplacement))
    (hSecondMoment : Integrable
      (fun p => ((hmsosTransferDisplacement p 0 : ℤ) : ℝ) ^ 2)
      (Q : Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ)))) :
    HmsosHasLocalSobolevGffLimit (Q.map Prod.snd)
      (σd / lozengeOrientationDensity L 2) (A.symm.trans Ld) 2 := by
  exact (hTransfer L hMix hHeightMoment μd μφ hμd hμφ hSlopes
    σd Ld A hA hDiagonalGff).2 Q hQfst hDisplacement hSecondMoment

/-! ## Statements

`interfaceSortingIdentities_from_jointDecoder` extracts the almost-sure
identities and phase paths from the exact `InterfaceJointPhysicalDecoderContent`.
`interfacePhysicalHistory_height_correction` proves the algebraic
reconstruction identity `S−φ=R₁+R₂`.
`interfaceGffTransfer_commonRoot` is the exact common-lift branch of
`HmsosPhysicalHeightTransferStatement`; its inputs are the diagonal GFF,
height moment, Palm slopes, coordinate map, and common-root coupling specified
in the source step. It does not supply the missing displacement-tail input. -/

end TiltedIsing.Impl.Transfer
