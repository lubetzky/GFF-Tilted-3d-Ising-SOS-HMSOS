-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCoefficientRgWitness
import TiltedIsing.Impl.Lozenge.GeometryPeriodicProposition

/-! # From the six-class sector probability to reconstruction tails

The reconstruction event specifies the origin of its
witness, and each such witness occurs in the full six-class family.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open Filter MeasureTheory
open scoped Classical
noncomputable section

private theorem reconstructionWitness_mem_patterns
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (hD : PeriodicSupportConnected D)
    (β : ℝ) (hβ : 0 < β) (hR : 2 ≤ historyRadius β) :
    periodicFootprintWitness (physicalHmsosMatchingReference M) D
        (historyLength β) (historyRadius β) hR ∈ canonicalCompletionPatterns M.1 := by
  let φ := physicalHmsosMatchingReference M
  let P := periodicFootprintPattern φ D
  let pieces := periodicFootprintPiece φ (periodicFootprintNeighborhood n Θ₁ Θ₂ D)
  let W := periodicFootprintWitness φ D (historyLength β) (historyRadius β) hR
  have hW : (W : Set _) =
      periodicStackEnlargement n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin) P pieces
        (historyLength β) (historyRadius β) := Set.Finite.coe_toFinset _
  have hP : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin := by
    rw [periodicFootprintPattern_coe]
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨surfacePlaquetteEdge φ.spin q, ⟨q, rfl⟩, rfl⟩
  have hsub : W ⊆ canonicalMatchingTiles M.1 := by
    intro q hq
    rw [← physicalHmsosMatchingReference_descend M]
    apply referenceTiles_subset_canonicalMatching φ
    exact periodicStackEnlargement_subset_tiling n Θ₁ Θ₂ _ P pieces _ _ hP
      (hW ▸ (Finset.mem_coe.mpr hq : q ∈ (W : Set _)))
  have hconn := periodicStackEnlargement_connected_of_eq n Θ₁ Θ₂
    (surfacePlaquetteImage φ.spin) (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2
    P W pieces (show 0 < historyLength β by unfold historyLength; positivity) hR
    (fun i J h => (periodicFootprintPiece_rows φ _ i J h).1)
    rfl (periodicFootprintPattern_connected φ D hD) hW
  unfold canonicalCompletionPatterns
  simpa only [Finset.mem_filter, Finset.mem_powerset] using And.intro hsub hconn

/-- The physical bad-reconstruction event is bounded by the actual marked
RG sector event under the same complete-fiber Gibbs law. -/
theorem hmsosPhysicalReconstructionWitnessProbability_le_coefficientRg
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ cW : ℝ, 0 < cW ∧ ∀ᶠ β : ℝ in atTop, ∃ hR : 2 ≤ historyRadius β,
      ∀ (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange)
        (T : RGTorusShape) (hT : T ∈ hmsosRgTori K)
        (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ),
        let p := hmsosRgShapePeriods T hT
        historyRadius β ≤ cW * flatTorusSystole p.1 p.2.1 p.2.2 →
        hmsosPhysicalReferenceWitnessProbability β hR
            (rgQuotientVertexEquiv (hmsosRgShapePeriods_lattice T hT) x) s ≤
          interactingWitnessSectorProbability
            ((hmsosRgAdmissible K hK).torusCoefficient β () T hT)
            (physicalTorusOrientationCounts p.1 p.2.1 p.2.2)
            (hmsosRgSixClassWitnessFamily K hK β T hT) x s := by
  obtain ⟨cW, _, hcW, hfamily, _⟩ := Classical.choose_spec hmsosRgInput_checkMarked
  refine ⟨cW, hcW, ?_⟩
  filter_upwards [hfamily] with β hβ
  obtain ⟨hR, hfamily⟩ := hβ
  refine ⟨hR, fun hβ T hT x s => ?_⟩
  let p := hmsosRgShapePeriods T hT
  let y := rgQuotientVertexEquiv (hmsosRgShapePeriods_lattice T hT) x
  dsimp only
  intro hs
  have hpos := (hmsosRgAdmissible K hK).beta_positive β hβ
  rw [hmsosCoefficientRgWitnessProbability_eq_physical K hK hβ T hT x s,
    hmsosPhysicalReferenceEvent_real β hpos]
  unfold hmsosPhysicalReferenceWitnessProbability
  have hZ := (physicalHmsosDiagonalSectorPartition_pos β hpos p.1 p.2.1 p.2.2).le
  have hm : Summable (physicalHmsosSectorMass β (n := p.1) (Θ₁ := p.2.1) (Θ₂ := p.2.2)) :=
    (physicalHmsos_completeFiberPartition_sum β hpos p.1 p.2.1 p.2.2).1.div_const _
  have hmass (M : RootingVolumeTorusTiling p.1 p.2.1 p.2.2) :
      0 ≤ physicalHmsosSectorMass β M := div_nonneg
    (physicalHmsosCompleteFiberPartition_pos β hpos M).le hZ
  have hsum (E : RootingVolumeTorusTiling p.1 p.2.1 p.2.2 → Prop) :
      Summable (fun M => physicalHmsosSectorMass β M * interactingWitnessIndicator (E M)) := by
    apply hm.of_nonneg_of_le
    · intro M
      by_cases h : E M <;> simp [interactingWitnessIndicator, h, hmass]
    · intro M
      by_cases h : E M <;> simp [interactingWitnessIndicator, h, hmass]
  apply Summable.tsum_le_tsum _ (hsum _) (hsum _)
  intro M
  apply mul_le_mul_of_nonneg_left _ (hmass M)
  change interactingWitnessIndicator (physicalHmsosMatchingReference M ∈
    hmsosReconstructionWitnessEvent β hR y s) ≤ interactingWitnessIndicator
      (hmsosPhysicalSixClassEvent β y s M)
  by_cases hbad : physicalHmsosMatchingReference M ∈ hmsosReconstructionWitnessEvent β hR y s
  · obtain ⟨D, hD, hc, hb, hx, hsize⟩ := hbad
    have hmark := (hfamily p.1 p.2.1 p.2.2 (physicalHmsosMatchingReference M) hs).2 D hc hb
    have he : hmsosPhysicalSixClassEvent β y s M :=
      ⟨_, reconstructionWitness_mem_patterns M D hc β hpos hR, hmark, hx, by exact_mod_cast hsize⟩
    have hbad' : physicalHmsosMatchingReference M ∈ hmsosReconstructionWitnessEvent β hR y s :=
      ⟨D, hD, hc, hb, hx, hsize⟩
    simp [interactingWitnessIndicator, hbad', he]
  · rw [interactingWitnessIndicator, if_neg hbad]
    unfold interactingWitnessIndicator
    split_ifs <;> norm_num

end
end TiltedIsing.Impl.Transfer
end
