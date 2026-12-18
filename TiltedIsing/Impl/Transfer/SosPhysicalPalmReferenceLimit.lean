-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPalmReferenceReadout
public import TiltedIsing.Impl.Transfer.SosPhysicalLocalLimitFiniteDecoder
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmReferenceLaw
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgLocalConvergence
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitErgodicity
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitOrientationDensities
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWindingsInstance
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # The exact Palm reference marginal of the limiting SOS triple -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal
noncomputable section

/-- The final reference of a physical SOS atom, sampled with the same
full Gibbs weight as the physical triple (§6.4 [`sec:sos-physical-limit`]). -/
def sosPhysicalPalmMatchingLaw (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    ProbabilityMeasure PlaneHoneycombMatching := by
  let m : Measure PlaneHoneycombMatching :=
    (ENNReal.ofReal (physicalSosAtomPartition β n Θ₁ Θ₂))⁻¹ •
      Measure.sum (fun H : PhysicalSosRoot n Θ₁ Θ₂ =>
        ENNReal.ofReal (physicalSosAtomWeight β n Θ₁ Θ₂ H) •
          Measure.dirac (sosPhysicalPalmAtomMatching H))
  refine ⟨m, ⟨?_⟩⟩
  simp only [m, Measure.smul_apply, Measure.sum_apply _ MeasurableSet.univ,
    smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun H : PhysicalSosRoot n Θ₁ Θ₂ =>
      (show 0 ≤ physicalSosAtomWeight β n Θ₁ Θ₂ H from (Real.exp_pos _).le))
    (physicalSos_partition_summable β hβ n Θ₁ Θ₂)]
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr (physicalSos_partition_pos β hβ n Θ₁ Θ₂)).ne'
    ENNReal.ofReal_ne_top

private theorem sosPhysicalPalmMatchingLaw_measure
    (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    (sosPhysicalPalmMatchingLaw β hβ n Θ₁ Θ₂ : Measure PlaneHoneycombMatching) =
    (ENNReal.ofReal (physicalSosAtomPartition β n Θ₁ Θ₂))⁻¹ •
      Measure.sum (fun H : PhysicalSosRoot n Θ₁ Θ₂ =>
        ENNReal.ofReal (physicalSosAtomWeight β n Θ₁ Θ₂ H) •
          Measure.dirac (sosPhysicalPalmAtomMatching H)) := rfl

/-- The raw matching image is the exact conditional diagonal marginal. -/
theorem sosPhysicalPalmMatchingLaw_map (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    (sosPhysicalPalmMatchingLaw β hβ n Θ₁ Θ₂).map hmsosDiagonalMatchingObservation =
      conditionProbabilityMeasure
        (sosPhysicalDiagonalLaw β hβ (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) fun _ => PUnit.unit)
        (physicalPalmCylinder PUnit.{1}) := by
  apply Subtype.ext
  change (sosPhysicalPalmMatchingLaw β hβ n Θ₁ Θ₂ : Measure _).map
    hmsosDiagonalMatchingObservation =
    (conditionProbabilityMeasure
      (sosPhysicalDiagonalLaw β hβ (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) fun _ => PUnit.unit)
      (physicalPalmCylinder PUnit.{1}) : Measure _)
  rw [sosPhysicalPalmMatchingLaw_measure, sosPhysicalConditionedDiagonalMeasure_eq]
  have hm := hmsosDiagonalMatchingObservation_continuous.measurable
  rw [Measure.map_smul _ hm.aemeasurable, Measure.map_sum hm.aemeasurable]
  simp only [Measure.map_smul _ hm.aemeasurable, Measure.map_dirac' hm]
  congr 1
  apply congrArg Measure.sum
  funext H
  congr 2
  apply Prod.ext (sosPhysicalRootDiagonalObservation_referenceMatching _ H).symm
  exact Subsingleton.elim _ _

/-- The horizontal-face event on the raw matching carrier. -/
def sosHorizontalMatchingEvent : Set PlaneHoneycombMatching :=
  {M | M.val (blackVertex 0) = 2}

private theorem sosHorizontalMatchingEvent_clopen : IsClopen sosHorizontalMatchingEvent :=
  (isClopen_discrete ({2} : Set (Fin 3))).preimage
    ((continuous_apply (blackVertex 0)).comp continuous_subtype_val)

private theorem observation_preimage_horizontal :
    hmsosDiagonalMatchingObservation ⁻¹' physicalPalmCylinder PUnit.{1} =
      sosHorizontalMatchingEvent := by
  ext M
  change (hmsosDiagonalMatchingObservation M).1 (blackVertex 0,whiteVertex 0) = true ↔
    M.val (blackVertex 0) = 2
  simpa [lozengeNeighbor, honeycombNeighborCoord, blackVertex] using
    hmsosDiagonalMatchingObservation_orientation M 2

/-- Horizontal orientation has positive probability in the source reference law. -/
theorem sosHorizontalMatchingEvent_positive (L : StationaryErgodicLozengeLaw) :
    0 < hmsosLozengeProbabilityLaw L sosHorizontalMatchingEvent := by
  apply ENNReal.coe_pos.mp
  rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact ENNReal.toReal_pos_iff.mp (L.density_positive 2) |>.1

/-- The normalized Palm section of the limiting diagonal reference law. -/
def sosPhysicalPalmMatchingLimit (L : StationaryErgodicLozengeLaw) :
    ProbabilityMeasure PlaneHoneycombMatching := by
  have hp := sosHorizontalMatchingEvent_positive L
  refine ⟨hmsosTransferPalmMeasure L, ⟨?_⟩⟩
  change (L.measure sosHorizontalMatchingEvent)⁻¹ *
    L.measure.restrict sosHorizontalMatchingEvent Set.univ = 1
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  let := L.probability
  have hp' := ENNReal.coe_pos.mpr hp
  rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hp'
  exact ENNReal.inv_mul_cancel hp'.ne' (measure_ne_top _ _)

/-- The exact finite-volume Palm matching laws converge to the normalized
restriction of the limiting reference law (§6.4 [`sec:sos-physical-limit`]). -/
theorem sosPhysicalPalmMatchingLaw_tendsto
    {β θ₁ θ₂ : ℝ} (hβ : 0 < β)
    (n Θ₁ Θ₂ : ℕ → ℕ+) (hw : HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂)
    (L : StationaryErgodicLozengeLaw) (hL : SosDiagonalReferenceLimit β θ₁ θ₂ L) :
    Tendsto (fun k => sosPhysicalPalmMatchingLaw β hβ (n k) (Θ₁ k) (Θ₂ k)) atTop
      (𝓝 (sosPhysicalPalmMatchingLimit L)) := by
  let ν := hmsosLozengeProbabilityLaw L
  let A := sosHorizontalMatchingEvent
  let B := physicalPalmCylinder PUnit.{1}
  let f := hmsosDiagonalMatchingObservation
  have hc := hmsosDiagonalMatchingObservation_continuous
  have hA : 0 < ν A := sosHorizontalMatchingEvent_positive L
  have hmass : (ν.map f : Measure _) B = (ν : Measure _) A := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hc.measurable
      (physicalPalmCylinder_isClopen (Decoration := PUnit.{1})).2.measurableSet]
    exact congrArg (ν : Measure _) observation_preimage_horizontal
  have hB : 0 < ν.map f B := by
    apply ENNReal.coe_pos.mp
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hmass,
      ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact ENNReal.coe_pos.mpr hA
  have hcommute : (sosPhysicalPalmMatchingLimit L).map f =
      conditionProbabilityMeasure (ν.map f) B := by
    apply Subtype.ext
    change ((sosPhysicalPalmMatchingLimit L : ProbabilityMeasure PlaneHoneycombMatching) :
      Measure _).map f = (conditionProbabilityMeasure (ν.map f) B : Measure _)
    rw [hmsosConditionMeasure_eq (ν.map f) B hB, hmass]
    change (((ν : Measure _) A)⁻¹ • (ν : Measure _).restrict A).map f =
      ((ν : Measure _) A)⁻¹ • (ν.map f : Measure _).restrict B
    rw [Measure.map_smul _ hc.measurable.aemeasurable,
      ProbabilityMeasure.toMeasure_map, Measure.restrict_map hc.measurable
        (physicalPalmCylinder_isClopen (Decoration := PUnit.{1})).2.measurableSet,
      observation_preimage_horizontal]
  have hraw := hmsosRawMatchingObservation_isClosedEmbedding
  letI : TopologicalSpace.PseudoMetrizableSpace PlaneHoneycombMatching :=
    hraw.isEmbedding.isInducing.pseudoMetrizableSpace
  letI : CompactSpace PlaneHoneycombMatching := ⟨hraw.isEmbedding.isCompact_iff.mpr (by
    rw [Set.image_univ]
    exact hraw.isClosed_range.isCompact)⟩
  have hf : Function.Injective f := fun _ _ he => hraw.injective (congrArg Prod.fst he)
  have hi : Function.Injective (fun μ : ProbabilityMeasure PlaneHoneycombMatching => μ.map f) := by
    intro μ ν' h
    apply Subtype.ext
    exact (hc.isClosedEmbedding hf).measurableEmbedding.map_injective (congrArg Subtype.val h)
  have hem := (ProbabilityMeasure.continuous_map hc).isClosedEmbedding hi
  apply hem.tendsto_nhds_iff.mpr
  change Tendsto (fun k => (sosPhysicalPalmMatchingLaw β hβ (n k) (Θ₁ k) (Θ₂ k)).map f)
    atTop (𝓝 ((sosPhysicalPalmMatchingLimit L).map f))
  rw [hcommute]
  simpa only [f, sosPhysicalPalmMatchingLaw_map] using
    tendsto_conditionProbabilityMeasure_of_tendsto (hL hβ n Θ₁ Θ₂ hw) B
      (physicalPalmCylinder_isClopen (Decoration := PUnit.{1})) hB

private theorem sosPhysicalReferenceMeasure_eq_finite
    (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    (sosPhysicalTripleMeasure β n Θ₁ Θ₂).map (fun p => p 2) =
      (sosPhysicalPalmMatchingLaw β hβ n Θ₁ Θ₂ : Measure _).map physicalPalmReferenceHeight := by
  rw [sosPhysicalPalmMatchingLaw_measure]
  have hr : Measurable (fun p : SosPhysicalTriple => p 2) := measurable_pi_apply _
  have hm := hmsosPhysicalPalmReferenceHeight_measurable
  unfold sosPhysicalTripleMeasure TiltedIsing.gibbsLaw
  simp only [Measure.map_smul _ hr.aemeasurable, Measure.map_sum hr.aemeasurable,
    Measure.map_dirac' hr, Measure.map_smul _ hm.aemeasurable, Measure.map_sum hm.aemeasurable,
    Measure.map_dirac' hm]
  change (∑' S : PhysicalSosRoot n Θ₁ Θ₂,
    ENNReal.ofReal (physicalSosAtomWeight β n Θ₁ Θ₂ S))⁻¹ • _ = _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun S : PhysicalSosRoot n Θ₁ Θ₂ =>
    (show 0 ≤ physicalSosAtomWeight β n Θ₁ Θ₂ S from (Real.exp_pos _).le))
    (physicalSos_partition_summable β hβ n Θ₁ Θ₂)]
  congr 1
  apply congrArg Measure.sum
  funext S
  rw [sosPhysicalPalmAtomMatching_referenceHeight]
  rfl

private theorem sosPalmReferenceWindow_ae_locallyConstant (L : StationaryErgodicLozengeLaw)
    (F : Finset HexCoord) :
    ∀ᵐ M ∂(sosPhysicalPalmMatchingLimit L : Measure PlaneHoneycombMatching),
      ∀ᶠ N in 𝓝 M, F.restrict (physicalPalmReferenceHeight N) =
        F.restrict (physicalPalmReferenceHeight M) := by
  have hpatch := hmsosPhysicalLocalLimit_referencePatch_ae L
  have hcond : ∀ᵐ M ∂(sosPhysicalPalmMatchingLimit L : Measure PlaneHoneycombMatching),
      M ∈ sosHorizontalMatchingEvent :=
    Measure.ae_smul_measure (ae_restrict_mem sosHorizontalMatchingEvent_clopen.2.measurableSet) _
  have hpatch' : ∀ᵐ M ∂(sosPhysicalPalmMatchingLimit L : Measure PlaneHoneycombMatching),
      M.val (blackVertex 0) = 2 →
      ∃ W : Finset HexCoord, 0 ∈ W ∧
        ∀ N : PlaneHoneycombMatching,
          hmsosPalmPatchObservation W N = hmsosPalmPatchObservation W M →
          ∀ z ∈ F.image (fun z => z + (1,1)),
            TiltedIsing.columnHeight (matchingSurface N) z =
              TiltedIsing.columnHeight (matchingSurface M) z :=
    Measure.ae_smul_measure (ae_restrict_of_ae
      (hpatch.mono (fun _ h hz => h hz _))) _
  filter_upwards [hpatch', hcond] with M hM hroot
  obtain ⟨W, _, hW⟩ := hM hroot
  have hn := (hmsosPalmPatchCylinder_isClopen W (hmsosPalmPatchObservation W M)).2.mem_nhds
    (show M ∈ {N | hmsosPalmPatchObservation W N = hmsosPalmPatchObservation W M} from rfl)
  filter_upwards [hn] with N hN
  funext z
  change TiltedIsing.columnHeight (matchingSurface N) (z.val + (1,1)) - 1 =
    TiltedIsing.columnHeight (matchingSurface M) (z.val + (1,1)) - 1
  rw [hW N hN _ (Finset.mem_image_of_mem _ z.property)]

private theorem sosPhysicalPalmReferenceWindow_frontier_null (L : StationaryErgodicLozengeLaw)
    (F : Finset HexCoord) (x : F → ℤ) :
    (sosPhysicalPalmMatchingLimit L : Measure PlaneHoneycombMatching)
      (frontier {M | F.restrict (physicalPalmReferenceHeight M) = x}) = 0 := by
  let E : Set PlaneHoneycombMatching := {M | F.restrict (physicalPalmReferenceHeight M) = x}
  have h : ∀ᵐ M ∂(sosPhysicalPalmMatchingLimit L : Measure PlaneHoneycombMatching),
      M ∉ frontier E := by
    filter_upwards [sosPalmReferenceWindow_ae_locallyConstant L F] with M hM
    rw [frontier_eq_inter_compl_interior]
    by_cases he : M ∈ E
    · have hn : E ∈ 𝓝 M := hM.mono (fun N hN => hN.trans he)
      exact fun hh => hh.1 (mem_interior_iff_mem_nhds.mpr hn)
    · have hn : Eᶜ ∈ 𝓝 M := hM.mono (fun N hN hn => he (hN.symm.trans hn))
      exact fun hh => hh.2 (mem_interior_iff_mem_nhds.mpr hn)
  simpa only [ae_iff, not_not, Set.setOf_mem_eq] using h

/-- Any physical SOS triple limit has the exact Palm reference marginal
of the diagonal reference limit (§6.4 [`sec:sos-physical-limit`]).
The finite Palm reference uses the same complete atoms as the physical law. -/
theorem sosPhysicalTripleLocalLimit_referenceLaw
    {β θ₁ θ₂ : ℝ} (hβ : 0 < β) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (μ : ProbabilityMeasure SosPhysicalTriple) (hμ : SosPhysicalTripleLocalLimit β θ₁ θ₂ μ)
    (L : StationaryErgodicLozengeLaw) (hL : SosDiagonalReferenceLimit β θ₁ θ₂ L) :
    (μ : Measure SosPhysicalTriple).map (fun p => p 2) =
      (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight := by
  obtain ⟨n, Θ₁, Θ₂, hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂ hθ₁ hθ₂
  letI : TopologicalSpace.PseudoMetrizableSpace PlaneHoneycombMatching :=
    hmsosRawMatchingObservation_isClosedEmbedding.isEmbedding.isInducing.pseudoMetrizableSpace
  let ν := sosPhysicalPalmMatchingLimit L
  let R (p : SosPhysicalTriple) : HexCoord → ℤ := p 2
  have hR : Measurable R := measurable_pi_apply _
  have hheight := hmsosPhysicalPalmReferenceHeight_measurable
  let A := (μ : Measure SosPhysicalTriple).map R
  let B := (ν : Measure PlaneHoneycombMatching).map physicalPalmReferenceHeight
  let P (F : Finset HexCoord) := A.map F.restrict
  have hprojA : IsProjectiveLimit A P := fun _ => rfl
  have hprojB : IsProjectiveLimit B P := by
    intro F
    have hrestrict := Finset.measurable_restrict (X := fun _ : HexCoord => ℤ) F
    have hmB : IsProbabilityMeasure (B.map F.restrict) := by
      change IsProbabilityMeasure (((ν : Measure _).map physicalPalmReferenceHeight).map F.restrict)
      rw [Measure.map_map hrestrict hheight]
      exact (Measure.isProbabilityMeasure_map_iff (hrestrict.comp hheight).aemeasurable).2 ν.prop
    have hmA : IsProbabilityMeasure (P F) := by
      change IsProbabilityMeasure (((μ : Measure _).map R).map F.restrict)
      rw [Measure.map_map hrestrict hR]
      exact (Measure.isProbabilityMeasure_map_iff (hrestrict.comp hR).aemeasurable).2 μ.prop
    let := hmB
    let := hmA
    apply Measure.ext_of_singleton
    intro x
    let π (w : F → ℤ × ℤ × ℤ) : F → ℤ := fun z => (w z).2.2
    have hπ : Continuous π := continuous_pi (fun z => (continuous_apply z).snd.snd)
    let E : Set PlaneHoneycombMatching := {M | F.restrict (physicalPalmReferenceHeight M) = x}
    let V : Set (F → ℤ × ℤ × ℤ) := π ⁻¹' {x}
    have hV : IsClopen V := (isClopen_discrete _).preimage hπ
    have hlimB := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
      (sosPhysicalPalmMatchingLaw_tendsto hβ n Θ₁ Θ₂ hw L hL)
      (sosPhysicalPalmReferenceWindow_frontier_null L F x)
    have hlimA := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
      (hμ hβ n Θ₁ Θ₂ hw F) (by rw [hV.frontier_eq, measure_empty])
    have hd (k : ℕ) :
        (sosPhysicalPalmMatchingLaw β hβ (n k) (Θ₁ k) (Θ₂ k) : Measure _) E =
          ((sosPhysicalTripleLaw β hβ (n k) (Θ₁ k) (Θ₂ k)).map
            (sosPhysicalTripleWindow F) : Measure _) V := by
      rw [ProbabilityMeasure.toMeasure_map,
        Measure.map_apply (sosPhysicalTripleWindow_continuous F).measurable hV.2.measurableSet]
      have he := congrArg (fun m : Measure (HexCoord → ℤ) => m (F.restrict ⁻¹' {x}))
        (sosPhysicalReferenceMeasure_eq_finite β hβ (n k) (Θ₁ k) (Θ₂ k))
      rw [Measure.map_apply hR (hrestrict (measurableSet_singleton x)),
        Measure.map_apply hheight (hrestrict (measurableSet_singleton x))] at he
      exact he.symm
    have he := tendsto_nhds_unique (hlimB.congr' (Eventually.of_forall hd)) hlimA
    rw [show B.map F.restrict = (ν : Measure _).map (F.restrict ∘ physicalPalmReferenceHeight)
      from Measure.map_map hrestrict hheight,
      show P F = (μ : Measure _).map (F.restrict ∘ R) from Measure.map_map hrestrict hR,
      Measure.map_apply (hrestrict.comp hheight) (measurableSet_singleton x),
      Measure.map_apply (hrestrict.comp hR) (measurableSet_singleton x)]
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (sosPhysicalTripleWindow_continuous F).measurable hV.2.measurableSet] at he
    exact he
  exact hprojA.unique hprojB

end
end TiltedIsing.Impl.Transfer
end
