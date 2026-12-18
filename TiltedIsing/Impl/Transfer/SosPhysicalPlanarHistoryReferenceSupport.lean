-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryLimitAssembly
import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryDecode

/-! # Every reported SOS tile belongs to the limiting reference -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Sos.Overlap.TypeGas
open scoped Classical ENNReal
noncomputable section

local instance sosHistoryReferenceSupportInstance1 (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _

/-- Tiles named by a complete coded list. The failed query names no tiles. -/
def SosPlanarHistoryObservation.tiles (x : SosPlanarHistoryObservation) :
    Finset (HexVertex × HexVertex) :=
  (x : Option (Finset SosPlanarHistoryCode)).elim ∅ (fun L => L.biUnion SosPlanarHistoryCode.pattern)

/-- Every reported tile is on the actual periodic chart used to lift it. -/
theorem SosPhysicalRadiusHistoryChart.normalizedObservation_tiles_subset
    {n a b : ℕ+} {β ρ : ℝ} {o : DiagonalPoint}
    {φ : PeriodicTorusSurface n a b} (hφ : IsMonotoneSurface φ.val)
    (B : SosEnlargedCoefficientScales n a b β) (C : SosPhysicalRadiusHistoryChart φ β ρ o)
    (X : Finset (sosOverlapGasCarrier B φ hφ).Carrier) :
    (C.normalizedObservation hφ B X).tiles ⊆ C.tiles := by
  by_cases h : ∃ F : C.AllowedFamily hφ B, F.val.val = X
  · unfold SosPhysicalRadiusHistoryChart.normalizedObservation
    rw [← h.choose_spec, sosPhysicalChartHistoryObservation_of_allowed B φ hφ C.tiles C.inReference
      o (ρ+1) C.tileMargin C.bounded C.geometry C.box C.large h.choose]
    let F := h.choose
    let E := sosPhysicalRestrictedHistoryChartEquiv B φ hφ C.tiles C.inReference o (ρ+1)
      C.tileMargin C.bounded
    let lift := C.geometry.windowCollectionEquiv φ hφ B C.tiles C.inReference C.box o (ρ+1)
      C.bounded C.large
    let hΩ : ∃ ψ : PlanarFootprintReference, (C.tiles : Set _) ⊆ ψ.tiling :=
      ⟨planarHistory_reference φ hφ, C.inReference⟩
    let x := sosPlanarWindowCanonicalEquiv (planarHistory_reference φ hφ) β B.radiusLower
      C.tiles C.inReference hΩ (lift.symm (E.symm F))
    change ((Finset.univ.image (fun P : ↥x.1.val => sosPlanarHistoryCode P.val (x.2 P).val)).image
      (SosPlanarHistoryCode.normalize (C.canonicalReference hφ))).biUnion
      SosPlanarHistoryCode.pattern ⊆ C.tiles
    intro e he
    obtain ⟨d, hd, he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hp
    change e ∈ ((sosPlanarHistoryCode P.val (x.2 P).val).normalize (C.canonicalReference hφ)).pattern at he
    rw [SosPlanarHistoryCode.normalize_pattern] at he
    exact (sosPlanarWindowCollection_member C.tiles x.1 P).1 he
  · have hfail : sosPhysicalChartHistoryObservation B φ hφ C.tiles C.inReference o (ρ+1)
        C.tileMargin C.bounded C.geometry C.box C.large X = SosPlanarHistoryObservation.failed :=
      dite_eq_right h
    unfold SosPhysicalRadiusHistoryChart.normalizedObservation
    rw [hfail]
    exact Finset.empty_subset _

/-- The actual growing observation names only tiles in the underlying
SOS image matching. -/
theorem sosPhysicalHistoryVolumeObservation_tiles {n a b : ℕ+} {β : ℝ}
    (o : DiagonalPoint) (p : SosPhysicalDiagonalHistory n a b) (A : Finset HexVertex)
    {e : HexVertex × HexVertex} (he : e ∈ (sosPhysicalHistoryVolumeObservation β o p A).tiles) :
    hmsosPhysicalReferenceEdgeField p.1 e = true := by
  apply (sosHistoryReferenceEdgeField_iff p.1 e).mpr
  unfold sosPhysicalHistoryVolumeObservation at he
  dsimp only at he
  split at he
  · rename_i hB
    split at he
    · rename_i hC
      split at he
      · exact (hC.some p.1).inReference ((hC.some p.1).normalizedObservation_tiles_subset
          (sosPhysicalImageReference_monotone p.1) hB.some _ he)
      · exact (Finset.notMem_empty e he).elim
    · exact (Finset.notMem_empty e he).elim
  · exact (Finset.notMem_empty e he).elim

/-- On one common almost-sure event, all complete reported SOS patterns
are contained in the raw limiting reference. Each forbidden tile
is excluded by one clopen coordinate event. -/
theorem sosHistoryJointLimit_referenceCompatible_of_tendsto {β : ℝ}
    (hβ : 0 < β) (o : DiagonalPoint) (n a b : ℕ → ℕ+)
    (Q : ProbabilityMeasure SosHistoryJointRecord)
    (hQ : Tendsto (fun k => sosHistoryVolumeJointLaw (n := n k) (a := a k) (b := b k) β hβ o)
      atTop (𝓝 Q)) :
    ∀ᵐ x ∂(Q : Measure SosHistoryJointRecord),
      ∀ (A : Finset HexVertex) (e : HexVertex × HexVertex),
        e ∈ (x (Sum.inr A)).tiles → x (Sum.inl e) = true := by
  apply ae_all_iff.mpr
  intro A
  apply ae_all_iff.mpr
  intro e
  let f : SosHistoryJointRecord → SosPlanarHistoryObservation × Bool :=
    fun x => (x (Sum.inr A), x (Sum.inl e))
  have hf : Continuous f := (continuous_apply _).prodMk (continuous_apply _)
  let E := f ⁻¹' {y | ¬ (e ∈ y.1.tiles → y.2 = true)}
  have hE : IsClopen E := (isClopen_discrete _).preimage hf
  have hz (k : ℕ) : sosHistoryVolumeJointLaw (n := n k) (a := a k) (b := b k) β hβ o E = 0 := by
    apply ENNReal.coe_injective
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_zero]
    unfold sosHistoryVolumeJointLaw
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply sosHistoryJointRecordEquiv.measurable hE.2.measurableSet]
    let obs (q : PhysicalSosDiagonalOrbit (n k) (a k) (b k)) :=
      sosPhysicalHistoryVolumeObservation β o ((sosPhysicalDiagonalHistoryEquiv (n k) (a k) (b k)).symm q)
    change sosPhysicalDiagonalMeasure β obs (sosHistoryJointRecordEquiv ⁻¹' E) = 0
    have ha : ∀ᵐ x ∂sosPhysicalDiagonalMeasure β obs, x ∈ (sosHistoryJointRecordEquiv ⁻¹' E)ᶜ := by
      apply sosPhysicalDiagonalMeasure_ae_of_atoms β obs _ ((sosHistoryJointRecordEquiv.measurable
        hE.2.measurableSet).compl)
      intro q
      let p := (sosPhysicalDiagonalHistoryEquiv (n k) (a k) (b k)).symm q
      have href : (sosPhysicalDiagonalObservation obs q).1 = hmsosPhysicalReferenceEdgeField p.1 := by
        have he := sosHistoryEdgeField obs p
        rwa [(sosPhysicalDiagonalHistoryEquiv (n k) (a k) (b k)).apply_symm_apply] at he
      change ¬ ¬ (e ∈ (sosPhysicalHistoryVolumeObservation β o p A).tiles →
        (sosPhysicalDiagonalObservation obs q).1 e = true)
      rw [href]
      exact not_not_intro (sosPhysicalHistoryVolumeObservation_tiles o p A)
    have hμ := ae_iff.mp ha
    change sosPhysicalDiagonalMeasure β obs (sosHistoryJointRecordEquiv ⁻¹' E)ᶜᶜ = 0 at hμ
    simpa only [compl_compl] using hμ
  have ht := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hQ hE
  have hzero := tendsto_nhds_unique (ht.congr hz) (tendsto_const_nhds (x := (0 : NNReal)))
  rw [ae_iff]
  change (Q : Measure SosHistoryJointRecord) E = 0
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hzero, ENNReal.coe_zero]

end
end TiltedIsing.Impl.Transfer
end
