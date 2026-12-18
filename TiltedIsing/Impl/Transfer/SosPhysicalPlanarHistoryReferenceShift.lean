-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryConditionalShift

/-! # Reindexing finite SOS reference averages under the exact spatial action -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

local instance sosReferenceShiftMatchingFintype (n a b : ℕ+) :
    Fintype (RootingVolumeTorusTiling n a b) := Fintype.ofFinite _

private def translatedReference {n a b : ℕ+} (u : HexCoord)
    (M : RootingVolumeTorusTiling n a b) : RootingVolumeTorusTiling n a b :=
  let e := sosPhysicalDiagonalHistoryEquiv n a b
  let φ := sosPhysicalImageReference M
  let hφ := sosPhysicalImageReference_monotone M
  (e.symm (physicalSosDiagonalTranslate (-(u.1,u.2,0) : Cube)
    (e ⟨M, sosExpansionEmptyHistory φ hφ⟩))).1

private theorem translatedReference_field {n a b : ℕ+} (u : HexCoord)
    (M : RootingVolumeTorusTiling n a b) :
    hmsosPhysicalReferenceEdgeField (translatedReference u M) =
      hmsosPhysicalReferenceEdgeField M ∘ translatedEdge u := by
  let e := sosPhysicalDiagonalHistoryEquiv n a b
  let z : Cube := (u.1,u.2,0)
  let p : SosPhysicalDiagonalHistory n a b := ⟨M,
    sosExpansionEmptyHistory (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M)⟩
  let q := physicalSosDiagonalTranslate (-z) (e p)
  have hz : diagProj z = u := by simp [z, diagProj]
  funext t
  have h := sosPhysicalDiagonalObservation_reference_shift
    (fun _ => (PUnit.unit : PUnit.{1})) (fun _ => (PUnit.unit : PUnit.{1})) z (e p) t
  rw [hz] at h
  change (sosPhysicalDiagonalObservation (fun _ => (PUnit.unit : PUnit.{1})) q).1 t =
    (sosPhysicalDiagonalObservation (fun _ => (PUnit.unit : PUnit.{1})) (e p)).1 (translatedEdge u t) at h
  rw [← e.apply_symm_apply q, sosHistoryEdgeField, sosHistoryEdgeField] at h
  exact h

private def referenceTranslationEquiv {n a b : ℕ+} (u : HexCoord) :
    RootingVolumeTorusTiling n a b ≃ RootingVolumeTorusTiling n a b where
  toFun := translatedReference u
  invFun := translatedReference (-u)
  left_inv M := hmsosPhysicalReferenceEdgeField_injective (by
    rw [translatedReference_field, translatedReference_field]
    funext t
    exact congrArg (hmsosPhysicalReferenceEdgeField M) ((edgeTranslationEquiv u).apply_symm_apply t))
  right_inv M := hmsosPhysicalReferenceEdgeField_injective (by
    rw [translatedReference_field, translatedReference_field]
    funext t
    exact congrArg (hmsosPhysicalReferenceEdgeField M) (translatedEdge_inverse u t))

private def referenceFiber {n a b : ℕ+} (M : RootingVolumeTorusTiling n a b) :
    Set SosHistoryJointRecord := sosHistoryRecordEdgeField ⁻¹' {hmsosPhysicalReferenceEdgeField M}

private theorem referenceFiber_measurable {n a b : ℕ+} (M : RootingVolumeTorusTiling n a b) :
    MeasurableSet (referenceFiber M) :=
  (Measurable.of_eval fun t =>
    measurable_pi_apply (Sum.inl t) : Measurable sosHistoryRecordEdgeField)
      (measurableSet_singleton _)

private theorem chartRecordLaw_referenceMass
    {n a b : ℕ+} {β r : ℝ} {o : DiagonalPoint}
    (hβ : 0 < β) (hβ' : sosKernelTemperatureThreshold ≤ β)
    (B : SosEnlargedCoefficientScales n a b β)
    (C : SosPhysicalHistoryChartSystem n a b β r o) (M : RootingVolumeTorusTiling n a b) :
    (sosHistoryChartRecordLaw hβ B C : Measure SosHistoryJointRecord).real (referenceFiber M) =
      physicalSosMatchingPartition β M /
        (∑' N : RootingVolumeTorusTiling n a b, physicalSosMatchingPartition β N) := by
  let e := sosPhysicalDiagonalHistoryEquiv n a b
  let T := sosHistoryJointRecordEquiv
  let f (p : SosPhysicalDiagonalHistory n a b) (A : Finset HexVertex) :=
    (C p.1).completeObservation (sosPhysicalImageReference_monotone p.1) B A p.2
  have hpre : T ⁻¹' (referenceFiber M) = {hmsosPhysicalReferenceEdgeField M} ×ˢ Set.univ := by
    ext ⟨s,F⟩
    change s = hmsosPhysicalReferenceEdgeField M ↔
      s = hmsosPhysicalReferenceEdgeField M ∧ F ∈ Set.univ
    simp
  calc
    _ = ((sosPhysicalDiagonalMeasure β (f ∘ e.symm)).map T).real (referenceFiber M) := rfl
    _ = (sosPhysicalDiagonalMeasure β (f ∘ e.symm)).real
        ({hmsosPhysicalReferenceEdgeField M} ×ˢ Set.univ) := by
      rw [map_measureReal_apply T.measurable (referenceFiber_measurable M), hpre]
    _ = _ := sosPhysicalDiagonalMeasure_referenceMass B hβ hβ' f M

/-- A shift of the complete observation reindexes the actual reference
weights. Fiber probabilities already transported by this shift may be
averaged using the same SOS image expectation. -/
theorem sosHistoryImageExpectation_eq_of_translatedReference
    {n a b : ℕ+} {β r : ℝ} {o : DiagonalPoint}
    (hβ : 0 < β) (hβ' : sosKernelTemperatureThreshold ≤ β)
    (B : SosEnlargedCoefficientScales n a b β) (u : HexCoord)
    (C : SosPhysicalHistoryChartSystem n a b β r o)
    (D : SosPhysicalHistoryChartSystem n a b β r (o + realHex (-u)))
    (f g : RootingVolumeTorusTiling n a b → ℝ)
    (hfg : ∀ M N : RootingVolumeTorusTiling n a b,
      hmsosPhysicalReferenceEdgeField N =
        hmsosPhysicalReferenceEdgeField M ∘ translatedEdge u → f M = g N) :
    sosImageExpectation β f = sosImageExpectation β g := by
  let e := referenceTranslationEquiv (n := n) (a := a) (b := b) u
  let P : Measure SosHistoryJointRecord := sosHistoryChartRecordLaw hβ B C
  let Q : Measure SosHistoryJointRecord := sosHistoryChartRecordLaw hβ B D
  let τ := sosHistoryJointSpatialShift u
  let Z := ∑' M : RootingVolumeTorusTiling n a b, physicalSosMatchingPartition β M
  have hpres (M : RootingVolumeTorusTiling n a b) : τ ⁻¹' (referenceFiber (e M)) = referenceFiber M := by
    ext x
    change sosHistoryRecordEdgeField x ∘ translatedEdge u = hmsosPhysicalReferenceEdgeField (e M) ↔ _
    rw [show hmsosPhysicalReferenceEdgeField (e M) =
      hmsosPhysicalReferenceEdgeField M ∘ translatedEdge u from translatedReference_field u M]
    change _ ↔ sosHistoryRecordEdgeField x = hmsosPhysicalReferenceEdgeField M
    exact ⟨fun h => funext fun t => by
      obtain ⟨s,rfl⟩ := (edgeTranslationEquiv u).surjective t
      exact congrFun h s, fun h => congrArg (fun F => F ∘ translatedEdge u) h⟩
  have hp (M : RootingVolumeTorusTiling n a b) :
      physicalSosMatchingPartition β M / Z = physicalSosMatchingPartition β (e M) / Z := by
    have hτ := (sosHistoryJointSpatialShift_continuous u).measurable
    have hm := sosHistoryChartRecordLaw_map_shift hβ B u C D
    change P.map τ = Q at hm
    have h₁ : P.real (referenceFiber M) = _ := chartRecordLaw_referenceMass hβ hβ' B C M
    have h₂ : Q.real (referenceFiber (e M)) = _ := chartRecordLaw_referenceMass hβ hβ' B D (e M)
    rw [← h₁, ← h₂, ← hm, map_measureReal_apply hτ (referenceFiber_measurable _), hpres]
  have hexp (k : RootingVolumeTorusTiling n a b → ℝ) :
      sosImageExpectation β k = ∑ M, physicalSosMatchingPartition β M / Z * k M := by
    simp only [sosImageExpectation, tsum_fintype, div_eq_mul_inv, Finset.sum_mul, Z]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hexp f, hexp g, ← e.sum_comp (fun M => physicalSosMatchingPartition β M / Z * g M)]
  exact Finset.sum_congr rfl (fun M _ =>
    congrArg₂ (· * ·) (hp M) (hfg M (e M) (translatedReference_field u M)))

end
end TiltedIsing.Impl.Transfer
end
