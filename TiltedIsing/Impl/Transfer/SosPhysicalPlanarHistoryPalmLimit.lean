-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryJointLaw
public import TiltedIsing.Impl.Transfer.SosPhysicalPalmReferenceLimit
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Horizontal-face conditioning of the common SOS code law

The unconditioned local limit determines the Palm limit on its
positive-probability horizontal-face cylinder.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal
noncomputable section

section Cylinder
variable {I : Type*} [Countable I] {V : I → Type*}
    [∀ i, Countable (V i)] [∀ i, TopologicalSpace (V i)] [∀ i, DiscreteTopology (V i)]
    [∀ i, MeasurableSpace (V i)] [∀ i, DiscreteMeasurableSpace (V i)]

/-- Convergence of the masses of finite-coordinate singletons gives
weak convergence on the countable product of discrete code spaces. -/
theorem sosHistoryCode_tendsto_of_cylinders {P : ℕ → ProbabilityMeasure (∀ i, V i)}
    {Q : ProbabilityMeasure (∀ i, V i)}
    (h : ∀ (A : Finset I) (x : ∀ i : A, V i.val),
      Tendsto (fun n => (P n : Measure (∀ i, V i)).real (A.restrict ⁻¹' {x}))
        atTop (𝓝 ((Q : Measure (∀ i, V i)).real (A.restrict ⁻¹' {x})))) :
    Tendsto P atTop (𝓝 Q) := by
  let S : Set (Set (∀ i, V i)) :=
    {U | ∃ (A : Finset I) (x : ∀ i : A, V i.val), U = A.restrict ⁻¹' {x}}
  have hπ : IsPiSystem S := by
    rintro _ ⟨A, a, rfl⟩ _ ⟨B, b, rfl⟩ ⟨ω, ha, hb⟩
    refine ⟨A ∪ B, (A ∪ B).restrict ω, ?_⟩
    change A.restrict ω = a at ha
    change B.restrict ω = b at hb
    rw [← ha, ← hb]
    ext y
    change (A.restrict y = A.restrict ω ∧ B.restrict y = B.restrict ω) ↔
      (A ∪ B).restrict y = (A ∪ B).restrict ω
    simp only [funext_iff]
    constructor
    · rintro ⟨hyA, hyB⟩ ⟨i, hi⟩
      exact (Finset.mem_union.mp hi).elim (fun h => hyA ⟨i, h⟩) (fun h => hyB ⟨i, h⟩)
    · intro hy
      exact ⟨fun i => hy ⟨i.val, Finset.mem_union_left _ i.property⟩,
        fun i => hy ⟨i.val, Finset.mem_union_right _ i.property⟩⟩
  refine hπ.tendsto_probabilityMeasure_of_tendsto_of_mem ?_ ?_ ?_
  · rintro _ ⟨A, x, rfl⟩
    exact Finset.measurable_restrict A (measurableSet_singleton x)
  · intro U hU ω hω
    obtain ⟨A, t, ht, htU⟩ := isOpen_pi_iff.mp hU ω hω
    refine ⟨A.restrict ⁻¹' {A.restrict ω}, ⟨A, A.restrict ω, rfl⟩,
      ((isClopen_discrete {A.restrict ω}).preimage
        (continuous_pi (fun i : A => continuous_apply i.val))).2.mem_nhds rfl, ?_⟩
    intro y hy
    apply htU
    intro i hi
    change A.restrict y = A.restrict ω at hy
    rw [show y i = ω i from congrFun hy ⟨i, hi⟩]
    exact (ht i hi).2
  · rintro _ ⟨A, x, rfl⟩
    have ht := h A x
    apply ENNReal.tendsto_coe.mp
    simpa only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using
      (ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) (measure_ne_top _ _)).mp ht

/-- TV convergence of all finite coordinate marginals gives weak
convergence on the countable product of discrete code spaces. -/
theorem sosHistoryCode_tendsto_of_cylinderTV {P : ℕ → ProbabilityMeasure (∀ i, V i)}
    {Q : ProbabilityMeasure (∀ i, V i)}
    (h : ∀ A : Finset I,
      Tendsto (fun n => jointLimitTV ((P n : Measure (∀ i, V i)).map (A.restrict (π := V)))
        ((Q : Measure (∀ i, V i)).map (A.restrict (π := V)))) atTop (𝓝 0)) :
    Tendsto P atTop (𝓝 Q) := by
  apply sosHistoryCode_tendsto_of_cylinders
  intro A x
  have ht := sosHistoryRealEvent_tendsto_of_tv
    (fun n => (P n : Measure (∀ i, V i)).map (A.restrict (π := V)))
    ((Q : Measure (∀ i, V i)).map (A.restrict (π := V))) (h A) {x}
  simpa only [map_measureReal_apply (Finset.measurable_restrict A) (measurableSet_singleton x)] using ht

end Cylinder

/-- The horizontal-face cylinder in the countable joint product. -/
def sosHistoryRecordPalmEvent : Set SosHistoryJointRecord :=
  {x | x (Sum.inl (blackVertex 0, whiteVertex 0)) = true}

/-- SOS horizontal-face conditioning remains local in the common code. -/
theorem sosHistoryRecordPalmEvent_isClopen : IsClopen sosHistoryRecordPalmEvent :=
  (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply _)

/-- The SOS history projection does not change the tiling, so the
horizontal-face mass at the joint limit is the one from the source
reference law. -/
theorem sosHistoryRecordPalmEvent_positive_of_source
    {β θ₁ θ₂ : ℝ} (hβ : 0 < β) (L : StationaryErgodicLozengeLaw)
    (hL : SosDiagonalReferenceLimit β θ₁ θ₂ L) (o : DiagonalPoint)
    (n a b : ℕ → ℕ+) (hw : HmsosWindingsConverge n a b θ₁ θ₂)
    (Q : ProbabilityMeasure SosHistoryJointRecord)
    (hQ : Tendsto (fun k => sosHistoryVolumeJointLaw (n := n k) (a := a k) (b := b k) β hβ o)
      atTop (𝓝 Q)) :
    0 < Q sosHistoryRecordPalmEvent := by
  let μ := hmsosLozengeProbabilityLaw L
  let E := sosHistoryRecordPalmEvent
  let H := physicalPalmCylinder PUnit.{1}
  let f := hmsosDiagonalMatchingObservation
  have hx : f ⁻¹' H = sosHorizontalMatchingEvent := by
    ext M
    change (hmsosDiagonalMatchingObservation M).1 (blackVertex 0,whiteVertex 0) = true ↔
      M.val (blackVertex 0) = 2
    simpa [lozengeNeighbor, honeycombNeighborCoord, blackVertex] using
      hmsosDiagonalMatchingObservation_orientation M 2
  have hmass : (μ.map f : Measure _) H = (μ : Measure _) sosHorizontalMatchingEvent := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply
      hmsosDiagonalMatchingObservation_continuous.measurable
        (physicalPalmCylinder_isClopen (Decoration := PUnit.{1})).2.measurableSet, hx]
  have hbase := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto
    (hL hβ n a b hw) (physicalPalmCylinder_isClopen (Decoration := PUnit.{1}))
  have hjoint := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto
    hQ sosHistoryRecordPalmEvent_isClopen
  have he (k : ℕ) : sosHistoryVolumeJointLaw (n := n k) (a := a k) (b := b k) β hβ o E =
      sosPhysicalDiagonalLaw (n := n k) (Θ₁ := a k) (Θ₂ := b k) β hβ
        (fun _ => PUnit.unit) H := by
    apply ENNReal.coe_injective
    simp only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    let g (q : PhysicalSosDiagonalOrbit (n k) (a k) (b k)) :=
      sosPhysicalHistoryVolumeObservation β o ((sosPhysicalDiagonalHistoryEquiv (n k) (a k) (b k)).symm q)
    let P := sosPhysicalDiagonalMeasure β g
    let F := (fun x : SosHistoryJointData => (x.1, (PUnit.unit : PUnit.{1})))
    have hF : Measurable F := measurable_fst.prodMk measurable_const
    change (P.map sosHistoryJointRecordEquiv) E =
      sosPhysicalDiagonalMeasure β (fun _ => PUnit.unit) H
    have hf := sosPhysicalDiagonalMeasure_map_decoration β g (fun _ => PUnit.unit)
      (measurable_const : Measurable (fun _ : Finset HexVertex → SosPlanarHistoryObservation =>
        (PUnit.unit : PUnit.{1})))
    change P.map F = sosPhysicalDiagonalMeasure β (fun _ => PUnit.unit) at hf
    rw [← hf, Measure.map_apply sosHistoryJointRecordEquiv.measurable
      sosHistoryRecordPalmEvent_isClopen.2.measurableSet, Measure.map_apply hF
        (physicalPalmCylinder_isClopen (Decoration := PUnit.{1})).2.measurableSet]
    rfl
  have hEq := tendsto_nhds_unique (hjoint.congr he) hbase
  change 0 < Q E
  rw [hEq]
  apply ENNReal.coe_pos.mp
  rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hmass,
    ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact ENNReal.coe_pos.mpr (sosHorizontalMatchingEvent_positive L)

/-- The winding-independent product limit also gives the conditioned
SOS history law on the positive horizontal-face cylinder. -/
theorem sosHistoryVolumePalmLimit_of_cylinderTV {β θ₁ θ₂ : ℝ} (hβ : 0 < β)
    (L : StationaryErgodicLozengeLaw) (hL : SosDiagonalReferenceLimit β θ₁ θ₂ L)
    (o : DiagonalPoint) (n a b : ℕ → ℕ+) (hw : HmsosWindingsConverge n a b θ₁ θ₂)
    (Q : ProbabilityMeasure SosHistoryJointRecord)
    (hQ : ∀ I : Finset SosHistoryJointIndex, Tendsto (fun k =>
      jointLimitTV (((sosHistoryVolumeJointLaw (n := n k) (a := a k) (b := b k) β hβ o :
        Measure SosHistoryJointRecord)).map I.restrict) ((Q : Measure _).map I.restrict))
      atTop (𝓝 0)) :
    Tendsto (fun k => conditionProbabilityMeasure
      (sosHistoryVolumeJointLaw (n := n k) (a := a k) (b := b k) β hβ o) sosHistoryRecordPalmEvent)
      atTop (𝓝 (conditionProbabilityMeasure Q sosHistoryRecordPalmEvent)) := by
  have h := sosHistoryCode_tendsto_of_cylinderTV hQ
  exact tendsto_conditionProbabilityMeasure_of_tendsto h _ sosHistoryRecordPalmEvent_isClopen
    (sosHistoryRecordPalmEvent_positive_of_source hβ L hL o n a b hw Q h)

end
end TiltedIsing.Impl.Transfer
end
