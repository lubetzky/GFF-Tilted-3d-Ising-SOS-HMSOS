-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryPalmColumn
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryLimitAssembly
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitErgodicity

/-! # Event comparison on the actual finite SOS Palm law -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped ENNReal
noncomputable section

/-- Horizontal-face restriction commutes with the record indexing
equivalence, with the exact finite Palm mass. -/
theorem sosHistoryVolumeJointLaw_palm_map
    {n a b : ℕ+} {β : ℝ} (hβ : 0 < β) (o : DiagonalPoint) :
    ((conditionProbabilityMeasure
      (sosHistoryVolumeJointDataLaw (n := n) (a := a) (b := b) β hβ o)
      (physicalPalmCylinder (Finset HexVertex → SosPlanarHistoryObservation)) :
      Measure SosHistoryJointData).map sosHistoryJointRecordEquiv) =
      (conditionProbabilityMeasure (sosHistoryVolumeJointLaw (n := n) (a := a) (b := b) β hβ o)
        sosHistoryRecordPalmEvent : Measure SosHistoryJointRecord) := by
  let P := sosHistoryVolumeJointDataLaw (n := n) (a := a) (b := b) β hβ o
  let T := sosHistoryJointRecordEquiv
  let A := physicalPalmCylinder (Finset HexVertex → SosPlanarHistoryObservation)
  let B := sosHistoryRecordPalmEvent
  have hB : MeasurableSet B := sosHistoryRecordPalmEvent_isClopen.2.measurableSet
  have hpre : T ⁻¹' B = A := rfl
  have hmass : (P : Measure SosHistoryJointData) A =
      ENNReal.ofReal (physicalSosPalmProbability β n a b) :=
    sosPhysicalDiagonalMeasure_palm_mass β hβ _
  have hpos : 0 < P A := by
    apply ENNReal.coe_pos.mp
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hmass]
    exact ENNReal.ofReal_pos.mpr (physicalSosPalm_probability β hβ n a b).2
  have hm : (P.map T : Measure SosHistoryJointRecord) B = (P : Measure SosHistoryJointData) A := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply T.measurable hB, hpre]
  have hpos' : 0 < P.map T B := by
    apply ENNReal.coe_pos.mp
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hm,
      ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact ENNReal.coe_pos.mpr hpos
  change ((conditionProbabilityMeasure P A : Measure SosHistoryJointData).map T) =
    (conditionProbabilityMeasure (P.map T) B : Measure SosHistoryJointRecord)
  rw [hmsosConditionMeasure_eq P A hpos, hmsosConditionMeasure_eq (P.map T) B hpos',
    hm, Measure.map_smul _ T.measurable.aemeasurable, ProbabilityMeasure.toMeasure_map]
  congr 1
  ext E hE
  rw [Measure.map_apply T.measurable hE, Measure.restrict_apply (T.measurable hE),
    Measure.restrict_apply hE, Measure.map_apply T.measurable (hE.inter hB),
    Set.preimage_inter, hpre]

/-- Event comparison on the same normalized finite Gibbs atoms.
The exceptional set is read in the coded Palm law. -/
theorem sosHistoryPalm_readout_eventError_of_agreement
    {n a b : ℕ+} {β : ℝ} (hβ : 0 < β) (o : DiagonalPoint)
    (bad : Set SosHistoryJointRecord) (hbad : MeasurableSet bad)
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
    (read : SosHistoryJointRecord → X) (actual : SosMarkedColumnData → X)
    (hr : Measurable read) (ha : Measurable actual)
    (hgood : ∀ S : PhysicalSosRoot n a b,
      let obs := fun q : PhysicalSosDiagonalOrbit n a b =>
        sosPhysicalHistoryVolumeObservation β o ((sosPhysicalDiagonalHistoryEquiv n a b).symm q)
      let x := sosHistoryJointRecordEquiv (sosPhysicalRootDiagonalObservation obs S)
      x ∉ bad →
        read x = actual (sosPhysicalRootDiagonalObservation sosMarkedColumnObservation S))
    (E : Set X) (hE : MeasurableSet E) :
    let P := (conditionProbabilityMeasure (sosHistoryVolumeJointLaw (n := n) (a := a) (b := b)
      β hβ o) sosHistoryRecordPalmEvent : Measure SosHistoryJointRecord)
    let Q := (conditionProbabilityMeasure (sosPhysicalDiagonalLaw (n := n) (Θ₁ := a) (Θ₂ := b)
      β hβ sosMarkedColumnObservation) (physicalPalmCylinder SosMarkedColumnReadout) :
        Measure SosMarkedColumnData)
    |(P.map read).real E - (Q.map actual).real E| ≤
      P.real bad := by
  intro P Q
  let A := PhysicalSosRoot n a b
  let : MeasurableSpace A := ⊤
  let : DiscreteMeasurableSpace A := ⟨fun _ => trivial⟩
  let Z := ENNReal.ofReal (physicalSosAtomPartition β n a b)
  let μ : Measure A := Z⁻¹ • Measure.sum (fun S : A =>
    ENNReal.ofReal (physicalSosAtomWeight β n a b S) • Measure.dirac S)
  let obs (q : PhysicalSosDiagonalOrbit n a b) :=
    sosPhysicalHistoryVolumeObservation β o ((sosPhysicalDiagonalHistoryEquiv n a b).symm q)
  let T := sosHistoryJointRecordEquiv
  let f (S : A) := T (sosPhysicalRootDiagonalObservation obs S)
  let g (S : A) := sosPhysicalRootDiagonalObservation sosMarkedColumnObservation S
  have hf : Measurable f := fun _ _ => trivial
  have hg : Measurable g := fun _ _ => trivial
  have hp : μ.map f = P := by
    change μ.map f = (conditionProbabilityMeasure
      (sosHistoryVolumeJointLaw (n := n) (a := a) (b := b) β hβ o)
      sosHistoryRecordPalmEvent : Measure SosHistoryJointRecord)
    rw [← sosHistoryVolumeJointLaw_palm_map hβ o]
    change μ.map (T ∘ sosPhysicalRootDiagonalObservation obs) =
      ((conditionProbabilityMeasure (sosPhysicalDiagonalLaw β hβ obs)
        (physicalPalmCylinder _) : Measure SosHistoryJointData).map T)
    have hobs : Measurable (sosPhysicalRootDiagonalObservation obs : A → SosHistoryJointData) :=
      fun _ _ => trivial
    rw [← Measure.map_map T.measurable hobs, sosPhysicalConditionedDiagonalMeasure_eq]
    simp only [μ, Measure.map_smul _ hobs.aemeasurable, Measure.map_sum hobs.aemeasurable,
      Measure.map_dirac' hobs]
    rfl
  have hq : μ.map g = Q := by
    change μ.map g =
      (conditionProbabilityMeasure (sosPhysicalDiagonalLaw β hβ sosMarkedColumnObservation)
        (physicalPalmCylinder SosMarkedColumnReadout) : Measure SosMarkedColumnData)
    rw [sosPhysicalConditionedDiagonalMeasure_eq]
    simp only [μ, Measure.map_smul _ hg.aemeasurable, Measure.map_sum hg.aemeasurable,
      Measure.map_dirac' hg] <;> rfl
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mp
    (hp.symm ▸ inferInstanceAs (IsProbabilityMeasure P))
  have hsame : ∀ᵐ S ∂μ, S ∉ f ⁻¹' bad → (read ∘ f) S = (actual ∘ g) S :=
    ae_of_all _ hgood
  have he := sosHistoryWindow_eventDifference_le_of_ae_agreement μ (read ∘ f) (actual ∘ g)
    (hr.comp hf) (ha.comp hg) (f ⁻¹' bad) (hf hbad) hsame E hE
  rwa [← Measure.map_map hr hf, ← Measure.map_map ha hg, ← map_measureReal_apply hf hbad, hp, hq] at he

/-- A physical Palm event and its coded readout differ in mass by at
most the actual chart-failure probability. The two events are compared
on the same physical Gibbs atoms, with the original conditional weights. -/
theorem sosHistoryPalm_finiteReadout_eventError
    {n a b : ℕ+} {β : ℝ} (hβ : 0 < β) (o : DiagonalPoint)
    (W : Finset HexVertex) {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
    (read : SosHistoryJointRecord → X) (actual : SosMarkedColumnData → X)
    (hr : Measurable read) (ha : Measurable actual)
    (hgood : ∀ S : PhysicalSosRoot n a b,
      let obs := fun q : PhysicalSosDiagonalOrbit n a b =>
        sosPhysicalHistoryVolumeObservation β o ((sosPhysicalDiagonalHistoryEquiv n a b).symm q)
      let x := sosHistoryJointRecordEquiv (sosPhysicalRootDiagonalObservation obs S)
      x (Sum.inr W) ≠ SosPlanarHistoryObservation.failed →
        read x = actual (sosPhysicalRootDiagonalObservation sosMarkedColumnObservation S))
    (E : Set X) (hE : MeasurableSet E) :
    let P := (conditionProbabilityMeasure (sosHistoryVolumeJointLaw (n := n) (a := a) (b := b)
      β hβ o) sosHistoryRecordPalmEvent : Measure SosHistoryJointRecord)
    let Q := (conditionProbabilityMeasure (sosPhysicalDiagonalLaw (n := n) (Θ₁ := a) (Θ₂ := b)
      β hβ sosMarkedColumnObservation) (physicalPalmCylinder SosMarkedColumnReadout) :
        Measure SosMarkedColumnData)
    |(P.map read).real E - (Q.map actual).real E| ≤
      P.real {x | x (Sum.inr W) = SosPlanarHistoryObservation.failed} :=
  sosHistoryPalm_readout_eventError_of_agreement hβ o
    {x | x (Sum.inr W) = SosPlanarHistoryObservation.failed}
    ((measurable_pi_apply (Sum.inr W)) (measurableSet_singleton _)) read actual hr ha hgood E hE

/-- The actual physical Palm readout has the same limiting event
probabilities as a continuous finite chart decoder once their
atom-level agreement is known off the vanishing chart-failure event. -/
theorem sosHistoryPalm_finiteReadout_tendsto_of_atoms
    {β θ₁ θ₂ : ℝ} {hβ : 0 < β} (hR : 2 ≤ historyRadius β)
    {L : StationaryErgodicLozengeLaw} (hL : SosDiagonalReferenceLimit β θ₁ θ₂ L)
    {o : DiagonalPoint} {Q : ProbabilityMeasure SosHistoryJointRecord}
    (hQ : SosHistoryJointPalmLimitAt β θ₁ θ₂ hβ L o Q)
    (n a b : ℕ → ℕ+) (hw : HmsosWindingsConverge n a b θ₁ θ₂)
    (W : Finset HexVertex) {X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [Countable X]
    (read : SosHistoryJointRecord → X) (actual : SosMarkedColumnData → X)
    (hr : Continuous read) (ha : Measurable actual)
    (hgood : ∀ᶠ j in atTop, ∀ S : PhysicalSosRoot (n j) (a j) (b j),
      let obs := fun q : PhysicalSosDiagonalOrbit (n j) (a j) (b j) =>
        sosPhysicalHistoryVolumeObservation β o ((sosPhysicalDiagonalHistoryEquiv (n j) (a j) (b j)).symm q)
      let x := sosHistoryJointRecordEquiv (sosPhysicalRootDiagonalObservation obs S)
      x (Sum.inr W) ≠ SosPlanarHistoryObservation.failed →
        read x = actual (sosPhysicalRootDiagonalObservation sosMarkedColumnObservation S))
    (E : Set X) :
    Tendsto (fun j =>
      ((conditionProbabilityMeasure (sosPhysicalDiagonalLaw (n := n j) (Θ₁ := a j) (Θ₂ := b j)
        β hβ sosMarkedColumnObservation) (physicalPalmCylinder SosMarkedColumnReadout) :
          Measure SosMarkedColumnData).map actual).real E)
      atTop (𝓝 (((conditionProbabilityMeasure Q sosHistoryRecordPalmEvent :
        Measure SosHistoryJointRecord).map read).real E)) := by
  have hF := sosHistoryPalm_chartFailure_tendsto hR hL hQ n a b hw W
  let P (j : ℕ) := conditionProbabilityMeasure
    (sosHistoryVolumeJointLaw (n := n j) (a := a j) (b := b j) β hβ o) sosHistoryRecordPalmEvent
  let Qp := conditionProbabilityMeasure Q sosHistoryRecordPalmEvent
  let A (j : ℕ) := (conditionProbabilityMeasure
    (sosPhysicalDiagonalLaw (n := n j) (Θ₁ := a j) (Θ₂ := b j) β hβ sosMarkedColumnObservation)
    (physicalPalmCylinder SosMarkedColumnReadout) : Measure SosMarkedColumnData).map actual
  let C : Set SosHistoryJointRecord := read ⁻¹' E
  have hE : MeasurableSet E := (isOpen_discrete E).measurableSet
  have hc : IsClopen C := (isClopen_discrete E).preimage hr
  have ht := ENNReal.tendsto_coe.mpr (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto
    (hQ.palmConverges n a b hw) hc)
  simp only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at ht
  have ht' : Tendsto (fun j => ((P j : Measure SosHistoryJointRecord).map read).real E) atTop
      (𝓝 (((Qp : Measure SosHistoryJointRecord).map read).real E)) := by
    simp only [map_measureReal_apply hr.measurable hE]
    exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp ht
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hε' : 0 < ε / 2 := by positivity
  filter_upwards [hgood, (Metric.tendsto_nhds.1 hF) (ε/2) hε',
    (Metric.tendsto_nhds.1 ht') (ε/2) hε'] with j hj hfj htj
  have he := sosHistoryPalm_finiteReadout_eventError hβ o W read actual hr.measurable ha hj E hE
  change |((P j : Measure SosHistoryJointRecord).map read).real E - (A j).real E| ≤ _ at he
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hfj
  have hd : dist ((A j).real E) (((P j : Measure SosHistoryJointRecord).map read).real E) < ε / 2 := by
    rw [Real.dist_eq, abs_sub_comm]
    exact he.trans_lt hfj
  exact (dist_triangle _ _ _).trans_lt (by linarith)

/-- A measurable Palm readout can be approximated by continuous
readouts on clopen sets of arbitrarily high limiting probability.
Exact agreement with the actual atoms is only needed on these sets. -/
theorem sosHistoryPalm_readout_limit_of_clopenApproximations
    {β : ℝ} (hβ : 0 < β) (o : DiagonalPoint) (n a b : ℕ → ℕ+)
    (Q : ProbabilityMeasure SosHistoryJointRecord)
    (hQ : SosHistoryPalmConverges β hβ o n a b Q)
    {X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [Countable X]
    (read : SosHistoryJointRecord → X) (actual : SosMarkedColumnData → X)
    (hr : Measurable read) (ha : Measurable actual)
    (happrox : ∀ δ : ℝ, 0 < δ → ∃ (U : Set SosHistoryJointRecord) (read' : SosHistoryJointRecord → X),
      IsClopen U ∧ Continuous read' ∧
      (conditionProbabilityMeasure Q sosHistoryRecordPalmEvent : Measure SosHistoryJointRecord).real Uᶜ < δ ∧
      (∀ x ∈ U, read' x = read x) ∧
      ∀ᶠ j in atTop, ∀ S : PhysicalSosRoot (n j) (a j) (b j),
        let obs (q : PhysicalSosDiagonalOrbit (n j) (a j) (b j)) :=
          sosPhysicalHistoryVolumeObservation β o ((sosPhysicalDiagonalHistoryEquiv (n j) (a j) (b j)).symm q)
        let x := sosHistoryJointRecordEquiv (sosPhysicalRootDiagonalObservation obs S)
        x ∈ U → read' x = actual (sosPhysicalRootDiagonalObservation sosMarkedColumnObservation S))
    (E : Set X) :
    Tendsto (fun j =>
      ((conditionProbabilityMeasure (sosPhysicalDiagonalLaw (n := n j) (Θ₁ := a j) (Θ₂ := b j)
        β hβ sosMarkedColumnObservation) (physicalPalmCylinder SosMarkedColumnReadout) :
          Measure SosMarkedColumnData).map actual).real E)
      atTop (𝓝 (((conditionProbabilityMeasure Q sosHistoryRecordPalmEvent :
        Measure SosHistoryJointRecord).map read).real E)) := by
  let P (j : ℕ) := conditionProbabilityMeasure
    (sosHistoryVolumeJointLaw (n := n j) (a := a j) (b := b j) β hβ o) sosHistoryRecordPalmEvent
  let ν := conditionProbabilityMeasure Q sosHistoryRecordPalmEvent
  let μ (j : ℕ) := (conditionProbabilityMeasure
    (sosPhysicalDiagonalLaw (n := n j) (Θ₁ := a j) (Θ₂ := b j) β hβ sosMarkedColumnObservation)
    (physicalPalmCylinder SosMarkedColumnReadout) : Measure SosMarkedColumnData).map actual
  have hE : MeasurableSet E := (isOpen_discrete E).measurableSet
  have hmass (V : Set SosHistoryJointRecord) (hV : IsClopen V) :
      Tendsto (fun j => (P j : Measure SosHistoryJointRecord).real V) atTop
        (𝓝 ((ν : Measure SosHistoryJointRecord).real V)) := by
    have ht := ENNReal.tendsto_coe.mpr
      (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hQ hV)
    simp only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at ht
    exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp ht
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := ε / 8
  have hδ : 0 < δ := by positivity
  obtain ⟨U,read',hU,hr',hν,he,hj⟩ := happrox δ hδ
  have hcut := hmass (read' ⁻¹' E) ((isClopen_discrete E).preimage hr')
  simp_rw [← map_measureReal_apply hr'.measurable hE] at hcut
  have hsmall := (hmass Uᶜ hU.compl).eventually (Iio_mem_nhds (show
    (ν : Measure SosHistoryJointRecord).real Uᶜ < 2 * δ by linarith))
  have hlim := sosHistoryWindow_eventDifference_le_of_ae_agreement (ν : Measure SosHistoryJointRecord)
    read' read hr'.measurable hr Uᶜ hU.compl.2.measurableSet
    (ae_of_all _ (fun x hx => he x (not_not.mp hx))) E hE
  filter_upwards [hj, hsmall, (Metric.tendsto_nhds.1 hcut) δ hδ] with j hj hsmallj hcutj
  have hbound := sosHistoryPalm_readout_eventError_of_agreement hβ o Uᶜ hU.compl.2.measurableSet
    read' actual hr'.measurable ha (fun S hs => hj S (not_not.mp hs)) E hE
  dsimp only at hbound
  have h₁ : dist ((μ j).real E) (((P j : Measure SosHistoryJointRecord).map read').real E) ≤
      (P j : Measure SosHistoryJointRecord).real Uᶜ := by
    rw [Real.dist_eq, abs_sub_comm]
    exact hbound
  have h₂ : dist (((ν : Measure SosHistoryJointRecord).map read').real E)
      (((ν : Measure SosHistoryJointRecord).map read).real E) ≤ (ν : Measure SosHistoryJointRecord).real Uᶜ := by
    rw [Real.dist_eq]
    exact hlim
  change dist ((μ j).real E) (((ν : Measure SosHistoryJointRecord).map read).real E) < ε
  exact (dist_triangle4 _ (((P j : Measure SosHistoryJointRecord).map read').real E)
    (((ν : Measure SosHistoryJointRecord).map read').real E) _).trans_lt
    (by change (P j : Measure SosHistoryJointRecord).real Uᶜ < 2 * δ at hsmallj
        dsimp [δ] at *
        linarith)

end
end TiltedIsing.Impl.Transfer
end
