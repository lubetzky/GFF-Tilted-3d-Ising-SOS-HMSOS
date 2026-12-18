-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryLocalLimits
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWindingsInstance

/-! # The joint SOS reference and history code law

Finite-dimensional laws of the growing-chart SOS observation extend to
one countable product law. Each finite collection of queried windows
comes from the single complete list in their union on the event that
this list fits the chosen chart.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical ENNReal
noncomputable section

/-- Both reference-edge queries and finite triangle-window queries are
coordinates of the SOS product law. -/
abbrev SosHistoryJointIndex := (HexVertex × HexVertex) ⊕ Finset HexVertex

/-- The reference coordinates are Boolean, and each window reports its
complete finite list of normalized component histories. -/
abbrev SosHistoryJointValue : SosHistoryJointIndex → Type
  | Sum.inl _ => Bool
  | Sum.inr _ => SosPlanarHistoryObservation

instance (i : SosHistoryJointIndex) : Countable (SosHistoryJointValue i) := by
  cases i <;> infer_instance
instance (i : SosHistoryJointIndex) : Nonempty (SosHistoryJointValue i) := by
  cases i <;> infer_instance
instance (i : SosHistoryJointIndex) : TopologicalSpace (SosHistoryJointValue i) := by
  cases i <;> infer_instance
instance (i : SosHistoryJointIndex) : DiscreteTopology (SosHistoryJointValue i) := by
  cases i <;> infer_instance
instance (i : SosHistoryJointIndex) : MeasurableSpace (SosHistoryJointValue i) := by
  cases i <;> infer_instance
instance (i : SosHistoryJointIndex) : DiscreteMeasurableSpace (SosHistoryJointValue i) := by
  cases i <;> infer_instance

/-- The shared source reference and history record of all finite windows. -/
abbrev SosHistoryJointRecord := ∀ i, SosHistoryJointValue i

/-- The same data with tiling and history coordinates separated. -/
abbrev SosHistoryJointData :=
  PhysicalPalmDiagonalData (Finset HexVertex → SosPlanarHistoryObservation)

/-- Collect the two families in one countable product. -/
def sosHistoryJointRecordEquiv : SosHistoryJointData ≃ᵐ SosHistoryJointRecord :=
  (MeasurableEquiv.sumPiEquivProdPi SosHistoryJointValue).symm

/-- Actual diagonal law decorated by the complete history queries in
the volume-selected charts. -/
def sosHistoryVolumeJointDataLaw {n a b : ℕ+} (β : ℝ) (hβ : 0 < β) (o : DiagonalPoint) :
    ProbabilityMeasure SosHistoryJointData :=
  sosPhysicalDiagonalLaw β hβ
    (fun q => sosPhysicalHistoryVolumeObservation β o ((sosPhysicalDiagonalHistoryEquiv n a b).symm q))

/-- The actual volume law in the product indexing. -/
def sosHistoryVolumeJointLaw {n a b : ℕ+} (β : ℝ) (hβ : 0 < β) (o : DiagonalPoint) :
    ProbabilityMeasure SosHistoryJointRecord :=
  (sosHistoryVolumeJointDataLaw (n := n) (a := a) (b := b) β hβ o).map sosHistoryJointRecordEquiv

private def unionQuery (I : Finset SosHistoryJointIndex) : Finset HexVertex :=
  I.toRight.biUnion id

private def readJointWindow (I : Finset SosHistoryJointIndex)
    (x : (I.toLeft → Bool) × SosPlanarHistoryObservation) :
    ∀ i : I, SosHistoryJointValue i.val
  | ⟨Sum.inl e, he⟩ => x.1 ⟨e, Finset.mem_toLeft.mpr he⟩
  | ⟨Sum.inr A, _⟩ => sosRestrictPlanarHistoryObservation A x.2

/-- Read a finite reference record and a whole history window. -/
def selectJointWindow (A : Finset HexVertex)
    (C : Finset (HexVertex × HexVertex)) (x : SosHistoryJointData) :
    (C → Bool) × SosPlanarHistoryObservation := (C.restrict x.1, x.2 A)

theorem selectJointWindow_measurable (A : Finset HexVertex)
    (C : Finset (HexVertex × HexVertex)) : Measurable (selectJointWindow A C) :=
  ((Finset.measurable_restrict C).comp measurable_fst).prodMk
    ((measurable_pi_apply A).comp measurable_snd)

/-- The finite SOS history window law is an exact marginal of the
common decorated volume law. -/
theorem sosHistoryVolumeWindowLaw_eq_map {n a b : ℕ+}
    (β : ℝ) (hβ : 0 < β) (o : DiagonalPoint)
    (A : Finset HexVertex) (C : Finset (HexVertex × HexVertex)) :
    sosHistoryVolumeWindowLaw (n := n) (a := a) (b := b) β hβ o A C =
      (sosHistoryVolumeJointDataLaw (n := n) (a := a) (b := b) β hβ o : Measure _).map
        (selectJointWindow A C) := by
  let f (q : PhysicalSosDiagonalOrbit n a b) :=
    sosPhysicalHistoryVolumeObservation β o ((sosPhysicalDiagonalHistoryEquiv n a b).symm q)
  have he := sosPhysicalDiagonalMeasure_map_decoration β f (fun x => x A) (measurable_pi_apply A)
  unfold sosHistoryVolumeWindowLaw
  change (sosPhysicalDiagonalMeasure β ((fun x => x A) ∘ f)).map _ =
    (sosPhysicalDiagonalMeasure β f).map _
  let g : PhysicalPalmDiagonalData SosPlanarHistoryObservation → (C → Bool) × SosPlanarHistoryObservation :=
    fun x => (C.restrict x.1, x.2)
  let j : SosHistoryJointData → PhysicalPalmDiagonalData SosPlanarHistoryObservation :=
    fun x => (x.1, x.2 A)
  have hg : Measurable g := ((Finset.measurable_restrict C).comp measurable_fst).prodMk measurable_snd
  have hj : Measurable j := measurable_fst.prodMk ((measurable_pi_apply A).comp measurable_snd)
  change (sosPhysicalDiagonalMeasure β ((fun x => x A) ∘ f)).map g = _
  change (sosPhysicalDiagonalMeasure β f).map j = _ at he
  rw [← he, Measure.map_map hg hj]
  rfl

private theorem sosHistoryVolumeJointWindow_error {n a b : ℕ+}
    (β : ℝ) (hβ : 0 < β) (o : DiagonalPoint) (I : Finset SosHistoryJointIndex)
    (E : Set (∀ i : I, SosHistoryJointValue i.val)) :
    let P := (sosHistoryVolumeJointLaw (n := n) (a := a) (b := b) β hβ o : Measure SosHistoryJointRecord)
    let N := sosHistoryVolumeWindowLaw (n := n) (a := a) (b := b) β hβ o (unionQuery I) I.toLeft
    |(P.map I.restrict).real E - (N.map (readJointWindow I)).real E| ≤
      N.real (Set.univ ×ˢ {SosPlanarHistoryObservation.failed}) := by
  dsimp only
  let A := unionQuery I
  let P := (sosHistoryVolumeJointDataLaw (n := n) (a := a) (b := b) β hβ o : Measure SosHistoryJointData)
  let f := I.restrict ∘ sosHistoryJointRecordEquiv
  let g := readJointWindow I ∘ selectJointWindow A I.toLeft
  have hf : Measurable f := (Finset.measurable_restrict I).comp sosHistoryJointRecordEquiv.measurable
  have hg : Measurable g := (measurable_of_countable _).comp (selectJointWindow_measurable A I.toLeft)
  let S : Set SosHistoryJointData := {x | x.2 A = SosPlanarHistoryObservation.failed}
  have hS : MeasurableSet S := ((measurable_pi_apply A).comp measurable_snd) (measurableSet_singleton _)
  have hT : MeasurableSet {x | x ∉ S → f x = g x} := by
    have he : {x | x ∉ S → f x = g x} = S ∪ {x | f x = g x} := by
      ext x
      by_cases hx : x ∈ S <;> simp [hx]
    rw [he]
    exact hS.union (measurableSet_eq_fun hf hg)
  have hmatch : ∀ᵐ x ∂P, x ∉ S → f x = g x := by
    apply sosPhysicalDiagonalMeasure_ae_of_atoms _ _ _ hT
    intro q hq
    let p := (sosPhysicalDiagonalHistoryEquiv n a b).symm q
    funext i
    rcases i with ⟨e | W, hi⟩
    · rfl
    · have hW : W ⊆ A := by
        intro x hx
        exact Finset.mem_biUnion.mpr ⟨W, Finset.mem_toRight.mpr hi, hx⟩
      exact (sosPhysicalHistoryVolumeObservation_subwindow_of_successful p hW hq).symm
  have hErr := sosHistoryWindow_eventDifference_le_of_ae_agreement P f g hf hg S hS hmatch
    E MeasurableSet.of_discrete
  have hmap₁ : (sosHistoryVolumeJointLaw (n := n) (a := a) (b := b) β hβ o : Measure _).map I.restrict =
      P.map f := by
    unfold sosHistoryVolumeJointLaw
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (Finset.measurable_restrict I)
      sosHistoryJointRecordEquiv.measurable]
  have hmap₂ : (sosHistoryVolumeWindowLaw (n := n) (a := a) (b := b) β hβ o A I.toLeft).map
      (readJointWindow I) = P.map g := by
    rw [sosHistoryVolumeWindowLaw_eq_map,
      Measure.map_map (measurable_of_countable (readJointWindow I)) (selectJointWindow_measurable A I.toLeft)]
  have hmass : (sosHistoryVolumeWindowLaw (n := n) (a := a) (b := b) β hβ o A I.toLeft).real
      (Set.univ ×ˢ {SosPlanarHistoryObservation.failed}) = P.real S := by
    rw [sosHistoryVolumeWindowLaw_eq_map, map_measureReal_apply (selectJointWindow_measurable A I.toLeft)
      (MeasurableSet.univ.prod (measurableSet_singleton _))]
    congr 1
    ext x
    simp [S, selectJointWindow]
  rw [hmap₁, hmap₂, hmass]
  exact hErr

/-- The actual SOS history observation has one projective probability
limit and converges to it in every finite window in total variation,
along every admissible winding. The precise source dependencies used
here are the diagonal reference limit and the annealed locality
statement. -/
theorem sosHistoryVolumeJointLimit_of_source
    (hlocal : SosConditionalLocalityStatement)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β ≥ β₀, ∀ (hβ : 0 < β)
      (L : StationaryErgodicLozengeLaw), SosDiagonalReferenceLimit β θ₁ θ₂ L →
      ∀ o : DiagonalPoint,
      ∃! Q : Measure SosHistoryJointRecord, IsProbabilityMeasure Q ∧
        ∀ n a b : ℕ → ℕ+, HmsosWindingsConverge n a b θ₁ θ₂ →
          ∀ I : Finset SosHistoryJointIndex,
            Tendsto (fun k => jointLimitTV (((sosHistoryVolumeJointLaw
              (n := n k) (a := a k) (b := b k) β hβ o : Measure SosHistoryJointRecord)).map I.restrict)
              (Q.map I.restrict)) atTop (𝓝 0) := by
  obtain ⟨β₀, hβ₀, hwindow⟩ := sosHistoryVolumeWindowLimits_of_source hlocal hθ₁ hθ₂
  refine ⟨β₀, hβ₀, fun β hβge hβ L hL o => ?_⟩
  let S := {p : (ℕ → ℕ+) × (ℕ → ℕ+) × (ℕ → ℕ+) //
      HmsosWindingsConverge p.1 p.2.1 p.2.2 θ₁ θ₂}
  obtain ⟨n, a, b, hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂ hθ₁ hθ₂
  let : Nonempty S := ⟨⟨(n,a,b), hw⟩⟩
  let P (s : S) (k : ℕ) : Measure SosHistoryJointRecord := sosHistoryVolumeJointLaw
    (n := s.val.1 k) (a := s.val.2.1 k) (b := s.val.2.2 k) β hβ o
  let : ∀ s k, IsProbabilityMeasure (P s k) := fun s k =>
    (sosHistoryVolumeJointLaw (n := s.val.1 k) (a := s.val.2.1 k) (b := s.val.2.2 k) β hβ o).property
  have hmarg : ∀ I : Finset SosHistoryJointIndex,
      ∃ M : Measure (∀ i : I, SosHistoryJointValue i.val), IsProbabilityMeasure M ∧
        ∀ s, Tendsto (fun k => jointLimitTV ((P s k).map I.restrict) M) atTop (𝓝 0) := by
    intro I
    let A := unionQuery I
    obtain ⟨ν, ⟨hν, hsuccess, hlim⟩, _⟩ := hwindow β hβge hβ L hL o A I.toLeft
    let f := readJointWindow I
    have hf : Measurable f := measurable_of_countable _
    let := hν
    let : IsProbabilityMeasure (ν.map f) :=
      (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr hν
    refine ⟨ν.map f, inferInstance, ?_⟩
    rintro ⟨⟨n,a,b⟩,hw⟩
    let N (k : ℕ) := sosHistoryVolumeWindowLaw (n := n k) (a := a k) (b := b k) β hβ o A I.toLeft
    have hn := hlim n a b hw
    let : ∀ k, IsProbabilityMeasure ((P ⟨(n,a,b), hw⟩ k).map I.restrict) := fun k =>
      (Measure.isProbabilityMeasure_map_iff (Finset.measurable_restrict I).aemeasurable).mpr inferInstance
    apply jointLimitTV_tendsto_of_atoms
    intro x
    apply (ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) (measure_ne_top _ _)).mp
    have hp : Tendsto (fun k => ((N k).map f).real {x}) atTop (𝓝 ((ν.map f).real {x})) := by
      simp only [map_measureReal_apply hf (measurableSet_singleton x)]
      exact sosHistoryRealEvent_tendsto_of_tv N ν hn (f ⁻¹' {x})
    have hbad : Tendsto (fun k => (N k).real (Set.univ ×ˢ {SosPlanarHistoryObservation.failed}))
        atTop (𝓝 0) := by
      rw [← hsuccess]
      exact sosHistoryRealEvent_tendsto_of_tv N ν hn _
    have he : Tendsto (fun k => (((P ⟨(n,a,b), hw⟩ k).map I.restrict).real {x} -
        ((N k).map f).real {x})) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
        (fun k => by
          rw [Real.dist_eq, sub_zero]
          exact sosHistoryVolumeJointWindow_error (n := n k) (a := a k) (b := b k) β hβ o I {x}) hbad)
    change Tendsto (fun k => ((P ⟨(n,a,b), hw⟩ k).map I.restrict).real {x}) atTop
      (𝓝 ((ν.map f).real {x}))
    simpa only [sub_add_cancel, zero_add] using he.add hp
  obtain ⟨Q, hQ, hu⟩ := sosHistoryCodeLimit_of_marginalLimits P hmarg
  exact ⟨Q, ⟨hQ.1, fun n a b hw => hQ.2 ⟨(n,a,b), hw⟩⟩,
    fun R hR => hu R ⟨hR.1, fun s => hR.2 s.val.1 s.val.2.1 s.val.2.2 s.property⟩⟩

end
end TiltedIsing.Impl.Transfer
end
