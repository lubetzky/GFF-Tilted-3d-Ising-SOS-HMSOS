-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryPalmLimit

/-! # Simultaneous success and restriction of the limiting SOS lists -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Sos.Overlap.TypeGas
open scoped Classical ENNReal
noncomputable section

local instance sosHistoryLimitSupportInstance1 (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _

/-- A successfully coded list comes from a compatible family of finite
 planar histories at one reference. -/
def SosPlanarHistoryObservation.IsRealizable (β : ℝ) (x : SosPlanarHistoryObservation) : Prop :=
  ∃ (Ω : Finset (HexVertex × HexVertex)) (φ : PlanarFootprintReference)
    (_ : (Ω : Set _) ⊆ φ.tiling) (d : SosPlanarWindowHistory φ β Ω),
      x = SosPlanarHistoryObservation.ofCodes
        ((Finset.univ : Finset ↥d.1.val).image
          (fun P => (sosPlanarHistoryCode P.val (d.2 P).val).normalize φ))

/-- Every successful actual observation contains only finite planar
history components, with the complete two-stage compatibility data. -/
theorem SosPhysicalRadiusHistoryChart.completeObservation_isRealizable
    {n a b : ℕ+} {β ρ : ℝ} {o : DiagonalPoint}
    {φ : PeriodicTorusSurface n a b} (hφ : IsMonotoneSurface φ.val)
    (B : SosEnlargedCoefficientScales n a b β) (C : SosPhysicalRadiusHistoryChart φ β ρ o)
    (A : Finset HexVertex) (q : twoStepHistory n a b φ hφ)
    (h : C.completeObservation hφ B A q ≠ SosPlanarHistoryObservation.failed) :
    (C.completeObservation hφ B A q).IsRealizable β := by
  let F := SosPhysicalRadiusHistoryChart.observeFamily hφ B (sosHistory_overlapGasEquiv B φ hφ q) A
  have hf : (F.val : Set (sosOverlapGasCarrier B φ hφ).Carrier) ⊆
      sosAllowedComponentTypes B φ hφ (C.tiles.image (projectPeriodicTile n a b)) := by
    intro d hd
    by_contra hb
    exact h ((C.completeObservation_eq_none_iff hφ B A q).mpr ⟨d, hd, hb⟩)
  let X : C.AllowedFamily hφ B := ⟨F, hf⟩
  change (C.normalizedObservation hφ B X.val.val).IsRealizable β
  unfold SosPhysicalRadiusHistoryChart.normalizedObservation
  rw [sosPhysicalChartHistoryObservation_of_allowed B φ hφ C.tiles C.inReference o (ρ+1)
    C.tileMargin C.bounded C.geometry C.box C.large X]
  let E := sosPhysicalRestrictedHistoryChartEquiv B φ hφ C.tiles C.inReference o (ρ+1)
    C.tileMargin C.bounded
  let lift := C.geometry.windowCollectionEquiv φ hφ B C.tiles C.inReference C.box o (ρ+1)
    C.bounded C.large
  let hΩ : ∃ φ : PlanarFootprintReference, (C.tiles : Set _) ⊆ φ.tiling :=
    ⟨planarHistory_reference φ hφ, C.inReference⟩
  let d := sosPlanarWindowCanonicalEquiv (planarHistory_reference φ hφ) β B.radiusLower
    C.tiles C.inReference hΩ (lift.symm (E.symm X))
  refine ⟨C.tiles, sosPlanarWindowReference C.tiles hΩ, Classical.choose_spec hΩ, d, ?_⟩
  change SosPlanarHistoryObservation.ofCodes
      ((Finset.univ.image (fun P : ↥d.1.val => sosPlanarHistoryCode P.val (d.2 P).val)).image
        (SosPlanarHistoryCode.normalize (sosPlanarWindowReference C.tiles hΩ))) = _
  rw [Finset.image_image]
  rfl

/-- The actual growing observation is realizable whenever it succeeds. -/
theorem sosPhysicalHistoryVolumeObservation_isRealizable {n a b : ℕ+} {β : ℝ}
    {o : DiagonalPoint} (p : SosPhysicalDiagonalHistory n a b) (A : Finset HexVertex)
    (h : sosPhysicalHistoryVolumeObservation β o p A ≠ SosPlanarHistoryObservation.failed) :
    (sosPhysicalHistoryVolumeObservation β o p A).IsRealizable β := by
  let R := sosPhysicalHistoryVolumeRadius n a b β o
  unfold sosPhysicalHistoryVolumeObservation at h ⊢
  dsimp only at h ⊢
  by_cases hB : Nonempty (SosEnlargedCoefficientScales n a b β)
  · rw [dite_eq_left hB] at h ⊢
    by_cases hC : Nonempty (SosPhysicalHistoryChartSystem n a b β R o)
    · rw [dite_eq_left hC] at h ⊢
      by_cases hA : ∀ x ∈ A, periodDistance true (triangleCenter x) o ≤ (R : ℝ) + 1
      · rw [ite_eq_left hA] at h ⊢
        exact SosPhysicalRadiusHistoryChart.completeObservation_isRealizable _ _ _ _ _ h
      · rw [ite_eq_right hA] at h
        exact (h rfl).elim
    · rw [dite_eq_right hC] at h
      exact (h rfl).elim
  · rw [dite_eq_right hB] at h
    exact (h rfl).elim

/-- Every window in this record has an actual finite planar realization,
and larger observations restrict to the smaller lists. -/
def SosHistoryJointRecord.HasCoherentLists (β : ℝ) (x : SosHistoryJointRecord) : Prop :=
  (∀ A : Finset HexVertex, x (Sum.inr A) ≠ SosPlanarHistoryObservation.failed ∧
    (x (Sum.inr A)).IsRealizable β) ∧
  ∀ (A W : Finset HexVertex), A ⊆ W →
    sosRestrictPlanarHistoryObservation A (x (Sum.inr W)) = x (Sum.inr A)

private theorem sosHistoryVolumeJointLaw_failure_tendsto
    {β : ℝ} (hβ : 0 < β) (o : DiagonalPoint)
    (n a b : ℕ → ℕ+) (A : Finset HexVertex)
    (hfail : Tendsto (fun k => (sosHistoryVolumeWindowLaw (n := n k) (a := a k) (b := b k)
      β hβ o A ∅).real (Set.univ ×ˢ {SosPlanarHistoryObservation.failed})) atTop (𝓝 0)) :
    Tendsto (fun k => (sosHistoryVolumeJointLaw (n := n k) (a := a k) (b := b k) β hβ o :
      Measure SosHistoryJointRecord).real {x | x (Sum.inr A) = SosPlanarHistoryObservation.failed})
      atTop (𝓝 0) := by
  apply hfail.congr
  intro k
  rw [sosHistoryVolumeWindowLaw_eq_map, map_measureReal_apply (selectJointWindow_measurable A ∅)
    (MeasurableSet.univ.prod (measurableSet_singleton _))]
  unfold sosHistoryVolumeJointLaw
  have hf : MeasurableSet ({x | x (Sum.inr A) = SosPlanarHistoryObservation.failed} :
      Set SosHistoryJointRecord) := (measurable_pi_apply (Sum.inr A)) (measurableSet_singleton _)
  rw [ProbabilityMeasure.toMeasure_map, map_measureReal_apply sosHistoryJointRecordEquiv.measurable hf]
  congr 1
  ext x
  simp [selectJointWindow]
  rfl

/-- The zero failure marginals and the actual finite-volume restriction
rule give one common almost-sure event of finite planar realizations
and consistent nested lists. -/
theorem sosHistoryJointLimit_coherent_of_windowLimits
    {β : ℝ} (hβ : 0 < β) (o : DiagonalPoint)
    (n a b : ℕ → ℕ+) (Q : ProbabilityMeasure SosHistoryJointRecord)
    (hQ : Tendsto (fun k => sosHistoryVolumeJointLaw (n := n k) (a := a k) (b := b k) β hβ o)
      atTop (𝓝 Q))
    (hfail : ∀ A : Finset HexVertex, Tendsto (fun k =>
      (sosHistoryVolumeWindowLaw (n := n k) (a := a k) (b := b k) β hβ o A ∅).real
        (Set.univ ×ˢ {SosPlanarHistoryObservation.failed})) atTop (𝓝 0)) :
    ∀ᵐ x ∂(Q : Measure SosHistoryJointRecord), x.HasCoherentLists β := by
  let P (k : ℕ) : ProbabilityMeasure SosHistoryJointRecord :=
    sosHistoryVolumeJointLaw (n := n k) (a := a k) (b := b k) β hβ o
  let F (A : Finset HexVertex) : Set SosHistoryJointRecord :=
    {x | x (Sum.inr A) = SosPlanarHistoryObservation.failed}
  have hF (A : Finset HexVertex) : Tendsto (fun k => (P k : Measure _).real (F A))
      atTop (𝓝 0) := sosHistoryVolumeJointLaw_failure_tendsto hβ o n a b A (hfail A)
  have hz (A : Finset HexVertex) (E : Set SosHistoryJointRecord) (hE : IsClopen E)
      (hbound : ∀ k, (P k : Measure _).real E ≤ (P k : Measure _).real (F A)) :
      (Q : Measure SosHistoryJointRecord) E = 0 := by
    have ht := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hQ hE
    have he := ENNReal.tendsto_coe.mpr ht
    simp only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at he
    have hr := (ENNReal.continuousAt_toReal (measure_ne_top (Q : Measure SosHistoryJointRecord) E)).tendsto.comp he
    have hn := le_of_tendsto_of_tendsto' hr (hF A) hbound
    exact (ENNReal.toReal_eq_zero_iff _ |>.mp (le_antisymm hn ENNReal.toReal_nonneg)).resolve_right
      (measure_ne_top _ _)
  have hatoms (E : Set SosHistoryJointRecord) (hE : MeasurableSet E)
      (A : Finset HexVertex)
      (h : ∀ k (q : PhysicalSosDiagonalOrbit (n k) (a k) (b k)),
        let x := sosHistoryJointRecordEquiv (sosPhysicalDiagonalObservation
          (fun q => sosPhysicalHistoryVolumeObservation β o
            ((sosPhysicalDiagonalHistoryEquiv (n k) (a k) (b k)).symm q)) q)
        x ∈ E → x ∈ F A) (k : ℕ) :
      (P k : Measure _).real E ≤ (P k : Measure _).real (F A) := by
    have hFA : MeasurableSet (F A) := (measurable_pi_apply (Sum.inr A)) (measurableSet_singleton _)
    let e := sosHistoryJointRecordEquiv
    let g (q : PhysicalSosDiagonalOrbit (n k) (a k) (b k)) :=
      sosPhysicalHistoryVolumeObservation β o ((sosPhysicalDiagonalHistoryEquiv (n k) (a k) (b k)).symm q)
    let μ := sosPhysicalDiagonalMeasure β g
    let := sosPhysicalDiagonalMeasure_isProbabilityMeasure β hβ g
    have hh : ∀ᵐ x ∂μ, x ∈ e ⁻¹' (Eᶜ ∪ F A) :=
      sosPhysicalDiagonalMeasure_ae_of_atoms β g _ (e.measurable (hE.compl.union hFA)) (fun q => by
        by_cases he : e (sosPhysicalDiagonalObservation g q) ∈ E
        · exact Or.inr (h k q he)
        · exact Or.inl he)
    change ((μ.map e).real E) ≤ (μ.map e).real (F A)
    rw [map_measureReal_apply e.measurable hE, map_measureReal_apply e.measurable hFA]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hh] with x hx he
    change e x ∉ E ∨ e x ∈ F A at hx
    exact hx.resolve_left (fun hn => hn he)
  have hrealizable (A : Finset HexVertex) :
      ∀ᵐ x ∂(Q : Measure SosHistoryJointRecord), x (Sum.inr A) ≠ SosPlanarHistoryObservation.failed ∧
        (x (Sum.inr A)).IsRealizable β := by
    let E : Set SosHistoryJointRecord := {x | ¬ (x (Sum.inr A) ≠ SosPlanarHistoryObservation.failed ∧
      (x (Sum.inr A)).IsRealizable β)}
    let U : Set SosPlanarHistoryObservation :=
      {d | ¬ (d ≠ SosPlanarHistoryObservation.failed ∧ d.IsRealizable β)}
    have hu : Continuous (fun x : SosHistoryJointRecord => x (Sum.inr A)) := continuous_apply _
    have hE : IsClopen E := (isClopen_discrete U).preimage hu
    rw [ae_iff]
    exact hz A E hE (hatoms E hE.2.measurableSet A (fun k q hx => by
      by_contra hn
      exact hx ⟨hn, sosPhysicalHistoryVolumeObservation_isRealizable _ _ hn⟩))
  refine (ae_all_iff.mpr hrealizable).and (ae_all_iff.mpr fun A => ae_all_iff.mpr fun W => ?_)
  by_cases hAW : A ⊆ W
  · let E : Set SosHistoryJointRecord :=
      {x | sosRestrictPlanarHistoryObservation A (x (Sum.inr W)) ≠ x (Sum.inr A)}
    let U : Set (SosPlanarHistoryObservation × SosPlanarHistoryObservation) :=
      {p | sosRestrictPlanarHistoryObservation A p.1 ≠ p.2}
    have hu : Continuous (fun x : SosHistoryJointRecord => (x (Sum.inr W), x (Sum.inr A))) :=
      (continuous_apply _).prodMk (continuous_apply _)
    have hE : IsClopen E := (isClopen_discrete U).preimage hu
    have hh : ∀ᵐ x ∂(Q : Measure SosHistoryJointRecord), sosRestrictPlanarHistoryObservation A (x (Sum.inr W)) =
        x (Sum.inr A) := by
      rw [ae_iff]
      exact hz W E hE (hatoms E hE.2.measurableSet W (fun k q hx => by
        by_contra hn
        exact hx (sosPhysicalHistoryVolumeObservation_subwindow_of_successful _ hAW hn)))
    exact hh.mono fun _ h _ => h
  · exact Eventually.of_forall fun _ h => (hAW h).elim

end
end TiltedIsing.Impl.Transfer
end
