-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryChartLawShift

/-! # Cylinder event error from the actual SOS chart failure -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

local instance sosHistoryChartEventTileEq (n a b : ℕ+) :
    DecidableEq (PeriodicTile n a b) := Classical.decEq _
local instance sosHistoryChartEventTriangleEq {L : AddSubgroup HexCoord} :
    DecidableEq (QuotientHexVertex L) := Classical.decEq _

private theorem chartFailure_measurable (W : Finset HexVertex) :
    MeasurableSet {x : SosHistoryJointRecord |
      x (Sum.inr W) = SosPlanarHistoryObservation.failed} :=
  (measurable_pi_apply (Sum.inr W)) (measurableSet_singleton _)

/-- A record event can depend on the reference and on any subwindow of
the specified history window. -/
def SosHistoryEventSupportedOn (E : Set SosHistoryJointRecord) (W : Finset HexVertex) : Prop :=
  ∀ x y : SosHistoryJointRecord, (∀ e, x (Sum.inl e) = y (Sum.inl e)) →
    (∀ A ⊆ W, x (Sum.inr A) = y (Sum.inr A)) → (x ∈ E ↔ y ∈ E)

/-- The smaller chart and the selected volume chart have the same cylinder
readout except on the actual failure event of the smaller chart. -/
theorem sosHistoryChartRecordLaw_eventError
    {n a b : ℕ+} {β r : ℝ} {o p : DiagonalPoint} (hβ : 0 < β)
    (hB : Nonempty (SosEnlargedCoefficientScales n a b β))
    (hC : Nonempty (SosPhysicalHistoryChartSystem n a b β
      (sosPhysicalHistoryVolumeRadius n a b β o) o))
    (C : SosPhysicalHistoryChartSystem n a b β r p)
    (hr : r + periodDistance true p o ≤ (sosPhysicalHistoryVolumeRadius n a b β o : ℝ))
    (W : Finset HexVertex)
    (hW : ∀ x ∈ W, periodDistance true (triangleCenter x) o ≤
      (sosPhysicalHistoryVolumeRadius n a b β o : ℝ) + 1)
    (hW' : ∀ x ∈ W, periodDistance true (triangleCenter x) p ≤ r+1)
    (E : Set SosHistoryJointRecord) (hE : MeasurableSet E) (hEW : SosHistoryEventSupportedOn E W) :
    let P := (sosHistoryChartRecordLaw hβ hB.some C : Measure SosHistoryJointRecord)
    let Q := (sosHistoryVolumeJointLaw (n := n) (a := a) (b := b) β hβ o :
      Measure SosHistoryJointRecord)
    |P.real E - Q.real E| ≤ P.real {x | x (Sum.inr W) = SosPlanarHistoryObservation.failed} := by
  dsimp only
  let e := sosPhysicalDiagonalHistoryEquiv n a b
  let f (q : PhysicalSosDiagonalOrbit n a b) (A : Finset HexVertex) :=
    let z := e.symm q
    (C z.1).completeObservation (sosPhysicalImageReference_monotone z.1) hB.some A z.2
  let g (q : PhysicalSosDiagonalOrbit n a b) (A : Finset HexVertex) :=
    sosPhysicalHistoryVolumeObservation β o (e.symm q) A
  let M := sosPhysicalDiagonalMeasure β (fun q => (f q, g q))
  let T := sosHistoryJointRecordEquiv
  let F₀ (x : PhysicalPalmDiagonalData ((Finset HexVertex → SosPlanarHistoryObservation) ×
      (Finset HexVertex → SosPlanarHistoryObservation))) : SosHistoryJointData := (x.1,x.2.1)
  let G₀ (x : PhysicalPalmDiagonalData ((Finset HexVertex → SosPlanarHistoryObservation) ×
      (Finset HexVertex → SosPlanarHistoryObservation))) : SosHistoryJointData := (x.1,x.2.2)
  let F := T ∘ F₀
  let G := T ∘ G₀
  have hF₀ : Measurable F₀ := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hG₀ : Measurable G₀ := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hF : Measurable F := T.measurable.comp hF₀
  have hG : Measurable G := T.measurable.comp hG₀
  let fail : Set SosHistoryJointRecord := {x | x (Sum.inr W) = SosPlanarHistoryObservation.failed}
  let S := F ⁻¹' fail
  have hf : MeasurableSet fail := chartFailure_measurable W
  have hS := hF hf
  let d (x : SosHistoryJointRecord) : Bool := decide (x ∈ E)
  have hdE : d ⁻¹' {true} = E := by ext x; simp [d]
  have hd : Measurable d := measurable_to_bool (hdE.symm ▸ hE)
  let := sosPhysicalDiagonalMeasure_isProbabilityMeasure β hβ (fun q => (f q, g q))
  have ha : ∀ᵐ x ∂M, x ∉ S → d (F x) = d (G x) := by
    apply sosPhysicalDiagonalMeasure_ae_of_atoms
    · have he : {x | x ∉ S → d (F x) = d (G x)} =
          S ∪ {x | d (F x) = d (G x)} := by
        ext x
        by_cases hx : x ∈ S <;> simp [hx]
      change MeasurableSet {x | x ∉ S → d (F x) = d (G x)}
      rw [he]
      exact hS.union (measurableSet_eq_fun (hd.comp hF) (hd.comp hG))
    intro q hq
    let z := e.symm q
    let hφ := sosPhysicalImageReference_monotone z.1
    let H := sosHistory_overlapGasEquiv hB.some (sosPhysicalImageReference z.1) hφ z.2
    have hgood : f q W ≠ SosPlanarHistoryObservation.failed := hq
    have hcontained : ∀ a' ∈ (SosPhysicalRadiusHistoryChart.observeFamily hφ hB.some H W).val,
        a'.1 ⊆ (C z.1).tiles.image (projectPeriodicTile n a b) := by
      intro a' ha
      by_contra hbad
      exact hgood (((C z.1).completeObservation_eq_none_iff hφ hB.some W z.2).mpr
        ⟨a', ha, hbad⟩)
    apply Bool.decide_congr
    let x := sosPhysicalDiagonalObservation (fun q => (f q, g q)) q
    apply hEW (F x) (G x) (fun _ => rfl)
    intro A hA
    change f q A = g q A
    have h₁ := (C z.1).completeObservation_subwindow_of_contained hφ hB.some
      (C z.1) (Finset.Subset.refl _) z.2 hA hW' hcontained
    have h₂ := sosPhysicalHistoryVolumeObservation_subwindow_of_successful_chart
      z (C z.1) hB hC hr hA hW hgood
    exact h₁.symm.trans h₂
  have hcomp := sosHistoryWindow_eventDifference_le_of_ae_agreement
    M (d ∘ F) (d ∘ G) (hd.comp hF) (hd.comp hG) S hS ha {true}
    (measurableSet_singleton true)
  rw [← Measure.map_map hd hF, ← Measure.map_map hd hG,
    map_measureReal_apply hd (measurableSet_singleton true),
    map_measureReal_apply hd (measurableSet_singleton true), hdE] at hcomp
  have hmass : M.real S = (M.map F).real fail := (map_measureReal_apply hF hf).symm
  rw [hmass] at hcomp
  have hfm := sosPhysicalDiagonalMeasure_map_decoration β (fun q => (f q, g q))
    Prod.fst measurable_fst
  have hgm := sosPhysicalDiagonalMeasure_map_decoration β (fun q => (f q, g q))
    Prod.snd measurable_snd
  change M.map F₀ = sosPhysicalDiagonalMeasure β f at hfm
  change M.map G₀ = sosPhysicalDiagonalMeasure β g at hgm
  rw [show M.map F = ((sosPhysicalDiagonalMeasure β f).map T) by
      change M.map (T ∘ F₀) = _
      rw [← Measure.map_map T.measurable hF₀, hfm],
    show M.map G = (sosPhysicalDiagonalMeasure β g).map T by
      change M.map (T ∘ G₀) = _
      rw [← Measure.map_map T.measurable hG₀, hgm]] at hcomp
  exact hcomp

/-- The failure probability of the lifted joint record is the same
single-query probability that the annealed locality estimate controls. -/
theorem sosHistoryChartRecordLaw_failure
    {n a b : ℕ+} {β r : ℝ} {p : DiagonalPoint} (hβ : 0 < β)
    (hβp : sosPlanarKernelThreshold ≤ β) (hβk : sosKernelTemperatureThreshold ≤ β)
    (B : SosEnlargedCoefficientScales n a b β)
    (C : SosPhysicalHistoryChartSystem n a b β r p) (W : Finset HexVertex)
    (hW : ∀ x ∈ W, periodDistance true (triangleCenter x) p ≤ r+1) :
    (sosHistoryChartRecordLaw hβ B C : Measure SosHistoryJointRecord).real
      {x | x (Sum.inr W) = SosPlanarHistoryObservation.failed} ≤
      sosImageExpectation β (sosPhysicalImageLocalTV B hβk
        (W.image (quotientHex (diagonalLattice n a b))) (flatTorusProjection n a b p) r) := by
  let e := sosPhysicalDiagonalHistoryEquiv n a b
  let f (q : PhysicalSosDiagonalOrbit n a b) (A : Finset HexVertex) :=
    let z := e.symm q
    (C z.1).completeObservation (sosPhysicalImageReference_monotone z.1) B A z.2
  let D := sosPhysicalDiagonalMeasure β f
  let E : Set (PhysicalPalmDiagonalData SosPlanarHistoryObservation) :=
    Set.univ ×ˢ {SosPlanarHistoryObservation.failed}
  let g : SosHistoryJointData → PhysicalPalmDiagonalData SosPlanarHistoryObservation :=
    fun x => (x.1, x.2 W)
  have hg : Measurable g := measurable_fst.prodMk ((measurable_pi_apply _).comp measurable_snd)
  have hE : MeasurableSet E := MeasurableSet.univ.prod (measurableSet_singleton _)
  have he := sosPhysicalDiagonalMeasure_map_decoration β f (fun x => x W) (measurable_pi_apply W)
  change D.map g = sosPhysicalDiagonalMeasure β (fun q => f q W) at he
  have hm : (D.map sosHistoryJointRecordEquiv).real
      {x | x (Sum.inr W) = SosPlanarHistoryObservation.failed} = (D.map g).real E := by
    rw [map_measureReal_apply hg hE, map_measureReal_apply sosHistoryJointRecordEquiv.measurable
      (chartFailure_measurable W)]
    congr 1
    ext x
    simp [g, E]
    rfl
  change (D.map sosHistoryJointRecordEquiv).real _ ≤ _
  rw [hm, he]
  exact sosPhysicalDiagonalHistoryKernel_failure B C hβ hβp hβk W hW

end
end TiltedIsing.Impl.Transfer
end
