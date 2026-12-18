-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalMarkedReadoutHistory
public import TiltedIsing.Impl.Sos.PlanarHistoryCanonicalKernel

/-! # Physical column projection of complete SOS history lists

§6.4 [`sec:sos-physical-limit`]. A complete list in one lift supplies the history
whose enlarged pattern contains the column's reference face.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open MeasureTheory Filter Topology
open scoped Classical
noncomputable section

/-- Complete components in a specified common reference lift. -/
abbrev SosCommonLiftComponent (φ : PlanarFootprintReference) (β : ℝ) :=
  Σ P : Finset (HexVertex × HexVertex), SosPlanarContributingHistory φ β P

/-- The column carrier, selected from the complete list by the reference tile.
For compatible histories at most one member contains that tile. -/
def sosCompleteHistoryAtColumn {φ : PlanarFootprintReference} {β : ℝ}
    (z : Square) (L : Finset (SosCommonLiftComponent φ β)) :
    Option (SosFinitePlanarHistory φ) :=
  if h : ∃ d ∈ L,
      SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin z) ∈ d.1 then
    some h.choose.2.1
  else none

/-- The chosen history is the complete component at the column face when
the enlarged patterns of the list are pairwise disjoint. -/
theorem sosCompleteHistoryAtColumn_eq_some {φ : PlanarFootprintReference} {β : ℝ}
    (z : Square) (L : Finset (SosCommonLiftComponent φ β))
    (hdis : ∀ d ∈ L, ∀ e ∈ L, d ≠ e → Disjoint d.1 e.1)
    {d : SosCommonLiftComponent φ β} (hd : d ∈ L)
    (hq : SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin z) ∈ d.1) :
    sosCompleteHistoryAtColumn z L = some d.2.1 := by
  have h : ∃ e ∈ L,
      SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin z) ∈ e.1 := ⟨d, hd, hq⟩
  unfold sosCompleteHistoryAtColumn
  rw [dif_pos h]
  have he : h.choose = d := by
    by_contra hne
    exact Finset.disjoint_left.mp (hdis h.choose h.choose_spec.1 d hd hne) h.choose_spec.2 hq
  rw [he]

/-- Read the complete lists, with each list expressed in the same lift as
the reference. Each list must include the component at its queried face. -/
def sosMarkedReadoutOfCompleteLists {β : ℝ} (φ : PlanarFootprintReference)
    (lists : Square → Finset (SosCommonLiftComponent φ β)) : SosMarkedColumnReadout :=
  sosMarkedReadoutOfPlanarColumns φ (fun z => sosCompleteHistoryAtColumn z (lists z))

/-- Finite complete planar lists in a common lift produce a genuine
two-stage graph readout on every column. -/
theorem sosMarkedReadoutOfCompleteLists_isGraph {β : ℝ} (φ : PlanarFootprintReference)
    (lists : Square → Finset (SosCommonLiftComponent φ β)) :
    ∃ p : SosPhysicalTriple,
      sosMarkedReadoutOfCompleteLists φ lists = sosMarkedColumnReadoutOfTriple p :=
  sosMarkedReadoutOfPlanarColumns_isGraph φ _

/-- Complete planar lists give bounded changes on each column, with a
single interval covering both stages. -/
theorem sosMarkedReadoutOfCompleteLists_changesBounded {β : ℝ} (φ : PlanarFootprintReference)
    (lists : Square → Finset (SosCommonLiftComponent φ β)) :
    SosMarkedColumnChangesBounded (sosMarkedReadoutOfCompleteLists φ lists) := by
  obtain ⟨p, hp⟩ := sosMarkedReadoutOfCompleteLists_isGraph φ lists
  rw [hp]
  intro z
  refine ⟨min (p 0 z) (min (p 1 z) (p 2 z)),
    max (p 0 z) (max (p 1 z) (p 2 z)), ?_⟩
  intro k hk
  rcases hk with hk | hk
  · have h₀ := hk.trans_le (min_le_left (p 0 z) _)
    have h₁ := hk.trans_le ((min_le_right (p 0 z) _).trans (min_le_left (p 1 z) _))
    have h₂ := hk.trans_le ((min_le_right (p 0 z) _).trans (min_le_right (p 1 z) _))
    simp [sosMarkedColumnReadoutOfTriple, h₀, h₁, h₂]
  · have h₀ := not_lt_of_ge ((le_max_left (p 0 z) _).trans hk)
    have h₁ := not_lt_of_ge ((le_max_left (p 1 z) _).trans ((le_max_right (p 0 z) _).trans hk))
    have h₂ := not_lt_of_ge ((le_max_right (p 1 z) _).trans ((le_max_right (p 0 z) _).trans hk))
    simp [sosMarkedColumnReadoutOfTriple, h₀, h₁, h₂]

/-- The source planar restricted list contains the whole selected history
when the queried triangle window meets the component at the column. -/
theorem sosCompleteHistoryAtColumn_eq_planarWindowHistory
    (β : ℝ) (Ω : Finset (HexVertex × HexVertex))
    (hΩ : ∃ φ : PlanarFootprintReference, (Ω : Set _) ⊆ φ.tiling)
    (A : Finset HexVertex)
    (d : SosPlanarWindowHistory (sosPlanarWindowReference Ω hΩ) β Ω)
    (z : Square) (P : ↥d.1.1)
    (hmeet : ¬ Disjoint A (triangleSupport P.1))
    (hq : SosFinitePlanarHistory.faceTile
      (columnReferenceFace (sosPlanarWindowReference Ω hΩ).spin z) ∈ P.1) :
    sosCompleteHistoryAtColumn z (sosPlanarWindowComponentList β Ω hΩ A d) =
      some (d.2 P).1 := by
  let L := sosPlanarWindowComponentList β Ω hΩ A d
  have hmem (Q : ↥d.1.1) (hQ : ¬ Disjoint A (triangleSupport Q.1)) :
      (⟨Q.1, d.2 Q⟩ : SosPlanarWindowComponent β Ω hΩ) ∈ L := by
    unfold L sosPlanarWindowComponentList
    exact Finset.mem_image.mpr ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ⟩, rfl⟩
  refine sosCompleteHistoryAtColumn_eq_some z L ?_ (hmem P hmeet) hq
  intro a ha b hb hab
  change a ∈ (Finset.univ.filter _).image _ at ha
  change b ∈ (Finset.univ.filter _).image _ at hb
  obtain ⟨Qa,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨Qb,_,rfl⟩ := Finset.mem_image.mp hb
  have hne : Qa.1 ≠ Qb.1 := by
    intro h
    have : Qa = Qb := Subtype.ext h
    exact hab (this ▸ rfl)
  have hdis := (Finset.mem_filter.mp d.1.2).2.2 Qa.2 Qb.2 hne
  change Disjoint (triangleSupport Qa.1) (triangleSupport Qb.1) at hdis
  rw [Finset.disjoint_left] at hdis ⊢
  intro e hea heb
  have ha' : e.1 ∈ triangleSupport Qa.1 :=
    Finset.mem_biUnion.mpr ⟨e, hea, Finset.mem_insert_self _ _⟩
  have hb' : e.1 ∈ triangleSupport Qb.1 :=
    Finset.mem_biUnion.mpr ⟨e, heb, Finset.mem_insert_self _ _⟩
  exact hdis ha' hb'

/-- Complete lists in one chart use the discrete topology on each list. -/
def SosCompleteLiftList (φ : PlanarFootprintReference) (β : ℝ) :=
  Finset (SosCommonLiftComponent φ β)

instance (φ : PlanarFootprintReference) (β : ℝ) :
    TopologicalSpace (SosCompleteLiftList φ β) := ⊥

instance (φ : PlanarFootprintReference) (β : ℝ) :
    DiscreteTopology (SosCompleteLiftList φ β) := ⟨rfl⟩

/-- On a fixed normalized reference chart a cube test reads a single
complete window list. This gives the product-topology projection for
that chart, including queries outside every component. -/
theorem sosMarkedReadoutOfCompleteLists_continuous {β : ℝ} (φ : PlanarFootprintReference) :
    Continuous (fun lists : Square → SosCompleteLiftList φ β =>
      sosMarkedReadoutOfCompleteLists φ lists) := by
  refine continuous_const.prodMk (continuous_pi fun c => ?_)
  let read : SosCompleteLiftList φ β → Bool × Bool := fun L =>
    (sosMarkedReadoutOfCompleteLists φ (fun _ => L)).2 c
  exact (continuous_of_discreteTopology : Continuous read).comp
    (continuous_apply (squareOfCube c))

/-- Reindex a projected complete-history Palm law using its common-lift
comparison on physical atoms. Both measures use the same Gibbs weights. -/
theorem sosConditionedHistoryProjection_eq
    {D : Type*} [TopologicalSpace D]
    [MeasurableSpace (PhysicalPalmDiagonalData D)]
    [OpensMeasurableSpace (PhysicalPalmDiagonalData D)]
    [Nonempty (PhysicalPalmDiagonalData D)]
    (β : ℝ) (hβ : 0 < β) {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalSosDiagonalOrbit n Θ₁ Θ₂ → D)
    (project : PhysicalPalmDiagonalData D → SosMarkedColumnData)
    (hp : Measurable project)
    (hatom : ∀ S : PhysicalSosRoot n Θ₁ Θ₂,
      project (sosPhysicalRootDiagonalObservation observe S) =
        sosPhysicalRootDiagonalObservation sosMarkedColumnObservation S) :
    (conditionProbabilityMeasure (sosPhysicalDiagonalLaw β hβ observe)
      (physicalPalmCylinder D)).map project =
      conditionProbabilityMeasure (sosPhysicalDiagonalLaw β hβ
        (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) sosMarkedColumnObservation)
        (physicalPalmCylinder SosMarkedColumnReadout) := by
  apply Subtype.ext
  change ((conditionProbabilityMeasure (sosPhysicalDiagonalLaw β hβ observe)
    (physicalPalmCylinder D)).map project : Measure SosMarkedColumnData) =
      (conditionProbabilityMeasure (sosPhysicalDiagonalLaw β hβ sosMarkedColumnObservation)
        (physicalPalmCylinder SosMarkedColumnReadout) : Measure SosMarkedColumnData)
  rw [ProbabilityMeasure.toMeasure_map, sosPhysicalConditionedDiagonalMeasure_eq,
    sosPhysicalConditionedDiagonalMeasure_eq]
  simp only [Measure.map_smul _ hp.aemeasurable, Measure.map_sum hp.aemeasurable,
    Measure.map_dirac' hp, hatom]

/-- Transport conditioned history convergence through a common-lift
projection. The planar-list realization of the limit supplies the
graph support used by the physical window decoder. -/
theorem sosPhysicalWindowConverges_of_completeHistoryProjection
    {D : Type*} [TopologicalSpace D]
    [MeasurableSpace (PhysicalPalmDiagonalData D)]
    [OpensMeasurableSpace (PhysicalPalmDiagonalData D)]
    [Nonempty (PhysicalPalmDiagonalData D)]
    (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ → ℕ+)
    (observe : ∀ k, PhysicalSosDiagonalOrbit (n k) (Θ₁ k) (Θ₂ k) → D)
    (Q : ProbabilityMeasure (PhysicalPalmDiagonalData D))
    (project : PhysicalPalmDiagonalData D → SosMarkedColumnData)
    (hp : Continuous project)
    (hlocal : Tendsto (fun k => conditionProbabilityMeasure
      (sosPhysicalDiagonalLaw β hβ (observe k)) (physicalPalmCylinder D)) atTop (𝓝 Q))
    (hatom : ∀ᶠ k in atTop, ∀ S : PhysicalSosRoot (n k) (Θ₁ k) (Θ₂ k),
      project (sosPhysicalRootDiagonalObservation (observe k) S) =
        sosPhysicalRootDiagonalObservation sosMarkedColumnObservation S)
    (hplanar : ∀ᵐ ω ∂(Q : Measure (PhysicalPalmDiagonalData D)),
      ∃ (φ : PlanarFootprintReference)
        (lists : Square → Finset (SosCommonLiftComponent φ β)),
        (project ω).2 = sosMarkedReadoutOfCompleteLists φ lists)
    (F : Finset HexCoord) :
    ∃ decode : SosMarkedColumnData → SosMarkedWindowValue F,
      Measurable decode ∧
        Tendsto (fun k => (sosPhysicalTripleLaw β hβ (n k) (Θ₁ k) (Θ₂ k)).map
          (sosPhysicalTripleWindow F)) atTop (𝓝 ((Q.map project).map decode)) := by
  apply sosPhysicalWindowConverges_of_historyProjection β hβ n Θ₁ Θ₂
    (fun k => conditionProbabilityMeasure (sosPhysicalDiagonalLaw β hβ (observe k))
      (physicalPalmCylinder D)) Q project hp hlocal
  · filter_upwards [hatom] with k hk
    exact sosConditionedHistoryProjection_eq β hβ (observe k) project hp.measurable hk
  · rw [ProbabilityMeasure.toMeasure_map, ae_map_iff hp.measurable.aemeasurable]
    · filter_upwards [hplanar] with ω ⟨φ, lists, hω⟩
      rw [hω]
      exact sosMarkedReadoutOfCompleteLists_changesBounded φ lists
    · exact measurableSet_sosMarkedColumnChangesBounded

end
end TiltedIsing.Impl.Transfer
end
