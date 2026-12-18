-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryComponents
public import TiltedIsing.Impl.Interface.InterfacePerturbedCylLowerSum
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces
import TiltedIsing.Impl.Interface.AxisNeighborhoodPaths

/-! # Lift-first interface window restrictions (the proof of Proposition 3.25 [`prop:interface-positive-budget`]) -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal
noncomputable section

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube}

/-- A supported column's two-square neighborhood lies inside the collar of its own lift. -/
theorem cylLiftFirst_singletonFootprint_subset (i : Fin 3) (σ : Cube → Bool)
    {D : Set (CylAxisSquareTorus P i)} {z : Square} (hz : z ∈ cylAxisSupportLift P i D) :
    axisReferenceFootprint i σ (nbhd2 {z}) ⊆ cylLiftFirstComponentFaces P i σ D z := by
  have hs : ({z} : Set Square) ⊆ cylLiftedSupportComponent P i D z := by
    rintro _ rfl
    exact ⟨hz, .refl⟩
  intro q hq
  exact ⟨hq.1, nbhd2_mono_of_subset hs hq.2.1, nbhd2_mono_of_subset hs hq.2.2⟩

/-- Every removed oriented face belongs to the lift-first footprint of the defect that removed it. -/
theorem cylLiftFirstDefectRemovedFaces_subset {i : Fin 3} {φ : Cube → Bool}
    (d : CylAxisDefect P i φ) :
    cylAxisDefectRemovedFaces d ⊆ cylLiftFirstFaces P i φ d.support := by
  intro q hq
  rcases cylAxisDefect_changedFace_incident d q (Or.inr hq) with h | h
  · refine Set.mem_iUnion₂.mpr ⟨_, h, cylLiftFirst_singletonFootprint_subset i φ h ?_⟩
    have hcols := axisBondColumns_mem_nbhd2 i {axisPlanePoint i q.1.1} q.1
      (Or.inl (Set.mem_singleton _))
    exact ⟨hq.1, hcols.1, hcols.2⟩
  · refine Set.mem_iUnion₂.mpr ⟨_, h, cylLiftFirst_singletonFootprint_subset i φ h ?_⟩
    have hcols := axisBondColumns_mem_nbhd2 i
      {axisPlanePoint i (q.1.1 + TiltedIsing.unitVec q.1.2)} q.1
      (Or.inr (Set.mem_singleton _))
    exact ⟨hq.1, hcols.1, hcols.2⟩

variable {φ : Cube → Bool} {hφ : IsMonotoneSurface φ}

/-- A new intermediate face records its creating outer defect. -/
theorem cylLiftFirst_intermediateFace_hasCreator (h : CylTwoStepHistory P φ hφ)
    (q : OrientedReferenceFace)
    (hq : q ∈ orientedReferenceFaces h.intermediate \ orientedReferenceFaces φ) :
    ∃ a : CylHistoryOuterDefect h, q ∈ cylAxisDefectAddedFaces a.val := by
  have hinc : ∃ d ∈ h.outerDefects,
      axisPlanePoint 0 q.1.1 ∈ cylAxisSupportLift P 0 d.support ∨
      axisPlanePoint 0 (q.1.1 + TiltedIsing.unitVec q.1.2) ∈ cylAxisSupportLift P 0 d.support := by
    by_contra! hn
    have he (c : Cube) (hc : ∀ d ∈ h.outerDefects,
        axisPlanePoint 0 c ∉ cylAxisSupportLift P 0 d.support) : h.intermediate c = φ c := by
      rw [h.intermediateIsPatch]
      exact combineCylAxisDefectFamily_eq_off_support _ _ c hc
    exact hq.2 ((orientedReferenceFaces_mem_congr _ _ q
      (he _ fun d hd => (hn d hd).1) (he _ fun d hd => (hn d hd).2)).mp hq.1)
  obtain ⟨d, hd, hq'⟩ := hinc
  refine ⟨⟨d, hd⟩, ?_, hq.2⟩
  exact (combineCylAxisDefectFamily_face_congr h.outerDefects h.outerSeparated d hd q hq').mp
    (h.intermediateIsPatch ▸ hq.1)

/-- All lift-first lower component footprints lie in the window on the original reference. -/
def CylLiftFirstLowerFootprintsIn (h : CylTwoStepHistory P φ hφ)
    (W : Set (CylOrientedFace P)) : Prop :=
  ∀ C : (cylLiftFirstHistoryOverlapGraph h).ConnectedComponent,
    cylOrientedFace P '' cylLiftFirstHistoryFootprint h C ⊆ W

/-- The two-step sum restricted by the interface footprints, with the auxiliary active-step
and end tests supplied by its lower history carrier. -/
def cylLiftFirstLowerHistorySum (W : Set (CylOrientedFace P)) (t : ℝ)
    (admissible : CylTwoStepHistory P φ hφ → Prop) : ℝ≥0∞ :=
  ∑' h : {h : CylTwoStepHistory P φ hφ // CylLiftFirstLowerFootprintsIn h W ∧ admissible h},
    ENNReal.ofReal (Real.exp (-t * h.val.excess))

/-- The lower window condition tests the individual outer footprints on the original
reference and the individual inner footprints in the replacement window. -/
theorem cylLiftFirstLowerFootprintsIn_iff (h : CylTwoStepHistory P φ hφ)
    (W : Set (CylOrientedFace P)) (hφper : CylPeriodic P φ) :
    CylLiftFirstLowerFootprintsIn h W ↔
      (∀ a : CylHistoryOuterDefect h, cylOrientedFace P '' cylLiftFirstHistoryOuterFootprint h a ⊆ W) ∧
      (∀ g : CylHistoryInnerDefect h, cylOrientedFace P '' cylLiftFirstHistoryInnerFootprint h g ⊆
        cylInnerWindow P φ h.intermediate W) := by
  have assigned : CylLiftFirstLowerFootprintsIn h W ↔
      ∀ d : CylHistoryDefect h, cylOrientedFace P '' cylLiftFirstHistoryAssignedFootprint h d ⊆ W := by
    constructor
    · intro hw d _ hq
      obtain ⟨q, hq, rfl⟩ := hq
      exact hw ((cylLiftFirstHistoryOverlapGraph h).connectedComponentMk d)
        ⟨q, Set.mem_iUnion₂.mpr ⟨d, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl,
          hq⟩, rfl⟩
    · intro hw C _ hq
      obtain ⟨q, hq, rfl⟩ := hq
      obtain ⟨d, _, hq⟩ := Set.mem_iUnion₂.mp hq
      exact hw d ⟨q, hq, rfl⟩
  rw [assigned]
  constructor
  · intro hw
    refine ⟨fun a => hw (.inl a), ?_⟩
    intro g _ hq
    obtain ⟨q, hq, rfl⟩ := hq
    obtain ⟨_, _, hf⟩ := Set.mem_iUnion₂.mp hq
    have hH : cylOrientedFace P q ∈ cylFaces P h.intermediate := ⟨q, hf.1, rfl⟩
    by_cases hqφ : q ∈ orientedReferenceFaces φ
    · exact Or.inl ⟨hw (.inr g)
        ⟨q, Set.mem_iUnion₂.mpr ⟨q, hq, Or.inl ⟨rfl, hf.1, hqφ⟩⟩, rfl⟩, hH⟩
    · exact Or.inr ⟨hH, fun he => hqφ ((cylOrientedFace_mem_cylFaces_iff hφper q).mp he)⟩
  · rintro ⟨ho, hi⟩ (a | g)
    · exact ho a
    · rintro _ ⟨r, hr, rfl⟩
      change r ∈ cylLiftFirstHistoryCarriedFootprint h g at hr
      obtain ⟨q, hq, hr⟩ := Set.mem_iUnion₂.mp hr
      rcases hr with ⟨rfl, _, hqφ⟩ | ⟨a, _, hr⟩
      · rcases hi g ⟨r, hq, rfl⟩ with hh | hh
        · exact hh.1
        · exact (hh.2 ⟨r, hqφ, rfl⟩).elim
      · exact ho a ⟨r, hr, rfl⟩

end
end TiltedIsing.Impl.Interface
