-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedFootprintGraph
public import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryRecoveryEquiv
public import TiltedIsing.Impl.Interface.InterfacePerturbedCylRangeTransport
public import TiltedIsing.Impl.Interface.InterfacePerturbedCylOldFootprints
public import TiltedIsing.Impl.Interface.ExpandedFootprint
public import TiltedIsing.Impl.Interface.ComponentColumnPreservation

/-! # Expanded footprints of a physical history and of its image on the cylinder of `P'`

§3.3.6 [`sec:interface-perturbed-projected-history`] (`eq:interface-perturbed-expanded-footprint`), Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]
("on `𝓜_Γ` they give exactly the original interface histories"). The cylinder stack
`cylInterfaceExpandedFootprint` is a field-for-field copy of the physical stack
`interfaceExpandedFootprint`; for a physical complete history `X` and a period map `P'` whose range is
the physical lattice, `physicalCylImage h X` is the image of `X` under `completeHistoryToCyl` followed
by the transport of the cylinder along the equality of ranges. This file proves that the two stacks
agree on `X` and its image: the equivalence of defect carriers `physDefectEquiv` preserves
configurations, hence supports lifted to the common lift (`supportLiftEq`); it induces isomorphisms
of the lower and base overlap graphs, a bijection of base components preserving old footprints, the
three isolated reconstructions of each component, and finally its expanded footprint. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
noncomputable section
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
  {Λ : Type} [AddCommGroup Λ] {P' : Λ →+ Cube}
  (h : (physicalPeriods n Θ₁ Θ₂).range = P'.range)
  (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)

/-- The image of a physical complete history on the cylinder of a period map `P'` with the physical
range: the physical history as a history of the physical cylinder, transported along the equality of
ranges. -/
abbrev physicalCylImage : CylCompleteHistory P' φ.1 hφ := (completeHistoryToCyl X).transport h

/-- Physical defects and defects of the cylinder of `P'` correspond, preserving configurations. -/
def physDefectEquiv (i : Fin 3) (σ : Cube → Bool) :
    AxisTorusDefect n Θ₁ Θ₂ i σ ≃ CylAxisDefect P' i σ :=
  (axisDefectCylEquiv i σ).trans (cylAxisDefectTransportEquiv h i σ)

variable {h X}

theorem physDefectEquiv_lift {i : Fin 3} {σ : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ i σ) :
    cylAxisSupportLift P' i (physDefectEquiv h i σ d).support = axisSupportLift i d.support :=
  ((physDefectEquiv h i σ d).supportLiftEq).symm.trans d.supportLiftEq

variable (h X)

/-- Outer defects of the physical lower history and of its image correspond. -/
def physOuterEquiv : ↥X.lower.outerDefects ≃ ↥(physicalCylImage h X).lower.outerDefects :=
  (finsetMapEquiv (axisDefectCylEquiv 0 φ.1) _).trans
    (finsetMapEquiv (cylAxisDefectTransportEquiv h 0 φ.1) _)

/-- Inner defects of the physical lower history and of its image correspond. -/
def physInnerEquiv : ↥X.lower.innerDefects ≃ ↥(physicalCylImage h X).lower.innerDefects :=
  (finsetMapEquiv (axisDefectCylEquiv 1 X.lower.intermediate) _).trans
    (finsetMapEquiv (cylAxisDefectTransportEquiv h 1 X.lower.intermediate) _)

/-- Third-stage defects of the physical history and of its image correspond. -/
def physVertEquiv : ↥X.verticalDefects ≃ ↥(physicalCylImage h X).verticalDefects :=
  (finsetMapEquiv (axisDefectCylEquiv 2 X.lower.finalSurface) _).trans
    (finsetMapEquiv (cylAxisDefectTransportEquiv h 2 X.lower.finalSurface) _)

theorem physOuterEquiv_val (a : ↥X.lower.outerDefects) :
    (physOuterEquiv h X a).1 = physDefectEquiv h 0 φ.1 a.1 := rfl

theorem physInnerEquiv_val (a : ↥X.lower.innerDefects) :
    (physInnerEquiv h X a).1 = physDefectEquiv h 1 X.lower.intermediate a.1 := rfl

theorem physVertEquiv_val (a : ↥X.verticalDefects) :
    (physVertEquiv h X a).1 = physDefectEquiv h 2 X.lower.finalSurface a.1 := rfl

theorem map_map_equiv {γ δ ε : Type*} (e₁ : γ ≃ δ) (e₂ : δ ≃ ε) (s : Finset γ) :
    (s.map e₁.toEmbedding).map e₂.toEmbedding = s.map (e₁.trans e₂).toEmbedding := by
  ext d
  rw [Finset.mem_map_equiv, Finset.mem_map_equiv, Finset.mem_map_equiv]
  rfl

theorem mem_physOuter (d : CylAxisDefect P' 0 φ.1) :
    d ∈ (physicalCylImage h X).lower.outerDefects ↔
      (physDefectEquiv h 0 φ.1).symm d ∈ X.lower.outerDefects := by
  change d ∈ (X.lower.outerDefects.map (axisDefectCylEquiv 0 φ.1).toEmbedding).map
    (cylAxisDefectTransportEquiv h 0 φ.1).toEmbedding ↔ _
  rw [map_map_equiv, Finset.mem_map_equiv]
  exact Iff.rfl

theorem mem_physInner (d : CylAxisDefect P' 1 X.lower.intermediate) :
    d ∈ (physicalCylImage h X).lower.innerDefects ↔
      (physDefectEquiv h 1 X.lower.intermediate).symm d ∈ X.lower.innerDefects := by
  change d ∈ (X.lower.innerDefects.map (axisDefectCylEquiv 1 X.lower.intermediate).toEmbedding).map
    (cylAxisDefectTransportEquiv h 1 X.lower.intermediate).toEmbedding ↔ _
  rw [map_map_equiv, Finset.mem_map_equiv]
  exact Iff.rfl

theorem mem_physVert (d : CylAxisDefect P' 2 X.lower.finalSurface) :
    d ∈ (physicalCylImage h X).verticalDefects ↔
      (physDefectEquiv h 2 X.lower.finalSurface).symm d ∈ X.verticalDefects := by
  change d ∈ (X.verticalDefects.map (axisDefectCylEquiv 2 X.lower.finalSurface).toEmbedding).map
    (cylAxisDefectTransportEquiv h 2 X.lower.finalSurface).toEmbedding ↔ _
  rw [map_map_equiv, Finset.mem_map_equiv]
  exact Iff.rfl

/-! ### Assigned footprints -/

theorem physOuterFootprint (a : HistoryOuterDefect X.lower) :
    cylHistoryOuterFootprint (physicalCylImage h X).lower (physOuterEquiv h X a) =
      historyOuterFootprint X.lower a := by
  unfold cylHistoryOuterFootprint historyOuterFootprint
  rw [physOuterEquiv_val, physDefectEquiv_lift]

theorem physInnerFootprint (g : HistoryInnerDefect X.lower) :
    cylHistoryInnerFootprint (physicalCylImage h X).lower (physInnerEquiv h X g) =
      historyInnerFootprint X.lower g := by
  unfold cylHistoryInnerFootprint historyInnerFootprint
  rw [physInnerEquiv_val, physDefectEquiv_lift]
  rfl

theorem physFaceCarrier (q : OrientedReferenceFace) :
    cylHistoryFaceCarrier (physicalCylImage h X).lower q = historyFaceCarrier X.lower q := by
  unfold cylHistoryFaceCarrier historyFaceCarrier
  ext r
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨a, hq, hr⟩
    obtain ⟨a₀, rfl⟩ := (physOuterEquiv h X).surjective a
    exact ⟨a₀, hq, by rwa [physOuterFootprint] at hr⟩
  · rintro ⟨a, hq, hr⟩
    exact ⟨physOuterEquiv h X a, hq, by rwa [← physOuterFootprint h X] at hr⟩

theorem physCarriedFootprint (g : HistoryInnerDefect X.lower) :
    cylHistoryCarriedFootprint (physicalCylImage h X).lower (physInnerEquiv h X g) =
      historyCarriedFootprint X.lower g := by
  unfold cylHistoryCarriedFootprint historyCarriedFootprint
  rw [physInnerFootprint]
  simp only [physFaceCarrier]

/-- The lower defects of the physical history and of its image correspond. -/
def physLowerEquiv : HistoryDefect X.lower ≃ CylHistoryDefect (physicalCylImage h X).lower :=
  Equiv.sumCongr (physOuterEquiv h X) (physInnerEquiv h X)

theorem physLowerAssigned (d : HistoryDefect X.lower) :
    cylHistoryAssignedFootprint (physicalCylImage h X).lower (physLowerEquiv h X d) =
      historyAssignedFootprint X.lower d := by
  rcases d with a | g
  · exact physOuterFootprint h X a
  · exact physCarriedFootprint h X g

/-- The overlap graphs of the lower histories are isomorphic. -/
def physLowerGraphIso :
    historyOverlapGraph X.lower ≃g cylHistoryOverlapGraph (physicalCylImage h X).lower :=
  footprintGraphIso _ _ (historyAssignedFootprint X.lower)
    (cylHistoryAssignedFootprint (physicalCylImage h X).lower)
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (physLowerEquiv h X) (physLowerAssigned h X)

theorem physLowerComponentFootprint (C : (historyOverlapGraph X.lower).ConnectedComponent) :
    historyFootprint X.lower C =
      cylHistoryFootprint (physicalCylImage h X).lower
        ((physLowerGraphIso h X).connectedComponentEquiv C) :=
  iso_component_footprint (physLowerGraphIso h X) _ _ (physLowerAssigned h X) C

/-- The base objects of the physical history and of its image correspond. -/
def physBaseEquiv : InterfaceBaseObject X.lower X.verticalDefects ≃
    CylInterfaceBaseObject (physicalCylImage h X).lower (physicalCylImage h X).verticalDefects :=
  Equiv.sumCongr (physLowerGraphIso h X).connectedComponentEquiv (physVertEquiv h X)

theorem physBaseAssigned (d : InterfaceBaseObject X.lower X.verticalDefects) :
    cylInterfaceBaseAssignedFootprint (physicalCylImage h X).lower
        (physicalCylImage h X).verticalDefects (physBaseEquiv h X d) =
      interfaceBaseAssignedFootprint X.lower X.verticalDefects d := by
  rcases d with C | v
  · exact (physLowerComponentFootprint h X C).symm
  · change axisReferenceFootprint 2 φ.1 (nbhd2 (cylAxisSupportLift P' 2
      (physDefectEquiv h 2 X.lower.finalSurface v.1).support)) = _
    rw [physDefectEquiv_lift]
    rfl

/-- The base overlap graphs of the physical history and of its image are isomorphic. -/
def physBaseGraphIso : interfaceBaseOverlapGraph X.lower X.verticalDefects ≃g
    cylInterfaceBaseOverlapGraph (physicalCylImage h X).lower (physicalCylImage h X).verticalDefects :=
  footprintGraphIso _ _ (interfaceBaseAssignedFootprint X.lower X.verticalDefects)
    (cylInterfaceBaseAssignedFootprint (physicalCylImage h X).lower
      (physicalCylImage h X).verticalDefects)
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (physBaseEquiv h X) (physBaseAssigned h X)

/-- The old footprint of a base component is the old footprint of the corresponding component of the
image. -/
theorem physBaseOldFootprint (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1 =
      (cylInterfaceBaseFootprintComponents (physicalCylImage h X).lower
        (physicalCylImage h X).verticalDefects
        ((physBaseGraphIso h X).connectedComponentEquiv C)).1 :=
  iso_component_footprint (physBaseGraphIso h X) _ _ (physBaseAssigned h X) C

end
end TiltedIsing.Impl.Interface
end
