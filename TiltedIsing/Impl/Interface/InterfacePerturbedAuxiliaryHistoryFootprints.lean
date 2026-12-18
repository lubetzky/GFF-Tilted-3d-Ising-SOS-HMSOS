-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistory

/-! # Footprints, base components and expanded footprints over an arbitrary period lattice

The footprint stack of `Interface/HistoryFootprint.lean` and `Interface/BaseComponents.lean`, the
isolated reconstructions of `Interface/ComponentRestrictedPatch.lean` and the expanded footprint of
`Interface/ExpandedFootprint.lean`, for the cylinder carriers of
`InterfacePerturbedAuxiliaryHistory.lean` (§3.3.3 [`sec:interface-components`]; §3.3.6 [`sec:interface-perturbed-projected-history`],
and, for the auxiliary sectors, Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). Only the transverse quotient types and the energy
differ from the physical definitions; every formula is otherwise copied verbatim. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
noncomputable section
open scoped Classical

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube}

/-- Removed oriented faces of an individual defect. -/
def cylAxisDefectRemovedFaces {i : Fin 3} {φ : Cube → Bool} (d : CylAxisDefect P i φ) :
    Set OrientedReferenceFace :=
  orientedReferenceFaces φ \ orientedReferenceFaces d.configuration

/-- Added oriented faces of an individual defect. -/
def cylAxisDefectAddedFaces {i : Fin 3} {φ : Cube → Bool} (d : CylAxisDefect P i φ) :
    Set OrientedReferenceFace :=
  orientedReferenceFaces d.configuration \ orientedReferenceFaces φ

section Lower

variable {φ : Cube → Bool} {hφ : IsMonotoneSurface φ}

/-- Outer defects of a lower history. -/
abbrev CylHistoryOuterDefect (h : CylTwoStepHistory P φ hφ) := ↥h.outerDefects

/-- Inner defects of a lower history. -/
abbrev CylHistoryInnerDefect (h : CylTwoStepHistory P φ hφ) := ↥h.innerDefects

/-- `P_α` on the common lift. -/
def cylHistoryOuterFootprint (h : CylTwoStepHistory P φ hφ) (a : CylHistoryOuterDefect h) :
    Set OrientedReferenceFace :=
  axisReferenceFootprint 0 φ (nbhd2 (cylAxisSupportLift P 0 a.val.support))

/-- The carrier relation of the physical `historyFaceCarrier`. -/
def cylHistoryFaceCarrier (h : CylTwoStepHistory P φ hφ) (q : OrientedReferenceFace) :
    Set OrientedReferenceFace :=
  {r | r = q ∧ q ∈ orientedReferenceFaces h.intermediate ∩ orientedReferenceFaces φ} ∪
    {r | ∃ a : CylHistoryOuterDefect h,
      q ∈ cylAxisDefectAddedFaces a.val ∧ r ∈ cylHistoryOuterFootprint h a}

/-- `Q_γ` on the intermediate surface. -/
def cylHistoryInnerFootprint (h : CylTwoStepHistory P φ hφ) (g : CylHistoryInnerDefect h) :
    Set OrientedReferenceFace :=
  axisReferenceFootprint 1 h.intermediate (nbhd2 (cylAxisSupportLift P 1 g.val.support))

/-- `R_γ`, the union of carriers of inner-footprint faces. -/
def cylHistoryCarriedFootprint (h : CylTwoStepHistory P φ hφ) (g : CylHistoryInnerDefect h) :
    Set OrientedReferenceFace :=
  ⋃ q ∈ cylHistoryInnerFootprint h g, cylHistoryFaceCarrier h q

/-- The defects of a lower history. -/
abbrev CylHistoryDefect (h : CylTwoStepHistory P φ hφ) :=
  CylHistoryOuterDefect h ⊕ CylHistoryInnerDefect h

/-- Assign `P_α` to an outer defect and `R_γ` to an inner defect. -/
def cylHistoryAssignedFootprint (h : CylTwoStepHistory P φ hφ) :
    CylHistoryDefect h → Set OrientedReferenceFace :=
  Sum.elim (cylHistoryOuterFootprint h) (cylHistoryCarriedFootprint h)

/-- Distinct defects are joined when their assigned footprints share a reference plaquette. -/
def cylHistoryOverlapGraph (h : CylTwoStepHistory P φ hφ) :
    SimpleGraph (CylHistoryDefect h) where
  Adj a b := a ≠ b ∧ (cylHistoryAssignedFootprint h a ∩ cylHistoryAssignedFootprint h b).Nonempty
  symm := ⟨by
    intro a b hab
    exact ⟨hab.1.symm, by simpa [Set.inter_comm] using hab.2⟩⟩
  loopless := ⟨fun a ha => ha.1 rfl⟩

/-- The footprint of a lower-history component. -/
def cylHistoryFootprint (h : CylTwoStepHistory P φ hφ)
    (C : (cylHistoryOverlapGraph h).ConnectedComponent) : Set OrientedReferenceFace :=
  ⋃ d ∈ C.supp, cylHistoryAssignedFootprint h d

/-- The retained excess of an individual lower-history defect at its own stage. -/
def cylHistoryDefectExcess (h : CylTwoStepHistory P φ hφ) : CylHistoryDefect h → ℝ :=
  Sum.elim
    (fun a => (cylEnergy P a.val.configuration : ℝ) - cylEnergy P φ)
    (fun g => (cylEnergy P g.val.configuration : ℝ) - cylEnergy P h.intermediate)

/-- Sum of the retained excesses in a lower overlap component. -/
def cylHistoryComponentExcess (h : CylTwoStepHistory P φ hφ)
    (C : (cylHistoryOverlapGraph h).ConnectedComponent) : ℝ :=
  ∑ d : CylHistoryDefect h, if d ∈ C.supp then cylHistoryDefectExcess h d else 0

variable (h : CylTwoStepHistory P φ hφ)

/-- The base objects: lower overlap components and third-stage defects over the lower output. -/
abbrev CylInterfaceBaseObject (F : Finset (CylAxisDefect P 2 h.finalSurface)) :=
  (cylHistoryOverlapGraph h).ConnectedComponent ⊕ ↥F

/-- Assign `P_C` to a lower component and the two-square physical-column footprint on `φ` to a
third-stage defect. -/
def cylInterfaceBaseAssignedFootprint (F : Finset (CylAxisDefect P 2 h.finalSurface)) :
    CylInterfaceBaseObject h F → Set OrientedReferenceFace :=
  Sum.elim (cylHistoryFootprint h)
    (fun d => axisReferenceFootprint 2 φ (nbhd2 (cylAxisSupportLift P 2 d.val.support)))

/-- The retained excess of a base object. -/
def cylInterfaceBaseObjectExcess (F : Finset (CylAxisDefect P 2 h.finalSurface)) :
    CylInterfaceBaseObject h F → ℝ :=
  Sum.elim (cylHistoryComponentExcess h)
    (fun d => (cylEnergy P d.val.configuration : ℝ) - cylEnergy P h.finalSurface)

/-- The base overlap graph. -/
def cylInterfaceBaseOverlapGraph (F : Finset (CylAxisDefect P 2 h.finalSurface)) :
    SimpleGraph (CylInterfaceBaseObject h F) where
  Adj a b := a ≠ b ∧
    (cylInterfaceBaseAssignedFootprint h F a ∩ cylInterfaceBaseAssignedFootprint h F b).Nonempty
  symm := ⟨by
    intro a b hab
    exact ⟨hab.1.symm, by simpa [Set.inter_comm] using hab.2⟩⟩
  loopless := ⟨fun a ha => ha.1 rfl⟩

/-- A base component, with its union footprint `P` and excess `E = E₁ + E₂ + E₃`. -/
def cylInterfaceBaseFootprintComponents (F : Finset (CylAxisDefect P 2 h.finalSurface))
    (C : (cylInterfaceBaseOverlapGraph h F).ConnectedComponent) :
    Set OrientedReferenceFace × ℝ :=
  (⋃ d ∈ C.supp, cylInterfaceBaseAssignedFootprint h F d,
    ∑ d : CylInterfaceBaseObject h F,
      if d ∈ C.supp then cylInterfaceBaseObjectExcess h F d else 0)

/-- The lower base object of a lower defect. -/
def cylInterfaceLowerBaseObject (F : Finset (CylAxisDefect P 2 h.finalSurface))
    (d : CylHistoryDefect h) : CylInterfaceBaseObject h F :=
  Sum.inl ((cylHistoryOverlapGraph h).connectedComponentMk d)

/-- Apply existing separated states on their supports and a new reference elsewhere. -/
def rebaseCylAxisDefectPatch {i : Fin 3} {τ : Cube → Bool}
    (F : Finset (CylAxisDefect P i τ)) (hF : CylAxisDefectFamilySeparated F)
    (τ' : Cube → Bool) (c : Cube) : Bool :=
  if ∃ d ∈ F, axisPlanePoint i c ∈ cylAxisSupportLift P i d.support then
    combineCylAxisDefectFamily P i τ F hF c else τ' c

variable (F : Finset (CylAxisDefect P 2 h.finalSurface))
  (keep : (cylInterfaceBaseOverlapGraph h F).ConnectedComponent → Prop)

/-- Outer states of the selected base groups. -/
def cylInterfaceRetainedOuterDefects :=
  h.outerDefects.filter (fun a => ∃ ha : a ∈ h.outerDefects,
    keep ((cylInterfaceBaseOverlapGraph h F).connectedComponentMk
      (cylInterfaceLowerBaseObject h F (Sum.inl ⟨a, ha⟩))))

/-- Inner states of the selected base groups. -/
def cylInterfaceRetainedInnerDefects :=
  h.innerDefects.filter (fun g => ∃ hg : g ∈ h.innerDefects,
    keep ((cylInterfaceBaseOverlapGraph h F).connectedComponentMk
      (cylInterfaceLowerBaseObject h F (Sum.inr ⟨g, hg⟩))))

theorem cylInterfaceRetainedOuterDefects_separated :
    CylAxisDefectFamilySeparated (cylInterfaceRetainedOuterDefects h F keep) := by
  intro d hd e he hne
  exact h.outerSeparated d (Finset.mem_filter.mp hd).1 e (Finset.mem_filter.mp he).1 hne

theorem cylInterfaceRetainedInnerDefects_separated :
    CylAxisDefectFamilySeparated (cylInterfaceRetainedInnerDefects h F keep) := by
  intro d hd e he hne
  exact h.innerSeparated d (Finset.mem_filter.mp hd).1 e (Finset.mem_filter.mp he).1 hne

/-- The intermediate configuration recomputed from the retained outer states. -/
def cylInterfaceRestrictedIntermediate : Cube → Bool :=
  combineCylAxisDefectFamily P 0 φ (cylInterfaceRetainedOuterDefects h F keep)
    (cylInterfaceRetainedOuterDefects_separated h F keep)

/-- The output recomputed from retained inner states over the new intermediate configuration. -/
def cylInterfaceRestrictedOutput : Cube → Bool :=
  rebaseCylAxisDefectPatch (cylInterfaceRetainedInnerDefects h F keep)
    (cylInterfaceRetainedInnerDefects_separated h F keep)
    (cylInterfaceRestrictedIntermediate h F keep)

end Lower

section Complete

variable {φ : Cube → Bool} {hφ : IsMonotoneSurface φ} (X : CylCompleteHistory P φ hφ)
  (keep : (cylInterfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop)

/-- Third-stage states in the selected base groups. -/
def cylInterfaceRetainedVerticalDefects :=
  X.verticalDefects.filter fun d => ∃ hd : d ∈ X.verticalDefects,
    keep ((cylInterfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
      (Sum.inr ⟨d, hd⟩))

theorem cylInterfaceRetainedVerticalDefects_separated :
    CylAxisDefectFamilySeparated (cylInterfaceRetainedVerticalDefects X keep) := by
  intro d hd e he hne
  exact X.verticalSeparated d (Finset.mem_filter.mp hd).1 e (Finset.mem_filter.mp he).1 hne

/-- The third-stage configuration reconstructed after whole-group restriction. -/
def cylInterfaceRestrictedInterface : Cube → Bool :=
  rebaseCylAxisDefectPatch (cylInterfaceRetainedVerticalDefects X keep)
    (cylInterfaceRetainedVerticalDefects_separated X keep)
    (cylInterfaceRestrictedOutput X.lower X.verticalDefects keep)

variable {keep}

/-- `eq:interface-perturbed-expanded-footprint` on the cylinder of `P`: for a base component,
reconstruct its three configurations in isolation, then close the union of its old support and
all three changed-cube projections in the reference tiling of `φ`. -/
def cylInterfaceExpandedFootprint
    (C : (cylInterfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    Set OrientedReferenceFace :=
  let keep := fun D => D = C
  interfaceReferenceTilingClosure φ
    (projectedFootprintTriangleSupport
        (cylInterfaceBaseFootprintComponents X.lower X.verticalDefects C).1 ∪
      projectCubeSet {c | cylInterfaceRestrictedIntermediate X.lower X.verticalDefects keep c ≠ φ c} ∪
      projectCubeSet {c | cylInterfaceRestrictedOutput X.lower X.verticalDefects keep c ≠ φ c} ∪
      projectCubeSet {c | cylInterfaceRestrictedInterface X keep c ≠ φ c})

end Complete

variable (P)

/-- Oriented plaquette orbits of the cylinder `ℤ³/range P`, with direction and occupied-side
labels. -/
abbrev CylOrientedFace := ((Cube ⧸ P.range) × Fin 3) × Bool

/-- The cylinder orbit of an oriented common-lift face. -/
def cylOrientedFace (q : OrientedReferenceFace) : CylOrientedFace P :=
  ((QuotientAddGroup.mk q.1.1, q.1.2), q.2)

variable {P}

/-- The footprint condition of the a priori bound: the cylinder orbit of the expanded footprint of
every base component lies in `W`. This is `Q_r ⊆ W` for all expanded components `r`, since an
expanded component's footprint is the union of the footprints of its base components. -/
def CylCompleteHistory.ExpandedFootprintsIn {φ : Cube → Bool} {hφ : IsMonotoneSurface φ}
    (X : CylCompleteHistory P φ hφ) (W : Set (CylOrientedFace P)) : Prop :=
  ∀ C : (cylInterfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent,
    cylOrientedFace P '' cylInterfaceExpandedFootprint X C ⊆ W

end
end TiltedIsing.Impl.Interface
end
