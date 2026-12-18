-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstFootprint
public import TiltedIsing.Impl.Interface.InterfacePerturbedExpandedFootprints

/-! # Lift-first auxiliary history components

§3.2 [`sec:sos`]; §3.3.3 [`sec:interface-components`]; §3.3.6 [`sec:interface-perturbed-projected-history`]. Both lower
stages and the final tiling assignment use lift-first selection. The base
overlap graph and its isolated reconstructions use that same assignment.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube}

section Lower

variable {φ : Cube → Bool} {hφ : IsMonotoneSurface φ}

/-- `P_α` on the common lift. -/
def cylLiftFirstHistoryOuterFootprint (h : CylTwoStepHistory P φ hφ) (a : CylHistoryOuterDefect h) :
    Set OrientedReferenceFace :=
  cylLiftFirstFaces P 0 φ a.val.support

/-- The carrier relation of the physical `historyFaceCarrier`. -/
def cylLiftFirstHistoryFaceCarrier (h : CylTwoStepHistory P φ hφ) (q : OrientedReferenceFace) :
    Set OrientedReferenceFace :=
  {r | r = q ∧ q ∈ orientedReferenceFaces h.intermediate ∩ orientedReferenceFaces φ} ∪
    {r | ∃ a : CylHistoryOuterDefect h,
      q ∈ cylAxisDefectAddedFaces a.val ∧ r ∈ cylLiftFirstHistoryOuterFootprint h a}

/-- `Q_γ` on the intermediate surface. -/
def cylLiftFirstHistoryInnerFootprint (h : CylTwoStepHistory P φ hφ) (g : CylHistoryInnerDefect h) :
    Set OrientedReferenceFace :=
  cylLiftFirstFaces P 1 h.intermediate g.val.support

/-- `R_γ`, the union of carriers of inner-footprint faces. -/
def cylLiftFirstHistoryCarriedFootprint (h : CylTwoStepHistory P φ hφ) (g : CylHistoryInnerDefect h) :
    Set OrientedReferenceFace :=
  ⋃ q ∈ cylLiftFirstHistoryInnerFootprint h g, cylLiftFirstHistoryFaceCarrier h q

/-- Assign `P_α` to an outer defect and `R_γ` to an inner defect. -/
def cylLiftFirstHistoryAssignedFootprint (h : CylTwoStepHistory P φ hφ) :
    CylHistoryDefect h → Set OrientedReferenceFace :=
  Sum.elim (cylLiftFirstHistoryOuterFootprint h) (cylLiftFirstHistoryCarriedFootprint h)

/-- Distinct defects are joined when their assigned footprints share a reference plaquette. -/
def cylLiftFirstHistoryOverlapGraph (h : CylTwoStepHistory P φ hφ) :
    SimpleGraph (CylHistoryDefect h) where
  Adj a b := a ≠ b ∧ (cylLiftFirstHistoryAssignedFootprint h a ∩ cylLiftFirstHistoryAssignedFootprint h b).Nonempty
  symm := ⟨by
    intro a b hab
    exact ⟨hab.1.symm, by simpa [Set.inter_comm] using hab.2⟩⟩
  loopless := ⟨fun a ha => ha.1 rfl⟩

/-- The footprint of a lower-history component. -/
def cylLiftFirstHistoryFootprint (h : CylTwoStepHistory P φ hφ)
    (C : (cylLiftFirstHistoryOverlapGraph h).ConnectedComponent) : Set OrientedReferenceFace :=
  ⋃ d ∈ C.supp, cylLiftFirstHistoryAssignedFootprint h d

/-- Sum of the retained excesses in a lower overlap component. -/
def cylLiftFirstHistoryComponentExcess (h : CylTwoStepHistory P φ hφ)
    (C : (cylLiftFirstHistoryOverlapGraph h).ConnectedComponent) : ℝ :=
  ∑ d : CylHistoryDefect h, if d ∈ C.supp then cylHistoryDefectExcess h d else 0

variable (h : CylTwoStepHistory P φ hφ)

/-- The base objects: lower overlap components and third-stage defects over the lower output. -/
abbrev CylLiftFirstInterfaceBaseObject (F : Finset (CylAxisDefect P 2 h.finalSurface)) :=
  (cylLiftFirstHistoryOverlapGraph h).ConnectedComponent ⊕ ↥F

/-- Assign `P_C` to a lower component and the two-square physical-column footprint on `φ` to a
third-stage defect. -/
def cylLiftFirstInterfaceBaseAssignedFootprint (F : Finset (CylAxisDefect P 2 h.finalSurface)) :
    CylLiftFirstInterfaceBaseObject h F → Set OrientedReferenceFace :=
  Sum.elim (cylLiftFirstHistoryFootprint h)
    (fun d => cylLiftFirstFaces P 2 φ d.val.support)

/-- The retained excess of a base object. -/
def cylLiftFirstInterfaceBaseObjectExcess (F : Finset (CylAxisDefect P 2 h.finalSurface)) :
    CylLiftFirstInterfaceBaseObject h F → ℝ :=
  Sum.elim (cylLiftFirstHistoryComponentExcess h)
    (fun d => (cylEnergy P d.val.configuration : ℝ) - cylEnergy P h.finalSurface)

/-- The base overlap graph. -/
def cylLiftFirstInterfaceBaseOverlapGraph (F : Finset (CylAxisDefect P 2 h.finalSurface)) :
    SimpleGraph (CylLiftFirstInterfaceBaseObject h F) where
  Adj a b := a ≠ b ∧
    (cylLiftFirstInterfaceBaseAssignedFootprint h F a ∩ cylLiftFirstInterfaceBaseAssignedFootprint h F b).Nonempty
  symm := ⟨by
    intro a b hab
    exact ⟨hab.1.symm, by simpa [Set.inter_comm] using hab.2⟩⟩
  loopless := ⟨fun a ha => ha.1 rfl⟩

/-- A base component, with its union footprint `P` and excess `E = E₁ + E₂ + E₃`. -/
def cylLiftFirstInterfaceBaseFootprintComponents (F : Finset (CylAxisDefect P 2 h.finalSurface))
    (C : (cylLiftFirstInterfaceBaseOverlapGraph h F).ConnectedComponent) :
    Set OrientedReferenceFace × ℝ :=
  (⋃ d ∈ C.supp, cylLiftFirstInterfaceBaseAssignedFootprint h F d,
    ∑ d : CylLiftFirstInterfaceBaseObject h F,
      if d ∈ C.supp then cylLiftFirstInterfaceBaseObjectExcess h F d else 0)

/-- The lower base object of a lower defect. -/
def cylLiftFirstInterfaceLowerBaseObject (F : Finset (CylAxisDefect P 2 h.finalSurface))
    (d : CylHistoryDefect h) : CylLiftFirstInterfaceBaseObject h F :=
  Sum.inl ((cylLiftFirstHistoryOverlapGraph h).connectedComponentMk d)

variable (F : Finset (CylAxisDefect P 2 h.finalSurface))
  (keep : (cylLiftFirstInterfaceBaseOverlapGraph h F).ConnectedComponent → Prop)

/-- Outer states of the selected base groups. -/
def cylLiftFirstInterfaceRetainedOuterDefects :=
  h.outerDefects.filter (fun a => ∃ ha : a ∈ h.outerDefects,
    keep ((cylLiftFirstInterfaceBaseOverlapGraph h F).connectedComponentMk
      (cylLiftFirstInterfaceLowerBaseObject h F (Sum.inl ⟨a, ha⟩))))

/-- Inner states of the selected base groups. -/
def cylLiftFirstInterfaceRetainedInnerDefects :=
  h.innerDefects.filter (fun g => ∃ hg : g ∈ h.innerDefects,
    keep ((cylLiftFirstInterfaceBaseOverlapGraph h F).connectedComponentMk
      (cylLiftFirstInterfaceLowerBaseObject h F (Sum.inr ⟨g, hg⟩))))

theorem cylLiftFirstInterfaceRetainedOuterDefects_separated :
    CylAxisDefectFamilySeparated (cylLiftFirstInterfaceRetainedOuterDefects h F keep) := by
  intro d hd e he hne
  exact h.outerSeparated d (Finset.mem_filter.mp hd).1 e (Finset.mem_filter.mp he).1 hne

theorem cylLiftFirstInterfaceRetainedInnerDefects_separated :
    CylAxisDefectFamilySeparated (cylLiftFirstInterfaceRetainedInnerDefects h F keep) := by
  intro d hd e he hne
  exact h.innerSeparated d (Finset.mem_filter.mp hd).1 e (Finset.mem_filter.mp he).1 hne

/-- The intermediate configuration recomputed from the retained outer states. -/
def cylLiftFirstInterfaceRestrictedIntermediate : Cube → Bool :=
  combineCylAxisDefectFamily P 0 φ (cylLiftFirstInterfaceRetainedOuterDefects h F keep)
    (cylLiftFirstInterfaceRetainedOuterDefects_separated h F keep)

/-- The output recomputed from retained inner states over the new intermediate configuration. -/
def cylLiftFirstInterfaceRestrictedOutput : Cube → Bool :=
  rebaseCylAxisDefectPatch (cylLiftFirstInterfaceRetainedInnerDefects h F keep)
    (cylLiftFirstInterfaceRetainedInnerDefects_separated h F keep)
    (cylLiftFirstInterfaceRestrictedIntermediate h F keep)

end Lower

section Complete

variable {φ : Cube → Bool} {hφ : IsMonotoneSurface φ} (X : CylCompleteHistory P φ hφ)
  (keep : (cylLiftFirstInterfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop)

/-- Third-stage states in the selected base groups. -/
def cylLiftFirstInterfaceRetainedVerticalDefects :=
  X.verticalDefects.filter fun d => ∃ hd : d ∈ X.verticalDefects,
    keep ((cylLiftFirstInterfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
      (Sum.inr ⟨d, hd⟩))

theorem cylLiftFirstInterfaceRetainedVerticalDefects_separated :
    CylAxisDefectFamilySeparated (cylLiftFirstInterfaceRetainedVerticalDefects X keep) := by
  intro d hd e he hne
  exact X.verticalSeparated d (Finset.mem_filter.mp hd).1 e (Finset.mem_filter.mp he).1 hne

/-- The third-stage configuration reconstructed after whole-group restriction. -/
def cylLiftFirstInterfaceRestrictedInterface : Cube → Bool :=
  rebaseCylAxisDefectPatch (cylLiftFirstInterfaceRetainedVerticalDefects X keep)
    (cylLiftFirstInterfaceRetainedVerticalDefects_separated X keep)
    (cylLiftFirstInterfaceRestrictedOutput X.lower X.verticalDefects keep)

variable {keep}

/-- `eq:interface-perturbed-expanded-footprint` on the cylinder of `P`: for a base component,
reconstruct its three configurations in isolation, then close the union of its old support and
all three changed-cube projections in the reference tiling of `φ`. -/
def cylLiftFirstInterfaceExpandedFootprint
    (C : (cylLiftFirstInterfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    Set OrientedReferenceFace :=
  let keep := fun D => D = C
  interfaceExpandedFootprintFromData φ
    (cylLiftFirstInterfaceBaseFootprintComponents X.lower X.verticalDefects C).1
    (cylLiftFirstInterfaceRestrictedIntermediate X.lower X.verticalDefects keep)
    (cylLiftFirstInterfaceRestrictedOutput X.lower X.verticalDefects keep)
    (cylLiftFirstInterfaceRestrictedInterface X keep)

end Complete

section Complete

variable {φ : Cube → Bool} {hφ : IsMonotoneSurface φ} (X : CylCompleteHistory P φ hφ)

/-- The third-stage footprint read on the actual sorted graph, for the
one-step estimate (§3.3.2 [`sec:interface-first-fiber`]). -/
def cylLiftFirstThirdReferenceFootprint (d : ↥X.verticalDefects) :
    Set OrientedReferenceFace :=
  cylLiftFirstFaces P 2 X.lower.finalSurface d.val.support

/-- The exact quotient footprints tested by the revised expanded-window
restriction (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/
def CylCompleteHistory.LiftFirstExpandedFootprintsIn (W : Set (CylOrientedFace P)) : Prop :=
  ∀ C : (cylLiftFirstInterfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent,
    cylOrientedFace P '' cylLiftFirstInterfaceExpandedFootprint X C ⊆ W

end Complete

end
end TiltedIsing.Impl.Interface
