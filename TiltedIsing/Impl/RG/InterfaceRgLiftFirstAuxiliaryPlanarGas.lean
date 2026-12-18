-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarWeightEquiv
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarReferenceMarks
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAbstract

/-! # Normalized lift-first gas on a finite planar pattern -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀)
variable (φ : PlanarFootprintReference) (P : Finset (HexVertex × HexVertex))

/-- An isolated normalized history contained in the planar window, through
the lift-first expansion of each of its base components. -/
abbrev AuxiliaryLiftFirstPlanarWindowBlock :=
  {B : AuxiliaryLiftFirstPlanarNormalizedBlock φ //
    ∀ C, projectedFootprintTriangleSupport (auxiliaryLiftFirstPlanarExpandedComponent B.val C) ⊆
      (triangleSupport P : Set HexVertex)}

/-- The plane label carrier test uses the full projected carrier of the
label, including the faces with no reference contact. -/
abbrev AuxiliaryLiftFirstPlanarWindowLabel :=
  {x : U.family.Label none // U.projectedCarrier none x ⊆ (triangleSupport P : Set HexVertex)}

/-- The sector perturbation's planar reference marks, indexed by their
actual incident reference face. -/
abbrev AuxiliaryLiftFirstPlanarWindowReferenceMark :=
  Σ x : AuxiliaryLiftFirstPlanarWindowLabel U P, ↥(auxiliaryLiftFirstPlanarReferenceMarkSites U φ.spin x.val)

abbrev AuxiliaryLiftFirstPlanarMarkLabel :=
  AuxiliaryLiftFirstPlanarWindowReferenceMark U φ P ⊕ AuxiliaryLiftFirstPlanarWindowLabel U P

/-- The tile readout of a normalized block is its exact expanded pattern. -/
def auxiliaryLiftFirstPlanarBlockFootprint (B : AuxiliaryLiftFirstPlanarWindowBlock φ P) :
    Finset (HexVertex × HexVertex) :=
  P.filter fun e => ∃ C, ∃ q ∈ auxiliaryLiftFirstPlanarExpandedComponent B.val.val C,
    plaquetteEdge q.1.1 q.1.2 = e

/-- The planar window contains exactly the reference tiles incident to the
projected carrier of the mark. -/
def auxiliaryLiftFirstPlanarMarkFootprint (x : AuxiliaryLiftFirstPlanarMarkLabel U φ P) :
    Finset (HexVertex × HexVertex) :=
  let label := x.elim (fun a => a.1.val) Subtype.val
  P.filter fun e => e.1 ∈ U.projectedCarrier none label ∨ e.2 ∈ U.projectedCarrier none label

/-- An interaction occurrence specifies the exact nonempty subfamily of
blocks seeing its label. A reference occurrence specifies only its face. -/
def AuxiliaryLiftFirstPlanarMarkDecoration : AuxiliaryLiftFirstPlanarMarkLabel U φ P → Type
  | .inl _ => PUnit
  | .inr x => {J : Finset (AuxiliaryLiftFirstPlanarWindowBlock φ P) // J.Nonempty ∧
      ∀ B ∈ J, ¬ Disjoint (auxiliaryLiftFirstPlanarBlockFootprint φ P B)
        (auxiliaryLiftFirstPlanarMarkFootprint U φ P (.inr x))}

/-- The genuine planar normalized blocks and label occurrences, with the
same product and occurrence factorial convention as the torus gas. -/
abbrev auxiliaryLiftFirstPlanarWindowGas (t : ℝ) : GasData (HexVertex × HexVertex) where
  Comp := AuxiliaryLiftFirstPlanarWindowBlock φ P
  Lab := AuxiliaryLiftFirstPlanarMarkLabel U φ P
  Mk := AuxiliaryLiftFirstPlanarMarkDecoration U φ P
  cf := auxiliaryLiftFirstPlanarBlockFootprint φ P
  lf := auxiliaryLiftFirstPlanarMarkFootprint U φ P
  compat A B := Disjoint (auxiliaryLiftFirstPlanarBlockFootprint φ P A)
    (auxiliaryLiftFirstPlanarBlockFootprint φ P B)
  compat_of_disjoint := fun _ _ h => h
  cw B := Real.exp (-t * B.val.val.excess)
  mw x := match x with
    | .inl a => fun _ => contactActivity U.family t none a.1.val /
        ((auxiliaryLiftFirstPlanarReferenceMarkSites U φ.spin a.1.val).card : ℝ)
    | .inr x => fun J => contactActivity U.family t none x.val *
        (interfacePerturbedMobiusCoefficient
          (auxiliaryLiftFirstPlanarNormalizedContact U x.val φ.spin
            (fun B : AuxiliaryLiftFirstPlanarWindowBlock φ P => B.val.val.interface.val)) J.val : ℝ)
  req x := match x with
    | .inl _ => fun _ => ∅
    | .inr _ => fun J => J.val
  req_overlap := by
    rintro (x | x) m B hB
    · exact (Finset.notMem_empty _ hB).elim
    · exact m.property.2 B hB

end
end TiltedIsing.Impl.RG
