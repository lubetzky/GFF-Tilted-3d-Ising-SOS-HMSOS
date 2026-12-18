-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryRegrouping
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryChangeCard

/-! # Normalized block carrier for the revised auxiliary gas

Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`].
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

variable {S : InterfaceMatchingSector}

/-- All reference face orbits in a revised history's expanded window. -/
def auxiliaryLiftFirstExpandedFaces (X : AuxiliaryInterfaceHistory S) :
    Finset (CylOrientedFace (auxiliaryPeriodMap S)) :=
  Finset.univ.biUnion (auxiliaryLiftFirstExpandedFootprint X)

/-- A normalized history on the revised carrier consists of a single
expanded overlap group. -/
abbrev AuxiliaryLiftFirstNormalizedBlock (S : InterfaceMatchingSector) :=
  {X : AuxiliaryInterfaceHistory S // auxiliaryLiftFirstExpandedComponents X = {Finset.univ}}

/-- The revised normalized history's full window, in the contact face coordinates. -/
def auxiliaryLiftFirstNormalizedBlockFootprint {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (B : AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv s)) :
    Finset (U.family.Plaquette (some s)) :=
  auxiliaryWindowContactFaces U s (auxiliaryLiftFirstExpandedFaces B.val)

/-- A family of revised normalized histories with pairwise disjoint windows. -/
abbrev AuxiliaryLiftFirstCompatibleBlocks (S : InterfaceMatchingSector) :=
  {F : Finset (AuxiliaryLiftFirstNormalizedBlock S) //
    (↑F : Set (AuxiliaryLiftFirstNormalizedBlock S)).Pairwise
      (fun A B => Disjoint (auxiliaryLiftFirstExpandedFaces A.val) (auxiliaryLiftFirstExpandedFaces B.val))}

/-- A history's expanded-window test is exactly containment of its orbit union. -/
theorem auxiliaryLiftFirstExpandedFootprintsIn_iff (X : AuxiliaryInterfaceHistory S)
    (W : Set (CylOrientedFace (auxiliaryPeriodMap S))) :
    X.history.LiftFirstExpandedFootprintsIn W ↔ (auxiliaryLiftFirstExpandedFaces X : Set _) ⊆ W := by
  constructor
  · intro h q hq
    obtain ⟨B, _, hB⟩ := Finset.mem_biUnion.mp hq
    apply h B
    simpa only [← Finset.mem_coe, auxiliaryLiftFirstExpandedFootprint, Set.Finite.coe_toFinset] using hB
  · rintro h B q hq
    apply h
    apply Finset.mem_biUnion.mpr
    refine ⟨B, Finset.mem_univ _, ?_⟩
    simpa only [← Finset.mem_coe, auxiliaryLiftFirstExpandedFootprint, Set.Finite.coe_toFinset] using hq

end
end TiltedIsing.Impl.Interface
