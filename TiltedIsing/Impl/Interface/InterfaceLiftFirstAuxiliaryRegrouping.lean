-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryWindows
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPrimitiveBounds
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryPrescribedSector

/-! # Revised auxiliary expanded regrouping and the full-reference sum

Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]. Regroup the new base components by their
expanded footprint intersections on the matching cylinder.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Sos.EnlargedGas
open TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal
noncomputable section

variable {S : InterfaceMatchingSector}

/-- The interface version of the two-step sum, at the active-step conventions of the matching. -/
def auxiliaryLiftFirstLowerHistorySum (S : InterfaceMatchingSector) (t : ℝ)
    (W : Set (CylOrientedFace (auxiliaryPeriodMap S))) : ℝ≥0∞ :=
  cylLiftFirstLowerHistorySum (hφ := auxiliaryReference_isMonotone S) W t
    (CylLowerAdmissible
      (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 ≠ 0)
      (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 ≠ 0))

/-- Base components of the parallel lift-first auxiliary history. -/
abbrev AuxiliaryLiftFirstBaseComponent (X : AuxiliaryInterfaceHistory S) :=
  (cylLiftFirstInterfaceBaseOverlapGraph X.history.lower X.history.verticalDefects).ConnectedComponent

/-- Orbit footprint of one isolated lift-first base component (§3.3.6 [`sec:interface-perturbed-projected-history`]). -/
def auxiliaryLiftFirstExpandedFootprint (X : AuxiliaryInterfaceHistory S)
    (B : AuxiliaryLiftFirstBaseComponent X) :
    Finset (CylOrientedFace (auxiliaryPeriodMap S)) :=
  (show (cylOrientedFace (auxiliaryPeriodMap S) '' cylLiftFirstInterfaceExpandedFootprint X.history B).Finite
    from by
      obtain ⟨W, hW, _⟩ := auxiliary_referenceOrbitArea S
      have hf := W.finite_toSet
      rw [hW] at hf
      exact hf.subset (Set.image_mono fun _ hq => hq.1)).toFinset

/-- Expanded geometric groups of the revised history, before adding marks (Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
def auxiliaryLiftFirstExpandedComponents (X : AuxiliaryInterfaceHistory S) :
    Finset (Finset (AuxiliaryLiftFirstBaseComponent X)) :=
  mixedComponents (auxiliaryLiftFirstExpandedFootprint X) Finset.univ

/-- The revised expanded overlap graph gives a partition with disjoint footprints
between its distinct connected blocks (Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
theorem auxiliaryLiftFirstExpandedComponents_isOverlapPartition (X : AuxiliaryInterfaceHistory S) :
    IsOverlapPartition (auxiliaryLiftFirstExpandedFootprint X) Finset.univ
      (auxiliaryLiftFirstExpandedComponents X) :=
  mixedComponents_isOverlapPartition _ _

/-- Every lift-first expanded component is contained in the full reference orbit window. -/
theorem auxiliaryLiftFirstExpandedFootprintsIn_reference (X : AuxiliaryInterfaceHistory S) :
    X.history.LiftFirstExpandedFootprintsIn (cylFaces (auxiliaryPeriodMap S) (auxiliaryReference S)) := by
  intro B
  exact Set.image_mono (fun _ hq => hq.1)

/-- The primitive marked sum with a revised expanded-window test. All terms
retain their original spin histories, excesses and contact potentials. -/
def interfaceLiftFirstPrimitiveIn {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (t : ℝ) (W : Set (CylOrientedFace (auxiliaryPeriodMap (U.sectorEquiv s)))) :
    ℝ≥0∞ :=
  let S := U.sectorEquiv s
  if 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2 then
    ∑' X : {X : AuxiliaryInterfaceHistory S // X.history.LiftFirstExpandedFootprintsIn W},
      ENNReal.ofReal (Real.exp (-t * X.val.history.excess +
        interfacePerturbedEnergy U s t X.val.history.interface))
  else ENNReal.ofReal (Real.exp (interfacePerturbedEnergy U s t (auxiliaryReference S)))

/-- For every matching sector the full reference window gives the original primitive sum
(§3.3.7 [`sec:interface-perturbed-positive-completion`]). -/
theorem interfaceLiftFirstPrimitiveIn_reference_eq {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (t : ℝ) :
    interfaceLiftFirstPrimitiveIn U s t
        (cylFaces (auxiliaryPeriodMap (U.sectorEquiv s)) (auxiliaryReference (U.sectorEquiv s))) =
      interfacePerturbedPositivePrimitiveCompletion U s t := by
  unfold interfaceLiftFirstPrimitiveIn interfacePerturbedPositivePrimitiveCompletion
  dsimp only
  split
  · exact (Equiv.subtypeUnivEquiv
      (fun X : AuxiliaryInterfaceHistory (U.sectorEquiv s) =>
        auxiliaryLiftFirstExpandedFootprintsIn_reference X)).tsum_eq
      (fun X => ENNReal.ofReal (Real.exp (-t * X.history.excess +
        interfacePerturbedEnergy U s t X.history.interface)))
  · rfl

end
end TiltedIsing.Impl.Interface
