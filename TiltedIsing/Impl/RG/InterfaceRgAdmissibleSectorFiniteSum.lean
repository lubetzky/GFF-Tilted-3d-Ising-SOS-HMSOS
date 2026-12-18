-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorPatternSum

/-! # Finite signed completion on the actual auxiliary reference window -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Contact" => U.family.Plaquette (some s)
local notation "Ref" => interfacePerturbedContactFaces U s (auxiliaryReference S₀)

/-- The signed enlarged coefficient on the contact carrier of one active
auxiliary matching, with the actual normalized histories and mark weights. -/
def auxiliaryGasActiveContactCoefficient
    (hS : AuxiliarySectorVerticalActive S₀) (β : ℝ) (L : ℕ) (hL : 2 ≤ L)
    (R : ℝ) (hR : 2 ≤ R) (t : ℝ) (P : Finset Contact) : ℝ :=
  let G := auxiliaryNormalizedGasData U s t
  let Q := (auxiliaryGas_exists_enlargedGroupWindows U s hS β L hL R hR).choose
  let Atom := {g : G.Config // IsGroup G.ov g}
  let base : Atom → Finset Contact := fun g => G.pattern g.val
  let window : Atom → Finset Contact := fun g => Q g.val
  ∑' B : SummandFiber base window P, ∏ g ∈ B.val, G.weight g.val

/-- A nonzero enlarged signed coefficient lies on the actual matching
reference, since each atom window does. -/
theorem auxiliaryGasActiveContactCoefficient_eq_zero_of_not_subset
    (hS : AuxiliarySectorVerticalActive S₀) (β : ℝ) (L : ℕ) (hL : 2 ≤ L)
    (R : ℝ) (hR : 2 ≤ R) (t : ℝ) (P : Finset Contact) (hP : ¬ P ⊆ Ref) :
    auxiliaryGasActiveContactCoefficient U s hS β L hL R hR t P = 0 := by
  unfold auxiliaryGasActiveContactCoefficient
  dsimp only
  let G := auxiliaryNormalizedGasData U s t
  let Q := (auxiliaryGas_exists_enlargedGroupWindows U s hS β L hL R hR).choose
  let Atom := {g : G.Config // IsGroup G.ov g}
  let base : Atom → Finset Contact := fun g => G.pattern g.val
  let window : Atom → Finset Contact := fun g => Q g.val
  haveI : IsEmpty (SummandFiber base window P) := by
    refine ⟨fun B => hP ?_⟩
    intro q hq
    rw [← B.2.2] at hq
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hq
    exact ((auxiliaryGas_exists_enlargedGroupWindows U s hS β L hL R hR).choose_spec.1 a.val).2.1 ha
  exact tsum_empty

/-- The active auxiliary primitive is exactly a finite disjoint-pattern
polynomial in the signed enlarged coefficients of its matching reference
(Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem interfaceAuxiliaryPrimitive_eq_finiteEnlargedPatternSum_of_active :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ (s : U.family.Sector) (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
      (β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R),
      let reference := interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s))
      let A : Finset (PatternCollection (U.family.Plaquette (some s))) := (reference.powerset.powerset).subtype
        (fun (F : Finset (Finset (U.family.Plaquette (some s)))) =>
          (F : Set (Finset (U.family.Plaquette (some s)))).Pairwise Disjoint)
      interfacePerturbedPositivePrimitiveCompletion U s t =
        ENNReal.ofReal (∑ F ∈ A, ∏ P : F.val,
          auxiliaryGasActiveContactCoefficient U s hS β L hL R hR t P.val) := by
  obtain ⟨t₀, ht₀⟩ := interfaceAuxiliaryPrimitive_eq_enlargedPatternSum_of_active U
  refine ⟨t₀, ?_⟩
  intro t ht s hS β L hL R hR reference A
  let c := auxiliaryGasActiveContactCoefficient U s hS β L hL R hR t
  suffices (∑' F : PatternCollection (U.family.Plaquette (some s)), ∏ P : F.val, c P.val) =
      ∑ F ∈ A, ∏ P : F.val, c P.val by
    exact (ht₀ t ht s hS β L hL R hR).trans (congrArg ENNReal.ofReal this)
  apply tsum_eq_sum
  intro F hF
  have hex : ∃ P ∈ F.val, ¬ P ⊆ reference := by
    by_contra! h
    exact hF (Finset.mem_subtype.mpr (Finset.mem_powerset.mpr
      (fun P hP => Finset.mem_powerset.mpr (h P hP))))
  obtain ⟨P, hP, hnot⟩ := hex
  let a : F.val := ⟨P, hP⟩
  have hc : c a.val = 0 :=
    auxiliaryGasActiveContactCoefficient_eq_zero_of_not_subset U s hS β L hL R hR t P hnot
  exact Finset.prod_eq_zero (Finset.mem_univ a) hc

end
end TiltedIsing.Impl.RG
