-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryGasIdentity
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryReferenceGroups

/-! # Signed hard-core completion on every matching cylinder -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Interface.MarkedGas TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal
noncomputable section

/-- An index of finite hard-core families and each family's signed product weight. -/
structure AuxiliarySectorGasPresentation where
  Index : Type
  weight : Index → ℝ

/-- Active cylinders use the normalized marked gas. Inactive cylinders have
only the reference incidences from the third-stage convention. -/
def auxiliarySectorGasPresentation {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (t : ℝ) : AuxiliarySectorGasPresentation :=
  if AuxiliarySectorVerticalActive (U.sectorEquiv s) then
    let G := auxiliaryNormalizedGasData U s t
    { Index := {F : Finset G.Config // ValidFamily G.ov F}
      weight := fun F => ∏ g ∈ F.val, G.weight g }
  else
    { Index := {F : Finset (AuxiliaryReferenceMark U s →₀ ℕ) //
        ValidFamily (AuxiliaryReferenceMarkOverlap U s) F}
      weight := fun F => ∏ g ∈ F.val, auxiliaryReferenceConfigWeight U s t g }

/-- Statement for the signed hard-core gas of Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`].
The perturbation U is fixed before the lower temperature bound. Every matching
sector is quantified after the temperature. The index consists of finite
families of disjoint connected groups on that matching cylinder. In the
zero-vertical case only reference marks occur. The first conclusion gives
absolute summability and the second identifies the signed gas with the actual
positive primitive completion. -/
theorem interfaceAuxiliaryPrimitive_eq_sectorGas {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ s : U.family.Sector,
      let G := auxiliarySectorGasPresentation U s t
      Summable (fun F => ‖G.weight F‖) ∧
        interfacePerturbedPositivePrimitiveCompletion U s t = ENNReal.ofReal (∑' F, G.weight F) := by
  obtain ⟨t₀, ht₀⟩ := interfaceAuxiliaryPrimitive_eq_normalizedGas U
  refine ⟨max t₀ U.threshold, ?_⟩
  intro t ht s
  dsimp only
  by_cases hs : AuxiliarySectorVerticalActive (U.sectorEquiv s)
  · unfold auxiliarySectorGasPresentation
    rw [ite_eq_left hs]
    exact ht₀ t ((le_max_left _ _).trans ht) s hs
  · unfold auxiliarySectorGasPresentation
    rw [ite_eq_right hs]
    have hzero : lozengeCount (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂
        (U.sectorEquiv s).matching 2 = 0 := by
      apply Nat.eq_zero_of_not_pos
      exact hs
    obtain ⟨hSummable, heq⟩ := auxiliaryReferenceGroups_completion_noVertical U s t
      ((le_max_right _ _).trans ht) hzero
    exact ⟨hSummable, heq.symm⟩

end
end TiltedIsing.Impl.Interface
