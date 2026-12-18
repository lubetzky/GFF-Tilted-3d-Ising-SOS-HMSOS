-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryExpansion

/-! # The joint signed expansion on a full revised reference window -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S" => U.sectorEquiv s
local notation "P" => auxiliaryPeriodMap S
local notation "ref" => auxiliaryReference S

private theorem fullAuxiliaryWindow_contains_contactFaces
    (W : Finset (CylOrientedFace P))
    (hW : (W : Set _) = cylOrientedFace P '' orientedReferenceFaces ref) :
    interfacePerturbedContactFaces U s ref ⊆ auxiliaryWindowContactFaces U s W := by
  intro p hp
  rw [← Finset.mem_coe, coe_interfacePerturbedContactFaces U s _
    (auxiliaryReference_plaquettes_finite S)] at hp
  obtain ⟨a, ⟨b, hb, rfl⟩, rfl⟩ := hp
  let q : OrientedReferenceFace := (b, ref b.1)
  have hq : q ∈ orientedReferenceFaces ref := ⟨hb, rfl⟩
  refine Finset.mem_image.mpr ⟨cylOrientedFace P q, ?_, rfl⟩
  rw [← Finset.mem_coe, hW]
  exact ⟨q, hq, rfl⟩

private theorem liftFirstMarkFootprint_subset_reference
    (X : AuxiliaryInterfaceHistory S)
    (hS : AuxiliarySectorVerticalActive S)
    (m : AuxiliaryLiftFirstHistoryMark U s X hS) :
    auxiliaryLiftFirstMarkFootprint U s X hS m ⊆ interfacePerturbedContactFaces U s ref := by
  cases m with
  | inl r =>
    intro p hp
    change p ∈ auxiliaryReferenceMarkFootprint U s r at hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact q.property
  | inr v =>
    intro p hp
    change p ∈ (interfaceContactClosurePattern U (some s)
      (interfacePerturbedContactFaces U s ref) v.2).image Subtype.val at hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact q.property

/-- The active auxiliary primitive completion is the jointly absolutely summable series
of labelled marked histories at sufficiently large weight temperature. -/
theorem interfaceLiftFirstAuxiliaryPrimitive_eq_jointMarkedSum :
    ∃ t₀ : ℝ, ∀ t ≥ t₀,
    ∀ (s : U.family.Sector) (hs : AuxiliarySectorVerticalActive (U.sectorEquiv s)),
    let f : (Σ X : AuxiliaryInterfaceHistory (U.sectorEquiv s), AuxiliaryLiftFirstHistoryMarkConfig U s X hs) → ℝ :=
      fun p => auxiliaryLiftFirstHistoryMarkedConfigWeight U s t p.1 hs p.2
    Summable (fun p => ‖f p‖) ∧
      interfacePerturbedPositivePrimitiveCompletion U s t = ENNReal.ofReal (∑' p, f p) := by
  obtain ⟨C, c, tb, _, _, hbudget⟩ := interfaceLiftFirstAuxiliaryMarkedWindow_absBudget U
  refine ⟨max U.threshold tb, ?_⟩
  intro t ht w hw
  let T := U.sectorEquiv w
  let f : (Σ X : AuxiliaryInterfaceHistory T, AuxiliaryLiftFirstHistoryMarkConfig U w X hw) → ℝ :=
    fun p => auxiliaryLiftFirstHistoryMarkedConfigWeight U w t p.1 hw p.2
  obtain ⟨W, hW, _⟩ := auxiliary_referenceOrbitArea T
  have hall (X : AuxiliaryInterfaceHistory T) : X.history.LiftFirstExpandedFootprintsIn (W : Set _) := by
    intro B p hp
    rw [hW]
    obtain ⟨q, hq, rfl⟩ := hp
    exact ⟨q, hq.1, rfl⟩
  have hmarks (X : AuxiliaryInterfaceHistory T)
      (m : AuxiliaryLiftFirstHistoryMark U w X hw) :
      auxiliaryLiftFirstMarkFootprint U w X hw m ⊆ auxiliaryWindowContactFaces U w W :=
    (liftFirstMarkFootprint_subset_reference U w X hw m).trans
      (fullAuxiliaryWindow_contains_contactFaces U w W hW)
  have hb := hbudget t ((le_max_right _ _).trans ht) w hw W hW.le
  simp only [hmarks, implies_true, ite_true] at hb
  have hreindex := (Equiv.subtypeUnivEquiv hall).tsum_eq (fun X : AuxiliaryInterfaceHistory T =>
    ∑' m : AuxiliaryLiftFirstHistoryMarkConfig U w X hw, ENNReal.ofReal |auxiliaryLiftFirstHistoryMarkedConfigWeight U w t X hw m|)
  change (∑' X : {X : AuxiliaryInterfaceHistory T // X.history.LiftFirstExpandedFootprintsIn (W : Set _)},
      ∑' m : AuxiliaryLiftFirstHistoryMarkConfig U w X.1 hw, ENNReal.ofReal
        |auxiliaryLiftFirstHistoryMarkedConfigWeight U w t X.1 hw m|) = _ at hreindex
  rw [hreindex, ← ENNReal.tsum_sigma] at hb
  have hs : Summable (fun p => ‖f p‖) := by
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _), Real.norm_eq_abs] using
      ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb)
  refine ⟨hs, ?_⟩
  have htU : U.threshold ≤ t := (le_max_left _ _).trans ht
  have hX (X : AuxiliaryInterfaceHistory T) : 0 ≤ ∑' m, f ⟨X, m⟩ := by
    change 0 ≤ ∑' m, auxiliaryLiftFirstHistoryMarkedConfigWeight U w t X hw m
    rw [(auxiliaryLiftFirstHistoryMarkedConfigWeight_sum U w X hw t htU).2]
    exact Real.exp_nonneg _
  change interfacePerturbedPositivePrimitiveCompletion U w t = ENNReal.ofReal (∑' p, f p)
  rw [hs.of_norm.tsum_sigma, ENNReal.ofReal_tsum_of_nonneg hX (hs.of_norm.sigma)]
  unfold interfacePerturbedPositivePrimitiveCompletion
  rw [ite_eq_left hw]
  exact tsum_congr (fun X => congrArg ENNReal.ofReal
    (auxiliaryLiftFirstHistoryMarkedConfigWeight_sum U w X hw t htU).2.symm)

end
end TiltedIsing.Impl.Interface
