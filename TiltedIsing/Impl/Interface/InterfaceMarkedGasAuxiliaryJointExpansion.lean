-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryAllSectors
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Joint absolute convergence of the active auxiliary primitive expansion

Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]. The reference face orbits of the whole matching cylinder form
a finite window, so the joint sum follows from the finite-window budget.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge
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

private theorem auxiliaryMarkFootprint_subset_reference
    (X : AuxiliaryInterfaceHistory S)
    (m : AuxiliaryReferenceMark U s ⊕ AuxiliaryInteractionMark U s X) :
    auxiliaryMarkFootprint U s X m ⊆ interfacePerturbedContactFaces U s ref := by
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
theorem interfaceAuxiliaryPrimitive_eq_jointMarkedSum :
    ∃ t₀ : ℝ, ∀ t ≥ t₀,
    ∀ (s : U.family.Sector), 0 < lozengeCount
      (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂ (U.sectorEquiv s).matching 2 →
    let f : (Σ X : AuxiliaryInterfaceHistory (U.sectorEquiv s), AuxiliaryHistoryMarkConfig U s X) → ℝ :=
      fun p => auxiliaryHistoryMarkedConfigWeight U s t p.1 p.2
    Summable (fun p => ‖f p‖) ∧
      interfacePerturbedPositivePrimitiveCompletion U s t = ENNReal.ofReal (∑' p, f p) := by
  obtain ⟨C, c, tb, _, _, hbudget⟩ := interfaceAuxiliaryMarkedAllSectors_absBudget U
  refine ⟨max U.threshold tb, ?_⟩
  intro t ht w hw
  let T := U.sectorEquiv w
  let f : (Σ X : AuxiliaryInterfaceHistory T, AuxiliaryHistoryMarkConfig U w X) → ℝ :=
    fun p => auxiliaryHistoryMarkedConfigWeight U w t p.1 p.2
  obtain ⟨W, hW, _⟩ := auxiliary_referenceOrbitArea T
  have hall (X : AuxiliaryInterfaceHistory T) : X.history.ExpandedFootprintsIn (W : Set _) := by
    intro B p hp
    rw [hW]
    obtain ⟨q, hq, rfl⟩ := hp
    exact ⟨q, hq.1, rfl⟩
  have hmarks (X : AuxiliaryInterfaceHistory T)
      (m : AuxiliaryReferenceMark U w ⊕ AuxiliaryInteractionMark U w X) :
      auxiliaryMarkFootprint U w X m ⊆ auxiliaryWindowContactFaces U w W :=
    (auxiliaryMarkFootprint_subset_reference U w X m).trans
      (fullAuxiliaryWindow_contains_contactFaces U w W hW)
  have hb := hbudget t ((le_max_right _ _).trans ht) w W hW.le
  unfold interfaceAuxiliaryMarkedWindowAbsSum at hb
  rw [ite_eq_left hw] at hb
  simp only [hmarks, implies_true, ite_true] at hb
  have hreindex := (Equiv.subtypeUnivEquiv hall).tsum_eq (fun X : AuxiliaryInterfaceHistory T =>
    ∑' m : AuxiliaryHistoryMarkConfig U w X, ENNReal.ofReal |auxiliaryHistoryMarkedConfigWeight U w t X m|)
  change (∑' X : {X : AuxiliaryInterfaceHistory T // X.history.ExpandedFootprintsIn (W : Set _)},
      ∑' m : AuxiliaryHistoryMarkConfig U w X.1, ENNReal.ofReal
        |auxiliaryHistoryMarkedConfigWeight U w t X.1 m|) = _ at hreindex
  rw [hreindex, ← ENNReal.tsum_sigma] at hb
  have hs : Summable (fun p => ‖f p‖) := by
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _), Real.norm_eq_abs] using
      ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb)
  refine ⟨hs, ?_⟩
  have htU : U.threshold ≤ t := (le_max_left _ _).trans ht
  have hf (X : AuxiliaryInterfaceHistory T) :
      Summable (fun m : AuxiliaryHistoryMarkConfig U w X => f ⟨X, m⟩) :=
    (auxiliaryHistoryMarkedConfigWeight_sum U w t htU X).1.of_norm
  have hX (X : AuxiliaryInterfaceHistory T) : 0 ≤ ∑' m, f ⟨X, m⟩ := by
    change 0 ≤ ∑' m, auxiliaryHistoryMarkedConfigWeight U w t X m
    rw [(auxiliaryHistoryMarkedConfigWeight_sum U w t htU X).2]
    exact Real.exp_nonneg _
  change interfacePerturbedPositivePrimitiveCompletion U w t = ENNReal.ofReal (∑' p, f p)
  rw [hs.of_norm.tsum_sigma, ENNReal.ofReal_tsum_of_nonneg hX (hs.of_norm.sigma)]
  exact interfaceAuxiliaryPrimitive_eq_iteratedMarkedSum U w t htU hw

end
end TiltedIsing.Impl.Interface
