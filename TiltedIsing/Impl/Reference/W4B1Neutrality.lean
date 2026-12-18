-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4B1LabelAtoms
public import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorSupport
import Mathlib.Tactic

/-! # Flavour charge, chirality charge and the vanishing sectors of the endpoint symbol (B1)

A jet word with nonzero flavour charge has a plane colour word with nonzero chirality charge in
some chirality, and the endpoint `ν` vanishes there (the hypothesis `hν0`, proved for the selected
endpoint in `selectedOrdinaryUVEndpoint_eq_zero_of_chirality`).  Consequently the signed continuum
endpoint symbol vanishes on charged words.  Zero flavour charge implies balanced labels, hence
even degree. -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters

private theorem flavorCharge_add (a : Fin 4) :
    referenceFlavorCharge a 0 + referenceFlavorCharge a 1 = if a.val % 2 = 0 then 1 else -1 := by
  fin_cases a <;>
    simp [referenceFlavorCharge, jetKernelOneStepFlavorCharge, infraredLabelFlavor]

/-- A word of zero flavour charge has balanced labels. -/
theorem infraredBalanced_of_flavorCharge_zero {n : ℕ} (β : Fin n → Fin 4)
    (h : ∑ i, referenceFlavorCharge (β i) = 0) : InfraredBalancedLabels β := by
  classical
  have h0 : ∑ i, referenceFlavorCharge (β i) 0 = 0 := by
    have := congrFun h 0
    simpa [Finset.sum_apply] using this
  have h1 : ∑ i, referenceFlavorCharge (β i) 1 = 0 := by
    have := congrFun h 1
    simpa [Finset.sum_apply] using this
  have hsum : ∑ i, (if (β i).val % 2 = 0 then (1 : ℤ) else -1) = 0 := by
    have := congrArg₂ (· + ·) h0 h1
    rw [← Finset.sum_add_distrib] at this
    simpa [flavorCharge_add] using this
  rw [Finset.sum_ite] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg] at hsum
  have hnot : (Finset.univ.filter fun i => ¬ (β i).val % 2 = 0) =
      Finset.univ.filter fun i => (β i).val % 2 = 1 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hnot] at hsum
  unfold InfraredBalancedLabels
  omega

/-- Zero flavour charge implies even degree. -/
theorem even_of_flavorCharge_zero {n : ℕ} (β : Fin n → Fin 4)
    (h : ∑ i, referenceFlavorCharge (β i) = 0) : Even n := by
  obtain ⟨m, hm⟩ := infraredBalancedLabels_even β (infraredBalanced_of_flavorCharge_zero β h)
  exact ⟨m, by omega⟩

/-- The chirality charge of a colour word. -/
@[expose] def colourChiralityCharge {n : ℕ} (col : Fin n → Bool × Bool) (ω : Bool) : ℤ :=
  ∑ k, if (col k).1 = ω then (if (col k).2 then (1 : ℤ) else -1) else 0

private theorem planeColour_charge (D : AdaptedInfraredCutoffData) (a : Fin 4) (v : Fin 2) :
    (if (planeColourOfLabel D a).1 = decide (referenceLatticeOrientedFlavor D v = 0) then
        (if (planeColourOfLabel D a).2 then (1 : ℤ) else -1) else 0) =
      -referenceFlavorCharge a v := by
  by_cases h : 0 < (referenceLatticeAdaptedMatrix D).det
  · fin_cases a <;> fin_cases v <;>
      simp [planeColourOfLabel, packet7C3NativeModeChirality, packet7C3NativeModeColour,
        infraredLabelFlavor, referenceLatticeOrientedFlavor, referenceFlavorCharge,
        jetKernelOneStepFlavorCharge, h]
  · fin_cases a <;> fin_cases v <;>
      simp [planeColourOfLabel, packet7C3NativeModeChirality, packet7C3NativeModeColour,
        infraredLabelFlavor, referenceLatticeOrientedFlavor, referenceLatticeFlavorSwap,
        referenceFlavorCharge, jetKernelOneStepFlavorCharge, h]

/-- The flavour charge of a jet word in the flavour `v` is minus the chirality charge of its plane
colour word in the chirality of `v`. -/
theorem flavorCharge_apply_eq_neg_colourChiralityCharge (D : AdaptedInfraredCutoffData) {n : ℕ}
    (β : Fin n → Fin 4) (v : Fin 2) :
    (∑ i, referenceFlavorCharge (β i)) v =
      -colourChiralityCharge (fun k => planeColourOfLabel D (β k))
        (decide (referenceLatticeOrientedFlavor D v = 0)) := by
  unfold colourChiralityCharge
  simp only [planeColour_charge, Finset.sum_neg_distrib, neg_neg]
  rw [Finset.sum_apply]

/-- A colour match with a colour word of zero chirality charges forces zero flavour charge. -/
theorem flavorCharge_eq_zero_of_colourMatch (D : AdaptedInfraredCutoffData) {n : ℕ}
    (β : Fin n → Fin 4) (π : Equiv.Perm (Fin n)) (col : Fin n → Bool × Bool)
    (hmatch : ∀ x, planeColourOfLabel D (β (π x)) = col x)
    (hcol : ∀ ω, colourChiralityCharge col ω = 0) :
    ∑ i, referenceFlavorCharge (β i) = 0 := by
  funext v
  rw [flavorCharge_apply_eq_neg_colourChiralityCharge]
  have h1 : colourChiralityCharge (fun k => planeColourOfLabel D (β k))
      (decide (referenceLatticeOrientedFlavor D v = 0)) =
      colourChiralityCharge col (decide (referenceLatticeOrientedFlavor D v = 0)) := by
    unfold colourChiralityCharge
    rw [← Equiv.sum_comp π]
    refine Finset.sum_congr rfl fun x _ => ?_
    have := hmatch x
    simp only [this]
  rw [h1, hcol]
  simp

/-- A word with nonzero flavour charge has a plane colour word with nonzero chirality charge. -/
theorem exists_chiralityCharge_ne_zero_of_flavorCharge_ne_zero (D : AdaptedInfraredCutoffData)
    {n : ℕ} (β : Fin n → Fin 4) (h : ∑ i, referenceFlavorCharge (β i) ≠ 0) :
    ∃ ω : Bool, colourChiralityCharge (fun k => planeColourOfLabel D (β k)) ω ≠ 0 := by
  classical
  obtain ⟨v, hv⟩ : ∃ v, (∑ i, referenceFlavorCharge (β i)) v ≠ 0 := by
    by_contra hcon
    exact h (funext fun v => by_contra fun hv => hcon ⟨v, hv⟩)
  refine ⟨decide (referenceLatticeOrientedFlavor D v = 0), ?_⟩
  unfold colourChiralityCharge
  simp only [planeColour_charge, Finset.sum_neg_distrib]
  rw [Finset.sum_apply] at hv
  simpa using hv

/-- The signed continuum endpoint symbol of the physical coefficients vanishes on words of
nonzero flavour charge, if the endpoint vanishes on colour words of nonzero chirality charge. -/
theorem endpointSymbol_physical_eq_zero_of_charged (D : AdaptedInfraredCutoffData)
    (U : ∀ f : ℕ, (Fin f → Bool × Bool) → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hU0 : ∀ f (col : Fin f → Bool × Bool) (ω : Bool), colourChiralityCharge col ω ≠ 0 →
      U f col = 0)
    (n : ℕ) (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ)
    (h : ∑ i, referenceFlavorCharge (α i) ≠ 0) :
    o4ContinuumEndpointSymbol (packet7C3OrdinaryPhysicalCoefficients D U) (n + 1) α q = 0 := by
  classical
  unfold o4ContinuumEndpointSymbol
  refine Finset.sum_eq_zero fun π _ => ?_
  have hπ : ∑ i, referenceFlavorCharge ((α ∘ π) i) ≠ 0 := by
    rwa [show (∑ i, referenceFlavorCharge ((α ∘ π) i)) = ∑ i, referenceFlavorCharge (α i) from
      Equiv.sum_comp π (fun i => referenceFlavorCharge (α i))]
  obtain ⟨ω, hω⟩ := exists_chiralityCharge_ne_zero_of_flavorCharge_ne_zero D (α ∘ π) hπ
  have hlabel : packet7C3SeedLabelEquiv D (n + 2) (referenceTorus_jetToLabel ∘ (α ∘ π)) =
      fun x => planeColourOfLabel D ((α ∘ π) x) :=
    seedLabelEquiv_jetToLabel_eq_planeColour D (α ∘ π)
  have hz : U (n + 2) (packet7C3SeedLabelEquiv D (n + 2) (referenceTorus_jetToLabel ∘ (α ∘ π))) =
      0 := by
    rw [hlabel]
    exact hU0 _ _ ω hω
  simp only [referencePlanar_endpointMarks, referenceTorus_uvLimitMarkMeasure,
    packet7C3OrdinaryPhysicalCoefficients, hz, VectorMeasure.map_zero]
  split_ifs <;> simp

end TiltedIsing.Impl.Reference.Packet7R1
