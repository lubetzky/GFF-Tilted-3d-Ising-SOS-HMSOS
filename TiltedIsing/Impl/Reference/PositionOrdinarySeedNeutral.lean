-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredInputSeries
public import TiltedIsing.Impl.Reference.PlaneContactsNeutral
import Mathlib.Tactic

/-! # Separate chirality support in the centered ordinary UV seed -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open MeasureTheory TiltedIsing.Impl.RG

/-- Vanishing of the signed retained charge in each raw chirality
implies neutrality in the selected chart's flavour coordinates. -/
theorem planeFlavourNeutral_of_retainedChiralityCharge
    (D : AdaptedInfraredCutoffData) {f : ℕ} (β : Fin f → Bool × Bool)
    (hβ : ∀ ω : Bool,
      (∑ i, if (β i).1 = ω then (if (β i).2 then (1 : ℤ) else -1) else 0) = 0) :
    PlaneFlavourNeutral D β := by
  classical
  let count (ω : Bool) (i : Fin f) : ℤ :=
    if (β i).1 = ω then (if (β i).2 then 1 else -1) else 0
  have h (i : Fin f) : planeColourCharge D (β i) =
      count true i • planeColourCharge D (true, true) +
      count false i • planeColourCharge D (false, true) := by
    have hOpp (ω : Bool) :
        planeColourCharge D (ω, false) = -planeColourCharge D (ω, true) :=
      eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using planeColourCharge_true_add_false D ω)
    rcases hi : β i with ⟨ω, side⟩
    cases ω <;> cases side <;> simp [count, hi, hOpp]
  change (∑ i, planeColourCharge D (β i)) = 0
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib, ← Finset.sum_smul,
    ← Finset.sum_smul, hβ true, hβ false, zero_smul, zero_smul, add_zero]

/-- Centering and division preserve the separate flavour support of the
ordinary UV rows. Both of the added kinetic words are neutral. -/
theorem nativeCenteredZeroMeasure_neutral_of_chiralitySupport
    (D : AdaptedInfraredCutoffData) (z γ : ℂ)
    (U : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (K : ℤˣ → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hU : ∀ f hf (β : Fin f → Bool × Bool) r, 0 < r → ∀ ω : Bool,
      (∑ i, if (β i).1 = ω then (if (β i).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      U f hf β r = 0) :
    ∀ l, PlaneFlavourNeutral D (nativeCenteredZeroColors l) ∨ nativeCenteredZeroMeasure z γ U K l = 0 := by
  intro l
  rcases l with ⟨f,r,β⟩ | w
  · by_cases h : ∀ ω : Bool,
        (∑ i, if (β i).1 = ω then (if (β i).2 then (1 : ℤ) else -1) else 0) = 0
    · exact Or.inl (planeFlavourNeutral_of_retainedChiralityCharge D β h)
    · push Not at h
      obtain ⟨ω,hω⟩ := h
      exact Or.inr (by
        change ((1+z)⁻¹ ^ (f.val/2) * γ^(r+1)) • U f.val f.property.1 β (r+1) = 0
        rw [hU f.val f.property.1 β (r+1) (Nat.zero_lt_succ _) ω hω, smul_zero])
  · left
    have h : nativeCenteredZeroColors (.inr w) = nativePositionLocalPairColors (decide (w = 1)) := by
      funext i
      fin_cases i <;> rfl
    rw [h]
    exact planeFlavourNeutral_localPairColors D _

end TiltedIsing.Impl.Reference.Packet7R1
