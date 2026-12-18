-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSymbolLowCongruence
import Mathlib.Tactic

/-! # Isolating one flavor word with actual low fields

 The spectral measure in each slot
stays fixed. Densities for unwanted field labels vanish, so all their
actual derivatives vanish as well.
-/

public section
open Classical MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Select one field label in each occurrence without treating jet labels
as independently variable functions. -/
@[expose] noncomputable def jetLowSelectLabels {R : ℝ} {n : ℕ}
    (α : Fin n → Fin 4) (φ : (i : Fin n) → JetLowFunction R (α i)) : JetLowFamily R n :=
  fun i β => {
    spectralMeasure := (φ i).spectralMeasure
    finite := (φ i).finite
    density := if β = α i then (φ i).density else 0
    density_integrable := by split_ifs; exact (φ i).density_integrable; simp
    support := (φ i).support }

/-- Every derivative of an unwanted label is zero; every derivative
of the selected label is exactly the original field's derivative. -/
theorem jetLowSelectLabels_jetValue {R : ℝ} {n : ℕ}
    (α : Fin n → Fin 4) (φ : (i : Fin n) → JetLowFunction R (α i))
    (i : Fin n) (β : Fin 4) (m : JetMultiIndex) (x : ℤ × ℤ) :
    (jetLowSelectLabels α φ).jetValue i (β, m) x =
      if β = α i then ((φ i).jet m).latticeValue x else 0 := by
  unfold JetLowFamily.jetValue
  rw [JetLowFunction.jet_value_eq_integral_phase]
  by_cases h : β = α i
  · subst β
    simp only [if_true]
    rw [JetLowFunction.latticeValue, JetLowFunction.jet_value_eq_integral_phase]
    simp [jetLowSelectLabels]
  · simp [jetLowSelectLabels, h]

/-- The selected first occurrence supplies summability for every label
and every actual derivative word. -/
theorem jetLowSelectLabels_summableFirst {R : ℝ} {n : ℕ}
    (α : Fin (n + 1) → Fin 4) (φ : (i : Fin (n + 1)) → JetLowFunction R (α i))
    (hφ : ∀ m : JetMultiIndex,
      Summable (fun x : ℤ × ℤ => ‖((φ 0).jet m).latticeValue x‖)) :
    (jetLowSelectLabels α φ).SummableFirst := by
  intro a
  change Summable (fun x : ℤ × ℤ => ‖(jetLowSelectLabels α φ).jetValue 0 (a.1, a.2) x‖)
  simp only [jetLowSelectLabels_jetValue]
  split_ifs
  · exact hφ a.2
  · simp

/-- Selecting one flavor word removes the whole finite flavor sum,
while retaining every actual derivative word and the source factorial. -/
theorem JetKernel.lowForm_selectLabels {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) {R : ℝ} (n : ℕ) (α : Fin (n + 2) → Fin 4)
    (φ : (i : Fin (n + 2)) → JetLowFunction R (α i)) :
    K.lowForm n (jetLowSelectLabels α φ) =
      (Nat.factorial (n + 2) : ℂ)⁻¹ *
        ∑ m : Fin (n + 2) → JetMultiIndex, ∑' x : Fin (n + 2) → ℤ × ℤ,
          K.value (n + 2) (fun i => (α i, m i)) x *
            ∏ i, ((φ i).jet (m i)).latticeValue (x i) := by
  rw [K.lowForm_eq_sum_jetSectors]
  congr 1
  rw [Finset.sum_eq_single α]
  · apply Finset.sum_congr rfl
    intro m _
    unfold sectorForm
    apply tsum_congr
    intro x
    simp only [jetLowSelectLabels_jetValue, if_true]
    have hp := Fin.prod_univ_succ (fun i : Fin (n + 2) =>
      ((φ i).jet (m i)).latticeValue (x i))
    rw [hp]
    exact mul_assoc _ _ _
  · intro β _ hβ
    apply Finset.sum_eq_zero
    intro m _
    unfold sectorForm
    have hne : ∃ i, β i ≠ α i := by
      by_contra hh
      push_neg at hh
      exact hβ (funext hh)
    obtain ⟨i, hi⟩ := hne
    have hz (x : Fin (n + 2) → ℤ × ℤ) :
        (∏ j, (jetLowSelectLabels α φ).jetValue j (β j, m j) (x j)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [jetLowSelectLabels_jetValue, if_neg hi]
    have he (x : Fin (n + 2) → ℤ × ℤ) :
        K.value (n + 2) (fun j => (β j, m j)) x *
          (jetLowSelectLabels α φ).jetValue 0 (β 0, m 0) (x 0) *
            (∏ j : Fin (n + 1),
              (jetLowSelectLabels α φ).jetValue j.succ (β j.succ, m j.succ) (x j.succ)) = 0 := by
      rw [mul_assoc]
      have hp := Fin.prod_univ_succ (fun j : Fin (n + 2) =>
        (jetLowSelectLabels α φ).jetValue j (β j, m j) (x j))
      rw [← hp, hz, mul_zero]
    simp only [he, tsum_zero]
  · simp

/-- Form equivalence identifies the complete derivative-word pairing
of any fixed flavor word against actual low functions. -/
theorem JetKernel.LowEquivalent.selected_pairing_eq
    {p : Fin 2 → ℝ × ℝ} {R : ℝ} {K L : JetKernel p}
    (h : K.LowEquivalent R L) (n : ℕ) (α : Fin (n + 2) → Fin 4)
    (φ : (i : Fin (n + 2)) → JetLowFunction R (α i))
    (hφ : ∀ m : JetMultiIndex,
      Summable (fun x : ℤ × ℤ => ‖((φ 0).jet m).latticeValue x‖)) :
    (∑ m : Fin (n + 2) → JetMultiIndex, ∑' x : Fin (n + 2) → ℤ × ℤ,
      K.value (n + 2) (fun i => (α i, m i)) x *
        ∏ i, ((φ i).jet (m i)).latticeValue (x i)) =
    (∑ m : Fin (n + 2) → JetMultiIndex, ∑' x : Fin (n + 2) → ℤ × ℤ,
      L.value (n + 2) (fun i => (α i, m i)) x *
        ∏ i, ((φ i).jet (m i)).latticeValue (x i)) := by
  have hh := h n (jetLowSelectLabels α φ) (jetLowSelectLabels_summableFirst α φ hφ)
  rw [K.lowForm_selectLabels, L.lowForm_selectLabels] at hh
  exact mul_left_cancel₀ (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero (n + 2))) hh

end TiltedIsing.Impl.RG
