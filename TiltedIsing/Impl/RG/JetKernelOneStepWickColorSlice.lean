-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepSameVertexSlice
public import TiltedIsing.Impl.RG.JetKernelOneStepColorOperators
public import TiltedIsing.Impl.RG.JetKernelOneStepWickAnchor
import Mathlib.Tactic

/-!
# Color masks as actual low tests

The canonical datum fixes the black/white color of each occurrence.
The mask therefore acts on the low family, including all derivative
labels of each field. It preserves the summable anchor.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Restrict field labels of a low family independently at each slot. -/
@[expose] noncomputable def JetLowFamily.restrictLabels {R : ℝ} {n : ℕ}
    (φ : JetLowFamily R n) (ok : Fin n → Fin 4 → Prop) : JetLowFamily R n :=
  fun i α => if ok i α then φ i α else jetShellZeroLow R α

/-- The exact jet factor of a restricted test has the same label mask
at every derivative order. -/
theorem JetLowFamily.restrictLabels_jetValue {R : ℝ} {n : ℕ}
    (φ : JetLowFamily R n) (ok : Fin n → Fin 4 → Prop)
    (i : Fin n) (a : JetLeg) (x : ℤ × ℤ) :
    (φ.restrictLabels ok).jetValue i a x =
      if ok i a.1 then φ.jetValue i a x else 0 := by
  by_cases h : ok i a.1
  · simp [JetLowFamily.restrictLabels, JetLowFamily.jetValue, h]
  · simp [JetLowFamily.restrictLabels, JetLowFamily.jetValue, h]

/-- The full product of the restricted jets is precisely the ordered
input mask. This identity does not restrict the finite sum over jets. -/
theorem JetLowFamily.restrictLabels_product {R : ℝ} {n : ℕ}
    (φ : JetLowFamily R n) (ok : Fin n → Fin 4 → Prop)
    (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    (∏ i, (φ.restrictLabels ok).jetValue i (a i) (x i)) =
      if ∀ i, ok i (a i).1 then ∏ i, φ.jetValue i (a i) (x i) else 0 := by
  simp only [restrictLabels_jetValue]
  by_cases h : ∀ i, ok i (a i).1
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- An anchor remains summable after any such label restriction. -/
theorem JetLowFamily.restrictLabels_summable {R : ℝ} {n : ℕ}
    (φ : JetLowFamily R n) (ok : Fin n → Fin 4 → Prop) (i : Fin n)
    (hφ : ∀ l, Summable (fun x => ‖φ.jetValue i l x‖)) (a : JetLeg) :
    Summable (fun x => ‖(φ.restrictLabels ok).jetValue i a x‖) := by
  simp only [restrictLabels_jetValue]
  by_cases h : ok i a.1
  · simpa only [ite_eq_left h] using hφ a
  · simp only [ite_eq_right h, norm_zero, summable_zero]

/-- The actual color-datum mask is the slotwise low-test restriction
used to pair the marked input. -/
theorem JetKernelOneStepColorDatum.mask_mul_jetProduct {r : ℕ}
    (d : JetKernelOneStepColorDatum r) (i : Fin r)
    {R : ℝ} (φ : JetLowFamily R (d.family.words i).length)
    (a : Fin (d.family.words i).length → JetLeg)
    (x : Fin (d.family.words i).length → ℤ × ℤ) (u : ℂ) :
    (if d.mask i a then u else 0) * (∏ j, φ.jetValue j (a j) (x j)) =
      u * ∏ j, (φ.restrictLabels
        (fun t α => α.val % 2 = 0 ↔ d.color i (Fin.cast (d.length i) t) = true)).jetValue
          j (a j) (x j) := by
  rw [JetLowFamily.restrictLabels_product]
  unfold JetKernelOneStepColorDatum.mask
  split_ifs <;> simp

end TiltedIsing.Impl.RG
