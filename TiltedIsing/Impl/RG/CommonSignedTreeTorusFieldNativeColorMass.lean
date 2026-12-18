-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionVacuumChild
public import TiltedIsing.Impl.RG.JetKernelOneStepColorInputMass
import Mathlib.Tactic

/-! # The native child budget is partitioned by the original colour masks -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- All native colour masks together spend the child mass once. Their
partition holds with the relative source offsets and all retained
derivative factors in the summand. -/
theorem emittedNativeChild_colorPartition
    (U : SourceWord → Raw) {n m : ℕ} (pin : Fin n) (typ : Fin m → Fin 3)
    {κ s : ℝ} (hs : 0 ≤ s) :
    let full := correctionRelativeSourceMass U pin typ κ s
    let masked (color : Fin n → Bool) (z : CorrectionRetainedWord pin m) :=
      if jetKernelOneStepWordColorMask color (fun j => (z.1.val j).1) then full z else 0
    Summable full →
      (∀ color, Summable (masked color)) ∧
      (∑ color, ∑' z, masked color z) = ∑' z, full z := by
  classical
  intro full masked hFull
  have h₀ (z) : 0 ≤ full z := by
    unfold full correctionRelativeSourceMass correctionRetainedWordWeight
    positivity
  have hS (color : Fin n → Bool) : Summable (masked color) :=
    hFull.of_nonneg_of_le
      (fun z => by unfold masked; split <;> first | exact h₀ z | exact le_rfl)
      (fun z => by unfold masked; split <;> first | exact le_rfl | exact h₀ z)
  refine ⟨hS, ?_⟩
  rw [← Summable.tsum_finsetSum (fun color _ => hS color)]
  apply tsum_congr
  intro z
  let color (j : Fin n) : Bool := decide ((z.1.val j).1.1.val % 2 = 0)
  have hMask (c : Fin n → Bool) : masked c z = if color = c then full z else 0 := by
    have h : jetKernelOneStepWordColorMask c (fun j => (z.1.val j).1) ↔ color = c :=
      jetKernelOneStepWordColorMask_iff c (fun j => (z.1.val j).1)
    by_cases hc : color = c
    · simp only [masked, ite_eq_left (h.mpr hc), ite_eq_left hc]
    · simp only [masked, ite_eq_right (fun hm => hc (h.mp hm)), ite_eq_right hc]
  simp only [hMask, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Sum the compatible masks of a selected set of emitted occurrences.
The unrestricted colour partition pays the product of complete child
masses, so restricting to compatible colours spends no degree weight. -/
theorem emittedNativeChild_colorFiber_mass_le
    (U : SourceWord → Raw) {r : ℕ} (degree retained : Fin r → ℕ)
    (S : JetKernelOneStepSelections (fun i => degree i + 2) retained)
    (m : Fin r → ℕ) (typ : ∀ i, Fin (m i) → Fin 3) {κ s : ℝ} (hs : 0 ≤ s) :
    let full (i : Fin r) := correctionRelativeSourceMass U (0 : Fin (degree i+2)) (typ i) κ s
    let masked (i : Fin r) (b : Fin (degree i+2) → Bool)
        (z : CorrectionRetainedWord (0 : Fin (degree i+2)) (m i)) :=
      if jetKernelOneStepWordColorMask b (fun j => (z.1.val j).1) then full i z else 0
    (∀ i, Summable (full i)) →
    (∑ b : JetKernelOneStepColorFiber degree retained S, ∏ i, ∑' z, masked i (b.val i) z) ≤
      ∏ i, ∑' z, full i z := by
  classical
  intro full masked hFull
  let mass (b : (i : Fin r) → Fin (degree i+2) → Bool) := ∏ i, ∑' z, masked i (b i) z
  let incl : JetKernelOneStepColorFiber degree retained S ↪ _ :=
    ⟨Subtype.val, Subtype.val_injective⟩
  have h₀ (b) : 0 ≤ mass b := by
    apply Finset.prod_nonneg
    intro i _
    apply tsum_nonneg
    intro z
    unfold masked full correctionRelativeSourceMass correctionRetainedWordWeight
    split_ifs <;> positivity
  calc
    (∑ b : JetKernelOneStepColorFiber degree retained S, mass (incl b)) ≤ ∑ b, mass b := by
      rw [← Finset.sum_map]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b _ _ => h₀ b)
    _ = ∏ i, ∑ b, ∑' z, masked i b z :=
      (Fintype.prod_sum (fun (i : Fin r) (b : Fin (degree i+2) → Bool) => ∑' z, masked i b z)).symm
    _ = ∏ i, ∑' z, full i z := by
      apply Finset.prod_congr rfl
      intro i _
      exact (emittedNativeChild_colorPartition U (0 : Fin (degree i+2)) (typ i) hs (hFull i)).2

end TiltedIsing.Impl.RG.Packet3

