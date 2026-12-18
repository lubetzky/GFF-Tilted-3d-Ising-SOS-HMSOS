-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelLocalNorm
import Mathlib.Tactic

/-!
# Factorial-normalized mass of local exterior words

§5.4.1 [`sec:infrared-scales`]. The determinant extension is
bounded by its permutation expansion, then the full jet-word sum is
reindexed. Each permutation contributes one word, including all
occurrence permutations; no label-distinctness shortcut is assumed.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The total derivative order is independent of occurrence order. -/
theorem jetWordOrder_comp {n : ℕ} (a : Fin n → JetLeg) (π : Equiv.Perm (Fin n)) :
    jetWordOrder (a ∘ π) = jetWordOrder a :=
  Equiv.sum_comp π (fun i => (a i).2.order)

/-- A nonzero alternating Kronecker coefficient has the derivative
order of its canonical word. -/
theorem jetWordOrder_eq_of_wordDelta_ne_zero {n : ℕ}
    (b a : Fin n → JetLeg) (h : jetWordDelta b a ≠ 0) : jetWordOrder a = jetWordOrder b := by
  obtain ⟨π, hp⟩ := jetWordDelta_nonzero b a h
  rw [← hp, jetWordOrder_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The absolute determinant is bounded by the permutation indicators
of the canonical word. -/
theorem jetWordDelta_norm_le {n : ℕ} (b a : Fin n → JetLeg) :
    ‖jetWordDelta b a‖ ≤ ∑ π : Equiv.Perm (Fin n),
      if a ∘ π = b then (1 : ℝ) else 0 := by
  rw [jetWordDelta, Matrix.det_apply']
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro π _
  have hs : ‖(Equiv.Perm.sign π : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  rw [norm_mul, hs, one_mul, Fintype.prod_boole]
  by_cases he : a ∘ π = b
  · have hh : ∀ i, a (π i) = b i := fun i => congrFun he i
    simp [he, hh]
  · have hh : ¬ ∀ i, a (π i) = b i := fun h => he (funext h)
    simp [he, hh]

/-- The full absolute word mass is at most n!, exactly the normalization
in the source's form and norm. -/
theorem jetWordDelta_sum_norm_le {n : ℕ} (b : Fin n → JetLeg) :
    (∑ a : Fin n → JetLeg, ‖jetWordDelta b a‖) ≤ (n.factorial : ℝ) := by
  calc
    _ ≤ ∑ a : Fin n → JetLeg, ∑ π : Equiv.Perm (Fin n),
        if a ∘ π = b then (1 : ℝ) else 0 :=
      Finset.sum_le_sum (fun a _ => jetWordDelta_norm_le b a)
    _ = ∑ π : Equiv.Perm (Fin n), ∑ a : Fin n → JetLeg,
        if a ∘ π = b then (1 : ℝ) else 0 := Finset.sum_comm
    _ = ∑ π : Equiv.Perm (Fin n), (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro π _
      have he (a : Fin n → JetLeg) : a ∘ π = b ↔ a = b ∘ π.symm := by
        constructor
        · intro h
          funext i
          simpa only [Function.comp_apply, π.apply_symm_apply] using congrFun h (π.symm i)
        · rintro rfl
          funext i
          simp
      simp_rw [he]
      simp
    _ = _ := by simp [Fintype.card_perm]

/-- Derivative scale powers factor through the alternating word
extension; thus no additional constant per jet is paid. -/
theorem jetWordDelta_weighted_mass_le {n : ℕ} (b : Fin n → JetLeg)
    (c : ℂ) (s : ℝ) (hs : 0 ≤ s) :
    (∑ a : Fin n → JetLeg, ‖c * jetWordDelta b a‖ * s ^ jetWordOrder a) ≤
      (n.factorial : ℝ) * (‖c‖ * s ^ jetWordOrder b) := by
  have he (a : Fin n → JetLeg) :
      ‖c * jetWordDelta b a‖ * s ^ jetWordOrder a =
        ‖jetWordDelta b a‖ * (‖c‖ * s ^ jetWordOrder b) := by
    by_cases h : jetWordDelta b a = 0
    · simp [h]
    · rw [jetWordOrder_eq_of_wordDelta_ne_zero b a h, norm_mul]
      ring
  simp_rw [he]
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (jetWordDelta_sum_norm_le b)
    (mul_nonneg (norm_nonneg _) (pow_nonneg hs _))

end TiltedIsing.Impl.RG
