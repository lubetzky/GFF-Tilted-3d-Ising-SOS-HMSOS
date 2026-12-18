-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTrimWordSupport
public import TiltedIsing.Impl.RG.JetKernelQuadraticTaylorMass
import Mathlib.Tactic

/-!
# Valid quadratic Taylor branches and their output words
 The added derivative label is
constructed only for a valid branch, where its order is at most two.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The actual finite quadratic branch index, retaining the input
derivative word and the Taylor remainder multi-index. -/
abbrev JetQuadraticTaylorIndex :=
  {j : (Fin 2 → JetMultiIndex) × JetMultiIndex //
    (∑ i, (j.1 i).order) < 2 ∧ j.2.order = 2 - ∑ i, (j.1 i).order}

/-- The derivative word produced by a valid quadratic branch. -/
@[expose] def jetQuadraticTaylorWord (j : JetQuadraticTaylorIndex) : Fin 2 → JetMultiIndex :=
  ![j.val.1 0, ⟨(j.val.1 1).val + j.val.2.val, by
    have hb := j.property.1
    have hm := j.property.2
    change (∑ a : Fin 2, ((j.val.1 1).val a + j.val.2.val a)) ≤ 2
    rw [Finset.sum_add_distrib]
    change (j.val.1 1).order + j.val.2.order ≤ 2
    simp only [Fin.sum_univ_two] at hb hm
    omega⟩]

/-- A valid quadratic Taylor branch has exactly two output derivatives. -/
theorem jetQuadraticTaylorWord_order (j : JetQuadraticTaylorIndex) :
    (∑ i, (jetQuadraticTaylorWord j i).order) = 2 := by
  have hh := jetQuadraticTaylor_output_order
    (fun i => ((0 : Fin 4), jetQuadraticTaylorWord j i))
    j.val.1 j.val.2 j.property.1 j.property.2 rfl rfl
  exact hh

/-- The derivative selector in the constructed coefficient is the
prescribed output derivative word of the valid branch. -/
theorem jetQuadraticTaylorWord_selector (j : JetQuadraticTaylorIndex)
    (a : Fin 2 → JetLeg) :
    ((a 0).2 = j.val.1 0 ∧ (a 1).2.val = (j.val.1 1).val + j.val.2.val) ↔
      ∀ i, (a i).2 = jetQuadraticTaylorWord j i := by
  constructor
  · intro ha i
    fin_cases i
    · exact ha.1
    · apply Subtype.ext
      exact ha.2
  · intro ha
    exact ⟨ha 0, congrArg Subtype.val (ha 1)⟩

/-- Extended nonnegative version of the literal six-branch factorial
bound, retaining convergence information when multiplied by masses. -/
theorem jetMultiIndex_order_factorial_esum_le_six (r : ℕ) :
    (∑ m : JetMultiIndex,
      if m.order = r then (Nat.factorial m.order : ENNReal) else 0) ≤ 6 := by
  have hh := ENNReal.ofReal_le_ofReal (jetMultiIndex_order_factorial_sum_le_six r)
  have hn (m : JetMultiIndex) (_ : m ∈ (Finset.univ : Finset JetMultiIndex)) :
      0 ≤ (if m.order = r then (Nat.factorial m.order : ℝ) else 0) := by
    split_ifs <;> positivity
  rw [ENNReal.ofReal_sum_of_nonneg hn] at hh
  simpa only [apply_ite ENNReal.ofReal, ENNReal.ofReal_natCast,
    ENNReal.ofReal_zero, ENNReal.ofReal_ofNat] using hh

/-- Summing all valid Taylor indices costs at most six per input
derivative word, with no extra output derivative multiplicity. -/
theorem jetQuadraticTaylorIndex_sum_le_six (F : (Fin 2 → JetMultiIndex) → ENNReal) :
    (∑ j : JetQuadraticTaylorIndex, (Nat.factorial j.val.2.order : ENNReal) * F j.val.1) ≤
      6 * ∑ b : Fin 2 → JetMultiIndex,
        if (∑ i, (b i).order) < 2 then F b else 0 := by
  have he :
      (∑ j : JetQuadraticTaylorIndex, (Nat.factorial j.val.2.order : ENNReal) * F j.val.1) =
        ∑ b : Fin 2 → JetMultiIndex, ∑ m : JetMultiIndex,
          if (∑ i, (b i).order) < 2 ∧ m.order = 2 - ∑ i, (b i).order then
            (Nat.factorial m.order : ENNReal) * F b else 0 := by
    have hh := tsum_subtype
      {j : (Fin 2 → JetMultiIndex) × JetMultiIndex |
        (∑ i, (j.1 i).order) < 2 ∧ j.2.order = 2 - ∑ i, (j.1 i).order}
      (fun j => (Nat.factorial j.2.order : ENNReal) * F j.1)
    change (∑' j : JetQuadraticTaylorIndex,
      (Nat.factorial j.val.2.order : ENNReal) * F j.val.1) = _ at hh
    rw [← tsum_fintype (L := SummationFilter.unconditional JetQuadraticTaylorIndex)]
    rw [hh]
    rw [tsum_fintype, Fintype.sum_prod_type]
    simp only [Set.indicator_apply, Set.mem_setOf_eq]
  rw [he, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  by_cases hb : (∑ i, (b i).order) < 2
  · simp only [hb, true_and, if_pos]
    calc
      _ = (∑ m : JetMultiIndex,
          if m.order = 2 - ∑ i, (b i).order then (Nat.factorial m.order : ENNReal) else 0) * F b := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro m _
        split_ifs <;> simp
      _ ≤ _ := mul_le_mul_left (jetMultiIndex_order_factorial_esum_le_six _) _
  · simp only [hb, false_and, ite_false, Finset.sum_const_zero, mul_zero, le_refl]

/-- The constructed quadratic coefficient is the sum over precisely
the valid input/remainder choices, each with one prescribed output
word. Invalid choices are not counted as additional output labels. -/
theorem JetKernel.quadraticTrimCoefficient_eq_valid_sum
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (D : InfraredShellData) (k : ℕ)
    (a : Fin 2 → JetLeg) (y : ℤ × ℤ) :
    K.quadraticTrimCoefficient D k a y =
      ∑ j : JetQuadraticTaylorIndex,
        if (∀ i, (a i).2 = jetQuadraticTaylorWord j i) then
          jetQuadraticTaylorTerm (fun z => K.value 2
            (fun i => ((a i).1, j.val.1 i)) ![0, z]) D k j.val.2 y
        else 0 := by
  let G := fun j : (Fin 2 → JetMultiIndex) × JetMultiIndex =>
    if hj : (∑ i, (j.1 i).order) < 2 ∧ j.2.order = 2 - ∑ i, (j.1 i).order then
      if (∀ i, (a i).2 = jetQuadraticTaylorWord ⟨j, hj⟩ i) then
        jetQuadraticTaylorTerm (fun z => K.value 2 (fun i => ((a i).1, j.1 i)) ![0, z])
          D k j.2 y
      else 0
    else 0
  have hG (j : JetQuadraticTaylorIndex) : G j.val =
      (if (∀ i, (a i).2 = jetQuadraticTaylorWord j i) then
        jetQuadraticTaylorTerm (fun z => K.value 2 (fun i => ((a i).1, j.val.1 i)) ![0, z])
          D k j.val.2 y else 0) := by
    simp only [G, dif_pos j.property]
  have he : (∑ j : JetQuadraticTaylorIndex, G j.val) =
      ∑ j : (Fin 2 → JetMultiIndex) × JetMultiIndex, G j := by
    have hh := tsum_subtype
      {j : (Fin 2 → JetMultiIndex) × JetMultiIndex |
        (∑ i, (j.1 i).order) < 2 ∧ j.2.order = 2 - ∑ i, (j.1 i).order} G
    change (∑' j : JetQuadraticTaylorIndex, G j.val) = _ at hh
    rw [← tsum_fintype (L := SummationFilter.unconditional JetQuadraticTaylorIndex)]
    rw [hh]
    simp only [tsum_fintype, Set.indicator_apply, Set.mem_setOf_eq]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with hj
    · rfl
    · simp only [G, dif_neg hj]
  rw [← Finset.sum_congr rfl (fun j _ => hG j), he, Fintype.sum_prod_type]
  unfold quadraticTrimCoefficient
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro m _
  by_cases hv : (∑ i, (b i).order) < 2 ∧ m.order = 2 - ∑ i, (b i).order
  · dsimp only [G]
    simp only [dif_pos hv, ← jetQuadraticTaylorWord_selector]
    by_cases h0 : (a 0).2 = b 0 <;>
      by_cases h1 : (a 1).2.val = (b 1).val + m.val <;>
      simp only [hv.1, hv.2, h0, h1, true_and, false_and, and_true, and_false,
        ite_true, ite_false, jetQuadraticTaylorTerm]
  · have hc : ¬ ((∑ i, (b i).order) < 2 ∧
        m.order = 2 - ∑ i, (b i).order ∧
          (a 0).2 = b 0 ∧ (a 1).2.val = (b 1).val + m.val) :=
      fun hh => hv ⟨hh.1, hh.2.1⟩
    simp only [if_neg hc, G, dif_neg hv]

end TiltedIsing.Impl.RG
