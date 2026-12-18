-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteOrdinaryCarry
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CanonicalProbe

import Mathlib.Tactic

/-! # Pure inherited ordinary terms on the actual finite trim probes -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- An irrelevant anchored basis word produces an irrelevant kernel
after restoration and exterior averaging. -/
theorem Item5OrdinaryRow.basis_isIrrelevant (p : Fin 2 → ℝ × ℝ) (i : Item5OrdinaryRow)
    (hi : jetIrrelevantWord i.2.1) : (i.basis p).IsIrrelevant := by
  apply JetKernel.ofRelative_isIrrelevant
  intro n a x ha
  by_cases he : (⟨n, (a, x)⟩ : Item5OrdinaryRow) = i
  · subst i
    exact (ha hi).elim
  · exact if_neg he

/-- On an irrelevant input every selected sampled ordinary column
vanishes separately. A relevant input word reads zero, and an already
irrelevant input word has zero correction. Thus taking the absolute
mass of the direct ordinary carry requires no cancellation across
different low-word probes. -/
theorem Item5OrdinaryTrimAddress.canonicalProbe_low_eval_eq_zero
    (D : KernelChart) (F : Item5JointWindow) (j : ℕ)
    (hv : D.sampler.Valid D.shell (j + 1)) {K : JetKernel D.p} (hK : K.IsIrrelevant)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt)
    (i : Item5OrdinaryRow) (hi : i ∈ Item5OrdinaryRow.window F j) :
    (canonicalProbe D j n a x (.inr i)).eval (fun _ => K.value) = 0 := by
  by_cases ha : jetIrrelevantWord i.2.1
  · let B := i.basis D.p
    have hB : B.IsIrrelevant := i.basis_isIrrelevant D.p ha
    have hEq := D.item5FiniteOrdinaryTrim_eq_of_isIrrelevant F j hB
    rw [D.item5FiniteOrdinaryTrim_eq_correction F j hv, hB.retainIrrelevant_eq,
      D.item5OrdinaryCorrection_basis F j hv i hi] at hEq
    have hCorrection := congrArg (fun L : JetKernel D.p => L.value n a x) hEq
    change B.value n a x +
      ((D.rem (j + 1) B).add ((B.retainIrrelevant).smul (-1))).value n a x =
        B.value n a x at hCorrection
    have hzero := add_left_cancel (hCorrection.trans (add_zero _).symm)
    change ((D.rem (j + 1) B).add ((B.retainIrrelevant).smul (-1))).value n a x * i.read K = 0
    rw [hzero, zero_mul]
  · have hzero : i.read K = 0 := by
      have hval := congrArg (Item5OrdinaryRow.read i) hK.retainIrrelevant_eq
      simpa only [Item5OrdinaryRow.read, JetKernel.retainIrrelevant, ha, ite_false] using hval.symm
    change ((D.rem (j + 1) (i.basis D.p)).add
      ((i.basis D.p).retainIrrelevant.smul (-1))).value n a x * i.read K = 0
    rw [hzero, mul_zero]

/-- The single retained probe reads the inherited normalized kernel
exactly, including when the queried coefficient is zero by support. -/
theorem Item5OrdinaryTrimAddress.canonicalProbe_carry_eval
    (D : KernelChart) (j : ℕ) {K : JetKernel D.p} (hK : K.IsIrrelevant) (ζ : ℂ)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    (canonicalProbe D j n a x (.inl ())).eval (fun _ => (K.normalize ζ).value) =
      (K.normalize ζ).value n a x := by
  have h := congrArg (fun L : JetKernel D.p => L.value n a x) (hK.normalize ζ).retainIrrelevant_eq
  by_cases ha : jetIrrelevantWord a
  · simp only [canonicalProbe, Item5WeightedProbe.eval, ha, ite_true, one_mul]
  · have hzero : (K.normalize ζ).value n a x = 0 := by
      simpa only [JetKernel.retainIrrelevant, ha, ite_false] using h.symm
    simp only [canonicalProbe, Item5WeightedProbe.eval, hzero, mul_zero]

end TiltedIsing.Impl.RG.Packet3
