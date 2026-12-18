-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildLowForm
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSampledRetained
import Mathlib.Tactic

/-! # The inherited sampled child on common printed packets -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

private theorem preparedParentCellPointTest_cellProbe (D : InfraredShellData)
    {j n : ℕ} (q : Probe j n) (i : Fin n) (α : Fin 4) (v : Leg) (t : Position) :
    preparedParentCellPointTest (preparedParentCellProbe D q i α) v t =
      if q.color i = α then preparedParentRestoredCellFieldTest D q t i (planeFieldAt v) else 0 := by
  by_cases h : q.color i = α
  · subst α
    simp only [preparedParentCellPointTest, preparedParentCellProbe, ite_true,
      preparedParentRestoredCellFieldTest, planeFieldAt, Finsupp.linearCombination_single, one_smul]
    have hx := chargeCellSite_eq (q.color i) (v.1 + t)
    change Complex.mk _ _ = _ at hx
    rw [hx, mul_assoc]
  · simp only [preparedParentCellPointTest, preparedParentCellProbe, ite_eq_right h]
    have hz : ∀ y : ℂ,
        (preparedParentCellPacket D (j := j) ⟨0, contDiff_const, by simp⟩ α).value y = 0 := by
      intro y
      simp [preparedParentCellPacket, JetLowFunction.ofSmoothDensity, JetLowFunction.value,
        preparedParentCellDensity, VectorFourier.fourierIntegral]
    rw [hz, mul_zero]

open Classical in
/-- On a common incoming printed packet the sampled child tests the
original signed point words of the packet's charge word. The retained
indices carry the exterior permutation and the full physical
translation, and the external factorial is applied once. -/
theorem printedPreparedSampledChildKernel_lowForm_cellProbe_inherited
    (D : InfraredShellData) (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (τ : ShellTree j) (m : ℕ) (q : Probe (j + 1) (m + 2)) :
    let P := PrintedPreparedChildSector a j s w z (.inr τ) (m + 1) × Position
    let leg (p : P) (i : Fin (m + 2)) := branchPointLeg p.1.val (Fin.cast p.1.property.symm i)
    (printedPreparedSampledChildKernel D a j s w z (.inr τ)).lowForm m
      (preparedParentCellProbe D q) =
      if InfraredBalancedLabels q.color then
        ((m + 2).factorial : ℂ)⁻¹ *
          ∑ π : Equiv.Perm (Fin (m + 2)), (Equiv.Perm.sign π : ℂ) *
            ∑' p : P, p.1.val.2.coefficient * ∏ i,
              preparedParentRestoredCellFieldTest D q p.2 i (planeFieldAt (leg p (π.symm i)))
      else 0 := by
  classical
  intro P leg
  rw [printedPreparedSampledChildKernel_lowForm_inherited D a j s hZ hD w z τ m
    (preparedParentCellProbe D q) (preparedParentCellProbe_summableFirst D (Nat.succ_pos j) q)]
  dsimp only
  let F (α : Fin (m + 2) → Fin 4) (π : Equiv.Perm (Fin (m + 2))) (p : P) :=
    p.1.val.2.coefficient * ∏ i,
      preparedParentCellPointTest (preparedParentCellProbe D q i (α i)) (leg p (π.symm i)) p.2
  let G (α : Fin (m + 2) → Fin 4) :=
    if InfraredBalancedLabels α then
      ∑ π, (Equiv.Perm.sign π : ℂ) * ∑' p : P, F α π p
    else 0
  change _ * (∑ α, G α) = _
  have hz (α : Fin (m + 2) → Fin 4) (hα : α ≠ q.color) : G α = 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (Ne.symm hα)
    have hzero (π) (p : P) : F α π p = 0 := by
      unfold F
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by
        rw [preparedParentCellPointTest_cellProbe, ite_eq_right hi]), mul_zero]
    simp only [G, hzero, tsum_zero, mul_zero, Finset.sum_const_zero, ite_self]
  rw [Finset.sum_eq_single q.color (fun α _ hα => hz α hα) (by simp)]
  by_cases h : InfraredBalancedLabels q.color
  · simp only [G, ite_eq_left h, F, preparedParentCellPointTest_cellProbe, ite_true]
  · simp only [G, ite_eq_right h, mul_zero]

end TiltedIsing.Impl.Reference.GMT17Printed
