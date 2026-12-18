-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildCoefficient
public import TiltedIsing.Impl.RG.JetKernelRelativeMass
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedActualBranch
import Mathlib.Tactic

/-! # Assemble the prepared child sampling coefficients in the chart -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG
open scoped ENNReal

open Classical in
/-- The ordered zero-jet coefficients of a sampled child. The fresh
child contributes two copies of the even start, as in the signed
branch sum. An inherited child retains its two distinct starts.
Multiplication by the incoming factorial compensates the normalized
exterior average in the chart coefficient convention. -/
@[expose] noncomputable def printedPreparedSampledChildRelative
    (D : InfraredShellData) (a : ℝ) (j : ℕ) (h : ShellHistory j) (w z : ℝ)
    (t : Unit ⊕ ShellTree j) (n : ℕ) (α : Fin (n + 1) → JetLeg)
    (x : RGAnchoredPositionTuple n) : ℂ :=
  if ∀ i, (α i).2 = JetMultiIndex.zero then
    let C (start : Position) :=
      printedPreparedChildCoefficient D a j h w z t n start
        (fun i => (α i).1) (fun i => x.val i.succ)
    ((n + 1).factorial : ℂ) *
      (if t.isLeft then 2 * C 0 else C 0 + C (1, 0))
  else 0

/-- Balanced exterior carrier of the sampled child. -/
@[expose] noncomputable def printedPreparedSampledChildKernel
    (D : InfraredShellData) (a : ℝ) (j : ℕ) (h : ShellHistory j) (w z : ℝ)
    (t : Unit ⊕ ShellTree j) : JetKernel chartCellFermi :=
  JetKernel.ofRelative chartCellFermi (printedPreparedSampledChildRelative D a j h w z t)

private theorem sampledChildRelative_summable
    (D : InfraredShellData) (a : ℝ) (j : ℕ) (h : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (h i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (h i).2)
    (w z : ℝ) (t : Unit ⊕ ShellTree j) (n : ℕ) (α : Fin (n + 1) → JetLeg) :
    Summable fun x => ‖printedPreparedSampledChildRelative D a j h w z t n α x‖ := by
  let C (b : Position) (x : Fin n → Position) := printedPreparedChildCoefficient D a j h w z t n b
    (fun i => (α i).1) x
  have hc (b : Position) : Summable (C b) :=
    (printedPreparedChildCoefficient_summable D a j h hZ hD w z t n b (fun i => (α i).1)).2.2.of_norm
  have hi : Function.Injective (fun x : RGAnchoredPositionTuple n => fun i : Fin n => x.val i.succ) := by
    intro x y hy
    apply Subtype.ext
    funext i
    exact Fin.cases (x.property.trans y.property.symm) (congrFun hy) i
  apply summable_norm_iff.mpr
  unfold printedPreparedSampledChildRelative
  split
  · by_cases ht : t.isLeft
    · simp only [if_pos ht]
      exact (((hc 0).comp_injective hi).mul_left 2).mul_left _
    · simp only [if_neg ht]
      exact (((hc 0).add (hc (1, 0))).comp_injective hi).mul_left _
  · exact summable_zero

private theorem sampledChildRelative_zero_of_valence
    (D : InfraredShellData) (a : ℝ) (j : ℕ) (h : ShellHistory j)
    (w z : ℝ) (t : Unit ⊕ ShellTree j) (n : ℕ)
    (hn : 2 * branchPointValenceCap t < n + 1) (α : Fin (n + 1) → JetLeg)
    (x : RGAnchoredPositionTuple n) :
    printedPreparedSampledChildRelative D a j h w z t n α x = 0 := by
  haveI : IsEmpty (PrintedPreparedChildSector a j h w z t n) :=
    ⟨fun p => by
      have hd := branchPoint_lt_valenceCap p.val
      have hp := p.property
      omega⟩
  haveI : IsEmpty (PrintedPreparedChildSector a j h w z t n × Position) :=
    ⟨fun p => isEmptyElim p.1⟩
  simp [printedPreparedSampledChildRelative, printedPreparedChildCoefficient]

/-- The actual sampled child has a finite chart norm at zero spatial
weight. The bound uses the valence cap of this tree and the D4
point majorant in each of its surviving degrees. -/
theorem printedPreparedSampledChildKernel_finiteAt_zero
    (D : InfraredShellData) (a : ℝ) (j : ℕ) (h : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (h i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (h i).2)
    (w z : ℝ) (t : Unit ⊕ ShellTree j) (ρ s : ℝ) :
    (printedPreparedSampledChildKernel D a j h w z t).FiniteAt 0 ρ s := by
  let F := printedPreparedSampledChildRelative D a j h w z t
  let M (n : ℕ) := jetRelativeMass F 0 s n
  let B (n : ℕ) := ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
      (((n + 2).factorial : ENNReal)⁻¹ * M (n + 1))
  have hM (n : ℕ) : M n < ⊤ := by
    unfold M jetRelativeMass
    rw [tsum_fintype]
    apply ENNReal.sum_lt_top.mpr
    intro α _
    simp only [jetPositionWeight, zero_mul, Real.exp_zero, mul_one, ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr
      (tsum_enorm_ne_top_iff_summable_norm.mpr
        (sampledChildRelative_summable D a j h hZ hD w z t n α))) ENNReal.ofReal_lt_top
  change (JetKernel.ofRelative chartCellFermi F).normAt 0 ρ s < ⊤
  refine (JetKernel.ofRelative_normAt_le chartCellFermi F 0 ρ s).trans_lt
    (show (∑' n, B n) < ⊤ from ?_)
  rw [tsum_eq_sum (s := Finset.range (2 * branchPointValenceCap t))]
  · exact ENNReal.sum_lt_top.mpr fun n _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (by simp [Nat.factorial_pos]) (hM (n + 1)))
  · intro n hn
    have hc : 2 * branchPointValenceCap t < n + 1 + 1 := by
      rw [Finset.mem_range, not_lt] at hn
      omega
    simp only [B, M, jetRelativeMass, F, sampledChildRelative_zero_of_valence D a j h w z t _ hc,
      enorm_zero, zero_mul, tsum_zero, mul_zero]

end TiltedIsing.Impl.Reference.GMT17Printed
