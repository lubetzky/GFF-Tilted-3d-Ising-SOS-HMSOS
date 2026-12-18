-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-!
# The spectral tail argument

Numerical infrastructure for the final paragraph of the ergodic correction proof,
§6.2 [`sec:transfer-criteria`]. These helpers do not replace the field-level
statement: the coefficients still have to be identified with the rectangle eigenbasis.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace TiltedIsing.Impl.Transfer

/-- A nonnegative spectral energy has a finite-mode plus uniform-tail bound.
Here `a j` is the expected squared eigenfunction coefficient and `w j` the decreasing
Sobolev weight, as in §6.2 [`sec:transfer-criteria`]. -/
theorem spectralEnergy_tail_bound (a w : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (has : Summable a) (hw : ∀ j, 0 ≤ w j) (hwm : Antitone w) (J : ℕ) :
    (∑' j, w j * a j) ≤
      (∑ j ∈ Finset.range J, w j * a j) + w J * ∑' j, a j := by
  have hws : Summable (fun j => w j * a j) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (hw j) (ha j))
      (fun j => mul_le_mul_of_nonneg_right (hwm (Nat.zero_le j)) (ha j))
      (has.mul_left (w 0))
  have htail : ∑' j, w (j + J) * a (j + J) ≤ w J * ∑' j, a (j + J) := by
    rw [← tsum_mul_left]
    exact (hws.comp_injective (add_left_injective J)).tsum_le_tsum
      (fun j => mul_le_mul_of_nonneg_right (hwm (Nat.le_add_left J j)) (ha _))
      ((has.comp_injective (add_left_injective J)).mul_left (w J))
  have hmass : ∑' j, a (j + J) ≤ ∑' j, a j := by
    rw [← has.sum_add_tsum_nat_add J]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => ha j)
  calc
    (∑' j, w j * a j) =
        (∑ j ∈ Finset.range J, w j * a j) + ∑' j, w (j + J) * a (j + J) :=
      (hws.sum_add_tsum_nat_add J).symm
    _ ≤ (∑ j ∈ Finset.range J, w j * a j) + w J * ∑' j, a (j + J) :=
      add_le_add (le_refl _) htail
    _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hmass (hw J))

/-- The two successive limits in §6.2 [`sec:transfer-criteria`]: coefficientwise convergence,
a uniform total energy bound, and vanishing spectral weights give vanishing energy. -/
theorem spectralEnergy_tendsto_zero {ι : Type*} {l : Filter ι}
    (a : ι → ℕ → ℝ) (w : ℕ → ℝ) (B : ℝ)
    (ha : ∀ k j, 0 ≤ a k j) (has : ∀ k, Summable (a k))
    (hB : ∀ k, ∑' j, a k j ≤ B)
    (hc : ∀ j, Tendsto (fun k => a k j) l (𝓝 0))
    (hw : ∀ j, 0 ≤ w j) (hwm : Antitone w)
    (hwt : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun k => ∑' j, w j * a k j) l (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro ε hε
    exact Filter.Eventually.of_forall fun k =>
      hε.trans_le (tsum_nonneg fun j => mul_nonneg (hw j) (ha k j))
  · intro ε hε
    have ht : Tendsto (fun J => w J * B) atTop (𝓝 0) := by
      simpa using hwt.mul_const B
    obtain ⟨J, hJ⟩ := (ht.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2))).exists
    have hf : Tendsto (fun k => ∑ j ∈ Finset.range J, w j * a k j) l (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.range J) (fun j _ => (hc j).const_mul (w j))
    filter_upwards [hf.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2))]
      with k hk
    have hb := spectralEnergy_tail_bound (a k) w (ha k) (has k) hw hwm J
    have hm := mul_le_mul_of_nonneg_left (hB k) (hw J)
    linarith

/-- Negative Sobolev weights decrease to zero for any positive order and any nonnegative
increasing sequence of eigenvalues diverging to infinity (§6.2 [`sec:transfer-criteria`]). -/
theorem negativeSobolevWeight_properties (eigenvalue : ℕ → ℝ)
    (heigenvalue : ∀ j, 0 ≤ eigenvalue j) (hmono : Monotone eigenvalue) (hinfty : Tendsto eigenvalue atTop atTop)
    (s : ℝ) (hs : 0 < s) :
    (∀ j, 0 ≤ (1 + eigenvalue j) ^ (-s)) ∧
      Antitone (fun j => (1 + eigenvalue j) ^ (-s)) ∧
      Tendsto (fun j => (1 + eigenvalue j) ^ (-s)) atTop (𝓝 0) := by
  refine ⟨fun j => Real.rpow_nonneg (by linarith [heigenvalue j]) _, ?_, ?_⟩
  · intro i j hij
    exact Real.rpow_le_rpow_of_nonpos (by linarith [heigenvalue i])
      (add_le_add (le_refl 1) (hmono hij)) (by linarith)
  · exact (tendsto_rpow_neg_atTop hs).comp (tendsto_const_nhds.add_atTop hinfty)

end TiltedIsing.Impl.Transfer
