-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCommonTest
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchor
import Mathlib.Tactic

/-! # Normalization of the ordered packets on the common occurrence family -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG
open scoped BigOperators

/-- Convert a full ordered packet coefficient to the chart's low form.
The argument is the number of external legs. The positive even degrees
are (2,4,6,\ldots), with no vacuum term. -/
@[expose] noncomputable def printedPreparedFibreFactor (n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹

/-- The ordered packet evaluation of the chart coefficient array. -/
@[expose] noncomputable def printedPreparedOrderedPacket {p : Fin 2 → Momentum}
    (K : JetKernel p) {R : ℝ} (n : ℕ) (φ : JetLowFamily R (n + 2)) : ℂ :=
  ∑ a : Fin (n + 2) → JetLeg, ∑' x : Fin (n + 2) → Position,
    K.value (n + 2) a x * ∏ i, φ.jetValue i (a i) (x i)

/-- The packet factorial is independent of the scale, field units, tree
tag and placement sums. -/
theorem printedPrepared_lowForm_eq_orderedPacket {p : Fin 2 → Momentum}
    (K : JetKernel p) {R : ℝ} (n : ℕ) (φ : JetLowFamily R (n + 2)) :
    K.lowForm n φ =
      printedPreparedFibreFactor (n + 2) * printedPreparedOrderedPacket K n φ := rfl

/-- The ordered test is recovered by multiplying by the external factorial. -/
theorem printedPrepared_orderedPacket_eq_factorial_lowForm {p : Fin 2 → Momentum}
    (K : JetKernel p) {R : ℝ} (n : ℕ) (φ : JetLowFamily R (n + 2)) :
    printedPreparedOrderedPacket K n φ = ((n + 2).factorial : ℂ) * K.lowForm n φ := by
  have hn : ((n + 2).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n + 2)
  rw [printedPrepared_lowForm_eq_orderedPacket, printedPreparedFibreFactor, ← mul_assoc,
    mul_inv_cancel₀ hn, one_mul]

theorem printedPreparedFibreFactor_two : printedPreparedFibreFactor 2 = 1 / 2 := by
  norm_num [printedPreparedFibreFactor]

theorem printedPreparedFibreFactor_four : printedPreparedFibreFactor 4 = 1 / 24 := by
  norm_num [printedPreparedFibreFactor]

/-- Scaling a summable family of ordered coefficients gives exactly the
transport clause for its low forms. This equivalence also transports the
summability requirement. -/
theorem printedPrepared_hasSum_lowForm_iff {I : Type*} {p : Fin 2 → Momentum}
    (K : I → JetKernel p) {R : ℝ} (n : ℕ) (φ : JetLowFamily R (n + 2)) (P : ℂ) :
    HasSum (fun i => (K i).lowForm n φ) (printedPreparedFibreFactor (n + 2) * P) ↔
      HasSum (fun i => printedPreparedOrderedPacket (K i) n φ) P := by
  simp only [printedPrepared_lowForm_eq_orderedPacket]
  apply hasSum_mul_left_iff
  unfold printedPreparedFibreFactor
  exact inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero (n + 2))

/-- The printed anchor sum includes both physical sites of each cell,
in every degree. The two starts remain inside the same signed sum. -/
theorem printedPrepared_anchor_tsum_twoStarts {F : Position → ℂ} (hF : Summable F) :
    (∑' t : Position, F t) =
      (∑' t : Position, F (chartCellDisplacement t)) +
      (∑' t : Position, F (chartCellDisplacement t + e₁)) := by
  let e := preparedParentCellAnchorEquiv
  have he : Summable (fun u : Fin 2 × Position => F (e u)) :=
    hF.comp_injective e.injective
  rw [← e.tsum_eq F, he.tsum_prod' (fun b => he.prod_factor b), tsum_fintype,
    Fin.sum_univ_two]
  have h₀ (t : Position) : e (0, t) = chartCellDisplacement t := by
    simp [e, preparedParentCellAnchorEquiv, chartCellSite]
  have h₁ (t : Position) : e (1, t) = chartCellDisplacement t + e₁ := by
    simp [e, preparedParentCellAnchorEquiv, chartCellSite, e₁]
  simp only [h₀, h₁]

private theorem oddCharacter_cell (t : Position) :
    positionCharacter (Real.pi, Real.pi) (chartCellDisplacement t) = 1 := by
  unfold positionCharacter
  have hd : Real.pi * ((chartCellDisplacement t).1 : ℝ) +
      Real.pi * ((chartCellDisplacement t).2 : ℝ) = 2 * Real.pi * (t.1 : ℝ) := by
    simp only [chartCellDisplacement, Int.cast_add, Int.cast_sub]
    ring
  rw [hd]
  convert Complex.exp_int_mul_two_pi_mul_I t.1 using 2
  push_cast
  ring

/-- The odd checkerboard character tests the difference of the two
starts, including at degrees where the cutoff alone does not exclude
this character. -/
theorem printedPrepared_anchor_tsum_odd {F : Position → ℂ} (hF : Summable F) :
    (∑' t : Position, positionCharacter (Real.pi, Real.pi) t * F t) =
      (∑' t : Position, F (chartCellDisplacement t)) -
      (∑' t : Position, F (chartCellDisplacement t + e₁)) := by
  have hnorm : Summable (fun t => ‖positionCharacter (Real.pi, Real.pi) t * F t‖) := by
    simpa [norm_mul, positionCharacter, Complex.norm_exp] using hF.norm
  rw [printedPrepared_anchor_tsum_twoStarts hnorm.of_norm]
  simp_rw [preparedParent_positionCharacter_add_site, oddCharacter_cell, one_mul,
    show positionCharacter (Real.pi, Real.pi) e₁ = -1 by
      simp [positionCharacter, e₁, Complex.exp_pi_mul_I], neg_one_mul, tsum_neg, sub_eq_add_neg]

/-- Equality of the two starts follows from the zero odd pairing.
This identity is at full packet level and carries no field conversion. -/
theorem printedPrepared_anchor_tsum_eq_two_even {F : Position → ℂ} (hF : Summable F)
    (hodd : (∑' t : Position, positionCharacter (Real.pi, Real.pi) t * F t) = 0) :
    (∑' t : Position, F t) = 2 * ∑' t : Position, F (chartCellDisplacement t) := by
  rw [printedPrepared_anchor_tsum_odd hF] at hodd
  rw [printedPrepared_anchor_tsum_twoStarts hF]
  linear_combination -hodd

end TiltedIsing.Impl.Reference.GMT17Printed
