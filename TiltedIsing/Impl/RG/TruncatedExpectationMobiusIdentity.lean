-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationMobius
import Mathlib.Tactic

/-! # Identification of the actual cumulant weights with Möbius inversion

See the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]. The coefficients are first defined and counted using the
actual ordered-surjection convention; this module identifies them with
the partition-lattice Möbius coefficients used by the tree formula.
-/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

variable {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]

private theorem gaussian_quotient_card_gt_one {P : Setoid V} (hP : P ≠ ⊤) :
    1 < Fintype.card (Quotient P) := by
  by_contra h
  haveI : Subsingleton (Quotient P) :=
    Fintype.card_le_one_iff_subsingleton.mp (by omega)
  apply hP
  apply Setoid.ext
  intro a b
  exact ⟨fun _ => trivial, fun _ => Quotient.exact (Subsingleton.elim _ _)⟩

private theorem gaussian_ordered_top_coefficient :
    gaussianOrderedPartitionCoefficient (⊤ : Setoid V) = 1 := by
  letI : Subsingleton (Quotient (⊤ : Setoid V)) := ⟨fun a b =>
    Quotient.inductionOn₂ a b (fun _ _ => Quotient.sound trivial)⟩
  have hc : Fintype.card (Quotient (⊤ : Setoid V)) = 1 := by
    have hle := Fintype.card_le_one_iff_subsingleton.mpr
      (inferInstance : Subsingleton (Quotient (⊤ : Setoid V)))
    have hpos : 0 < Fintype.card (Quotient (⊤ : Setoid V)) :=
      Fintype.card_pos_iff.mpr ⟨Quotient.mk ⊤ (Classical.choice inferInstance)⟩
    omega
  rw [gaussianOrderedPartitionCoefficient_eq, hc]
  norm_num

/-- Collected ordered cumulant coefficients satisfy precisely the
coarsening cancellation that characterizes the partition Möbius function. -/
theorem gaussianOrderedPartitionCoefficient_coarsening (P : Setoid V) :
    (∑ Q : Setoid V, if P ≤ Q then gaussianOrderedPartitionCoefficient Q else 0) =
      if P = ⊤ then (1 : ℂ) else 0 := by
  by_cases hP : P = ⊤
  · subst P
    simp [gaussian_ordered_top_coefficient]
  · rw [if_neg hP, gaussianOrderedPartitionCoefficient_coarsening_sum]
    let b := Fintype.card (Quotient P)
    have hb : 1 < b := gaussian_quotient_card_gt_one hP
    have hbn : b ≤ Fintype.card V :=
      Fintype.card_le_of_surjective (Quotient.mk P) Quotient.mk_surjective
    rw [Finset.sum_erase _ (by simp)]
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, div_zero, zero_mul, add_zero, Nat.add_sub_cancel]
    have hext := gaussianSurjection_logarithmic_sum_extend hbn
    change (∑ r ∈ Finset.range (Fintype.card V),
      (-1 : ℂ) ^ r / ((r + 1 : ℕ) : ℂ) * (gaussianSurjectionCount b (r + 1) : ℂ)) = 0
    rw [hext]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    rw [hn]
    exact gaussianSurjection_logarithmic_cancellation (by omega)

/-- The actual ordered-surjection cumulant coefficient is the very same
partition Möbius coefficient used by the proved connected-tree projection.
This is a theorem, not a redefinition of the original Gaussian cumulant. -/
theorem gaussianOrderedPartitionCoefficient_eq_mobius (P : Setoid V) :
    gaussianOrderedPartitionCoefficient P = (wickPartitionCoefficient P : ℂ) := by
  have h := IncidenceAlgebra.moebius_inversion_top
    gaussianOrderedPartitionCoefficient (fun Q : Setoid V => if Q = ⊤ then (1 : ℂ) else 0)
    (fun Q => by
      rw [← gaussianOrderedPartitionCoefficient_coarsening Q]
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext R; simp
      · intro R _; rfl) P
  rw [h]
  simp [wickPartitionCoefficient]

end TiltedIsing.Impl.RG
