-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationMobiusIdentity
import Mathlib.Tactic

/-! # From actual partition moments to the replica projection

See the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]. The finite ordered-partition/Möbius identification is
proved here for the original coefficient-valued Gaussian cumulant. The
conditional helper explicitly asks for actual partition-moment evaluation;
it is not a declaration of the source theorem and assumes no tree formula.
-/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

variable {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]

/-- The actual cumulant equals the partition Möbius projection once its
actual ordered block moments have been evaluated. This helper does not
replace the missing external-Grassmann block-factorization proof. -/
theorem gaussianJointCumulant_eq_mobius_of_partition_moments {n d : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0)
    (X : V → GaussianExternalAlgebra n d) (moment : Setoid V → Algebra d)
    (hmoment : ∀ (P : Setoid V) (r : ℕ) (e : Quotient P ≃ Fin r),
      (List.ofFn fun j : Fin r => gaussianJointMoment K hK X
        (Finset.univ.filter fun i => e (Quotient.mk P i) = j)).prod = moment P) :
    gaussianJointCumulant K hK X =
      ∑ P : Setoid V, (wickPartitionCoefficient P : ℂ) • moment P := by
  rw [gaussianJointCumulant_eq_partition_enumerations]
  apply Finset.sum_congr rfl
  intro P _
  have heval (r : ℕ) :
      (∑ e : Quotient P ≃ Fin r,
        (List.ofFn fun j : Fin r => gaussianJointMoment K hK X
          (Finset.univ.filter fun i => e (Quotient.mk P i) = j)).prod) =
      (Nat.card (gaussianOrderedPartitionFiber P r) : ℂ) • moment P := by
    simp_rw [hmoment]
    rw [Nat.card_congr (gaussianOrderedPartitionFiberEquiv P r), Nat.card_eq_fintype_card,
      Nat.cast_smul_eq_nsmul, Finset.sum_const, Finset.card_univ]
  simp_rw [heval, smul_smul]
  rw [← Finset.sum_smul]
  rw [show (∑ r ∈ (Finset.range (Fintype.card V + 1)).erase 0,
      ((-1 : ℂ) ^ (r - 1) / (r : ℂ)) *
        (Nat.card (gaussianOrderedPartitionFiber P r) : ℂ)) =
      gaussianOrderedPartitionCoefficient P by rfl]
  rw [gaussianOrderedPartitionCoefficient_eq_mobius]

/-- The collected coefficient also agrees with the real Möbius
coefficient used in the interpolation integral, after the standard real
scalar embedding. -/
theorem gaussianOrderedPartitionCoefficient_eq_real_mobius (P : Setoid V) :
    gaussianOrderedPartitionCoefficient P = ((wickPartitionCoefficient P : ℝ) : ℂ) := by
  have hre (Q : Setoid V) :
      (∑ R : Setoid V, if Q ≤ R then (gaussianOrderedPartitionCoefficient R).re else 0) =
        if Q = ⊤ then (1 : ℝ) else 0 := by
    have h := congrArg Complex.re (gaussianOrderedPartitionCoefficient_coarsening Q)
    simpa only [Complex.re_sum, apply_ite, Complex.zero_re, Complex.one_re] using h
  have hr := IncidenceAlgebra.moebius_inversion_top
    (fun Q : Setoid V => (gaussianOrderedPartitionCoefficient Q).re)
    (fun Q : Setoid V => if Q = ⊤ then (1 : ℝ) else 0)
    (fun Q => by
      rw [← hre Q, ← Finset.sum_filter]
      apply Finset.sum_congr
      · ext R; simp
      · intro R _; rfl) P
  have hr' : (gaussianOrderedPartitionCoefficient P).re = (wickPartitionCoefficient P : ℝ) := by
    simpa [wickPartitionCoefficient] using hr
  have hreal : gaussianOrderedPartitionCoefficient P =
      Complex.ofReal ((-1 : ℝ) ^ (Fintype.card (Quotient P) - 1) *
        ((Fintype.card (Quotient P) - 1).factorial : ℝ)) := by
    rw [gaussianOrderedPartitionCoefficient_eq]
    push_cast
    rfl
  apply Complex.ext
  · simpa using hr'
  · change (gaussianOrderedPartitionCoefficient P).im = 0
    exact (congrArg Complex.im hreal).trans (Complex.ofReal_im _)

end TiltedIsing.Impl.RG
