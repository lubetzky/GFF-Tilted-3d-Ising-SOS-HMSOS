-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessGridChartPairless
import Mathlib.Tactic

/-! # Cancellation of the occurrence sign in the carry -/

public section
open Classical
namespace TiltedIsing.Impl.Transfer
open RG

/-- Read the original slot positions in the output carrier of a
single word with no contractions. -/
@[expose] def witnessGridUnaryOutputSlots {N n : ℕ}
    (a : GaussianOccurrenceFamily (Fin 1) N) (h : N = n)
    (j : Fin (a.words 0).length) : Fin n :=
  Fin.cast h ((a.words 0).get j)

/-- Casting both words along a degree equality preserves the kernel coefficient. -/
theorem witnessGridValue_cast {p : Fin 2 → ℝ × ℝ} (V : JetKernel p) {m n : ℕ} (h : m = n)
    (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    V.value m (a ∘ Fin.cast h) (x ∘ Fin.cast h) = V.value n a x := by
  subst m
  rfl

private theorem sign_square {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (Equiv.Perm.sign π : ℂ) * (Equiv.Perm.sign π : ℂ) = 1 := by
  rcases Int.isUnit_iff.mp (Equiv.Perm.sign π).isUnit with h | h <;> simp [h]

/-- Exterior antisymmetry cancels the occurrence sign before the remaining
alternating average, leaving only the complete-word mask. -/
theorem witnessGrid_pairless_maskedNormalized
    {p : Fin 2 → ℝ × ℝ} (V : JetKernel p)
    {q n : ℕ} (hq : q = 0) (a : GaussianOccurrenceFamily (Fin 1) (q + q + n))
    (he : Even n) (g : JetKernelOneStepPairingData p)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    jetKernelOneStepNormalizedContraction a g.value
        (jetKernelOneStepMaskedInput a mask (fun _ => V)) α x =
      if mask 0 (α ∘ witnessGridUnaryOutputSlots a (by omega)) then V.value n α x else 0 := by
  subst q
  rw [witnessGrid_zeroPairNormalizedContraction a he]
  let E : Fin (0 + 0 + n) ≃ Fin n := finCongr (Nat.zero_add n)
  let π := (E.symm.trans (witnessGridUnaryPermutation a)).trans E
  have hsign : Equiv.Perm.sign π = Equiv.Perm.sign (witnessGridUnaryPermutation a) :=
    Equiv.Perm.sign_symm_trans_trans _ _
  have hdeg : (a.words 0).length = n :=
    (witnessGridUnaryLength a).trans (Nat.zero_add n)
  have hslots (j : Fin (a.words 0).length) :
      witnessGridUnaryOutputSlots a (Nat.zero_add n) j = π (Fin.cast hdeg j) := by
    change Fin.cast (Nat.zero_add n) ((a.words 0).get j) =
      Fin.cast (Nat.zero_add n) (witnessGridUnaryPermutation a (E.symm (Fin.cast hdeg j)))
    rw [witnessGridUnaryPermutation_apply]
    rfl
  unfold jetKernelOneStepMaskedInput
  change (Equiv.Perm.sign (witnessGridUnaryPermutation a) : ℂ) *
      (if mask 0 (α ∘ witnessGridUnaryOutputSlots a (Nat.zero_add n)) then
        V.value (a.words 0).length (α ∘ witnessGridUnaryOutputSlots a (Nat.zero_add n))
          (x ∘ witnessGridUnaryOutputSlots a (Nat.zero_add n)) else 0) = _
  split_ifs
  · simp_rw [Function.comp_def, hslots]
    change (Equiv.Perm.sign (witnessGridUnaryPermutation a) : ℂ) *
      V.value (a.words 0).length ((α ∘ π) ∘ Fin.cast hdeg)
        ((x ∘ π) ∘ Fin.cast hdeg) = _
    rw [witnessGridValue_cast V hdeg, V.antisymmetric, ← hsign, ← mul_assoc, sign_square, one_mul]
  · exact mul_zero _

end TiltedIsing.Impl.Transfer
