-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessGridChartSelfIndex
import TiltedIsing.Impl.RG.JetKernelOneStepWickFubini
import TiltedIsing.Impl.RG.JetKernelOneStepColorInputMass
import Mathlib.Tactic

/-! # The one-input, zero-pair shell contribution -/

public section
open Classical
namespace TiltedIsing.Impl.Transfer
open RG

/-- The unique word contains all occurrences. -/
theorem witnessGridUnaryLength {n : ℕ} (a : GaussianOccurrenceFamily (Fin 1) n) :
    (a.words 0).length = n := by
  simpa using a.partition.length_eq

/-- The occurrence permutation of a unary family in its original word order. -/
@[expose] noncomputable def witnessGridUnaryPermutation {n : ℕ}
    (a : GaussianOccurrenceFamily (Fin 1) n) : Equiv.Perm (Fin n) :=
  gaussianOccurrencePermutation _ a.partition

/-- The permutation reads the original occurrence at the given slot. -/
theorem witnessGridUnaryPermutation_apply {n : ℕ} (a : GaussianOccurrenceFamily (Fin 1) n)
    (i : Fin n) :
    witnessGridUnaryPermutation a i = (a.words 0).get (Fin.cast (witnessGridUnaryLength a).symm i) := by
  have h := gaussianOccurrencePermutation_ofFn _ a.partition
  have hw : List.ofFn (witnessGridUnaryPermutation a) = a.words 0 := by
    simpa [witnessGridUnaryPermutation] using h
  rw [← List.ofFn_get (a.words 0), List.ofFn_congr (witnessGridUnaryLength a), List.ofFn_inj] at hw
  exact congrFun hw i

private theorem zeroPairCumulant {n : ℕ} (a : GaussianOccurrenceFamily (Fin 1) (0 + 0 + n))
    (he : Even n) (C : Matrix (Fin 0) (Fin 0) ℂ) :
    renormalizedVertexCumulant (q := 0) (n := n) a C =
      (Equiv.Perm.sign (witnessGridUnaryPermutation a) : ℂ) := by
  have heven (i : Fin 1) : Even (a.words i).length := by
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi, witnessGridUnaryLength]
    simpa only [Nat.zero_add] using he
  rw [jetKernelOneStep_cumulant_eq_wick_graph_sum a heven]
  have hconn (σ : Equiv.Perm (Fin 0)) :
      (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid = ⊤ := by
    ext i j
    obtain rfl : j = i := Subsingleton.elim _ _
    simp
  simp [hconn, GaussianOccurrenceFamily.wickSign, witnessGridUnaryPermutation,
    gaussianMomentCoefficient, Grassmann.pairNormalization]

/-- With one input and no fast pair, the normalized contraction evaluates
the original complete word in its original occurrence order, with the
actual fermionic sign. -/
theorem witnessGrid_zeroPairNormalizedContraction
    {L X : Type*} {n : ℕ} (a : GaussianOccurrenceFamily (Fin 1) (0 + 0 + n))
    (he : Even n) (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin 1) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (α : Fin n → L) (x : Fin n → X) :
    jetKernelOneStepNormalizedContraction (q := 0) (n := n) a g K α x =
      (Equiv.Perm.sign (witnessGridUnaryPermutation a) : ℂ) *
        K 0 (fun j => α (Fin.cast (Nat.zero_add n) ((a.words 0).get j)))
          (fun j => x (Fin.cast (Nat.zero_add n) ((a.words 0).get j))) := by
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hnorm : jetKernelOneStepDatumNormalization (q := 0) (n := n) a = 1 := by
    unfold jetKernelOneStepDatumNormalization
    rw [Fin.prod_univ_one, witnessGridUnaryLength, Nat.zero_add,
      div_self hn]
  rw [jetKernelOneStepNormalizedContraction, hnorm, one_mul]
  unfold jetKernelOneStepContraction
  let z : Fin (0 + 0) → L × X := fun i => Fin.elim0 i
  rw [tsum_eq_single z (fun y hy => (hy (funext fun i => Fin.elim0 i)).elim),
    zeroPairCumulant a he, mul_comm]
  unfold jetKernelOneStepInputProduct
  rw [Fin.prod_univ_one]
  have hocc (j : Fin (0 + 0 + n)) :
      jetKernelOneStepOccurrences (q := 0) z α x j =
        (α (Fin.cast (Nat.zero_add n) j), x (Fin.cast (Nat.zero_add n) j)) := by
    let i := Fin.cast (Nat.zero_add n) j
    have hi : Fin.natAdd (0 + 0) i = j := Fin.ext (by simp [i])
    conv_lhs => rw [← hi]
    rw [jetKernelOneStepOccurrences, Fin.append_right]
  simp only [hocc]

end TiltedIsing.Impl.Transfer
