-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellUnarySum
public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellNonlinear
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellIncrementNorm
import TiltedIsing.Impl.Reference.NativeUVInputC3TopPinnedReadout
import TiltedIsing.Impl.Reference.NativeUVInputC3TopContractionAmbient
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellArity

/-! # Exact split and weighted increment of the C.3 shell -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem arity_zero
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (top : NativeUVC3TopDilation) (M : ℕ) (h k : ℤ)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool) (j : Fin u.card ⊕ Fin q) :
    nativeUVC3TopShellArityCoefficient (r := r) L hL top M h k 0 v χ u α j = 0 := by
  classical
  unfold nativeUVC3TopShellArityCoefficient
  apply Finset.sum_eq_zero
  intro S hS
  obtain ⟨l⟩ := (inferInstance : Nonempty (Fin (r+q)))
  have hn := referenceUV_incomingBlocks_filter_card_eq_one S.val (referenceUV_incomingFamily_full S) l
  have hcard := (Finset.mem_filter.mp hS).2
  obtain ⟨T,hT⟩ := Finset.card_eq_one.mp hn
  have hm := Finset.mem_singleton_self T
  rw [← hT] at hm
  exact False.elim ((Finset.notMem_empty T) (Finset.card_eq_zero.mp hcard ▸ (Finset.mem_filter.mp hm).1))

/-- Empty-shell contraction reads the upper coefficient from the one-block
arity with the same top dilation and pinning factor. -/
theorem nativeUVC3TopCoefficient_eq_emptyShellArity_one
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top : NativeUVC3TopDilation) (M h : ℕ) (hM : h ≤ M)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (χ : Fin q → Bool) (u : Finset (Fin (2*d)))
    (α : Fin u.card → Bool × Bool) (j : Fin u.card ⊕ Fin q) :
    nativeUVC3TopCoefficient L width hL hw top h M r χ α j =
      nativeUVC3TopShellArityCoefficient (r := r) L hL top M h h 1
        (nativeUVTorusPotential L width hL hw) χ u α j := by
  classical
  let v := nativeUVTorusPotential L width hL hw
  have hM' : (h : ℤ) ≤ ((M+1 : ℕ) : ℤ) := by exact_mod_cast hM.trans (Nat.le_succ M)
  have htop := nativeUVC3TopFullCoefficient_eq_shellContraction L hL top M h h hM' hM' v hv χ u j α (r := r)
  have hpin := nativeUVC3TopFullCoefficient_wrapped_eq_pinned (r := r) L hL v hv χ α top h M j j
  have hC : nativeUVC3TopCoefficient L width hL hw top h M r χ α j =
      ((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
        (nativeUVC3TopConnectedShellContraction (r := r) L hL top M (M+1) h h v χ u α) := by
    rw [← htop, hpin, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne')),
      one_smul]
    rfl
  rw [hC]
  let A := referenceUV_incomingFamilies (r := r) (q := q)
  let F (S : A) := ((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
    (nativeUVC3TopShellBlockContraction L hL top M (M+1) h h v S.val
      (referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S)) χ u α)
  have hA (S : A) (_ : S ∈ A.attach) : S.val.card ∈ Finset.range (r+q+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (incomingFamily_card_le S))
  have hsum : ((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
      (nativeUVC3TopConnectedShellContraction (r := r) L hL top M (M+1) h h v χ u α) =
        ∑ b ∈ Finset.range (r+q+1), nativeUVC3TopShellArityCoefficient (r := r)
          L hL top M h h b v χ u α j := by
    unfold nativeUVC3TopConnectedShellContraction
    simp only [map_sum, Finset.smul_sum]
    exact (Finset.sum_fiberwise_of_maps_to hA F).symm
  rw [hsum]
  apply Finset.sum_eq_single 1
  · intro b _ hb
    by_cases hz : b = 0
    · subst b
      exact arity_zero L hL top M h h v χ u α j (r := r)
    unfold nativeUVC3TopShellArityCoefficient
    apply Finset.sum_eq_zero
    intro S hS
    have hcard := (Finset.mem_filter.mp hS).2
    rw [nativeUVC3TopShellBlock_emptyBand_eq_zero_of_many L hL top M h v S.val
      (by omega) _ χ u α, map_zero, smul_zero]
  · intro hn
    obtain ⟨i⟩ := (inferInstance : Nonempty (Fin (r+q)))
    exact (hn (Finset.mem_range.mpr (by have hi := i.isLt; omega))).elim

/-- The finite signed increment separates into the unary change
and the sum of nonlinear occupied families. -/
theorem nativeUVC3TopCoefficient_shellIncrement_eq
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hL₁ : 1 ≤ L)
    (top : NativeUVC3TopDilation) (M h : ℕ) (hh : 1 ≤ h) (hM : h ≤ M)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (χ : Fin q → Bool) (u : Finset (Fin (2*d)))
    (α : Fin u.card → Bool × Bool) (j : Fin u.card ⊕ Fin q) :
    let v := nativeUVTorusPotential L width hL hw
    nativeUVC3TopCoefficient L width hL hw top (h-1) M r χ α j -
      nativeUVC3TopCoefficient L width hL hw top h M r χ α j =
      (nativeUVC3TopShellArityCoefficient (r := r) L hL top M ((h : ℤ)-1) h 1 v χ u α j -
        nativeUVC3TopShellArityCoefficient (r := r) L hL top M h h 1 v χ u α j) +
      nativeUVC3TopNonlinearShellCoefficient (r := r) L hL top M h v χ u α j := by
  classical
  intro v
  rw [nativeUVC3TopCoefficient_eq_sum_shellArity L width hL hw hL₁ top M h hh hM χ u α j (r := r),
    nativeUVC3TopCoefficient_eq_emptyShellArity_one L width hL hw top M h hM hv χ u α j (r := r)]
  have hstep : ((h-1 : ℕ) : ℤ) = (h : ℤ)-1 := by omega
  rw [hstep]
  let S b := nativeUVC3TopShellArityCoefficient (r := r) L hL top M ((h : ℤ)-1) h b v χ u α j
  let C := nativeUVC3TopShellArityCoefficient (r := r) L hL top M h h 1 v χ u α j
  change (∑ b ∈ Finset.range (r+q+1), S b) - C = S 1 - C + ∑ k ∈ Finset.range (r+q-1), S (k+2)
  obtain ⟨i⟩ := (inferInstance : Nonempty (Fin (r+q)))
  have ht : r+q+1 = (r+q-1)+1+1 := by have hi := i.isLt; omega
  rw [ht, Finset.sum_range_succ', Finset.sum_range_succ']
  have hz : S 0 = 0 := arity_zero L hL top M ((h : ℤ)-1) h v χ u α j (r := r)
  rw [hz, add_zero]
  abel

end TiltedIsing.Impl.Reference
