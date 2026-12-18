-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesOccurrenceRelabelling
public import TiltedIsing.Impl.RG.TruncatedExpectationNode
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.Tactic

/-! # The complete Wick sign in the planar ultraviolet occurrence order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem full_basis_wedge_ne_zero (n : ℕ) :
    ExteriorAlgebra.ιMulti ℂ n (Pi.basisFun ℂ (Fin n)) ≠ 0 := by
  let b := Pi.basisFun ℂ (Fin n)
  let S : Set.powersetCard (Fin n) n := ⟨Finset.univ, Finset.card_fin n⟩
  have h := ExteriorAlgebra.basis_apply_powersetCard b S
  have hEmb (i : Fin n) : Set.powersetCard.ofFinEmbEquiv.symm S i = i := by
    change (Finset.univ : Finset (Fin n)).orderEmbOfFin (Finset.card_fin n) i = i
    rw [Finset.orderEmbOfFin_apply]
    simp [Fin.sort_univ]
  rw [show ExteriorAlgebra.ιMulti_family ℂ n b S = ExteriorAlgebra.ιMulti ℂ n b by
    exact congrArg (ExteriorAlgebra.ιMulti ℂ n) (funext fun i => congrArg b (hEmb i))] at h
  exact h ▸ b.ExteriorAlgebra.ne_zero (Finset.univ : Finset (Fin n))

/-- Matching the complete exterior word at each vertex identifies the
global Wick signs up to the permutation of the grouped occurrence
carrier. Independent basis vectors distinguish every occurrence. -/
theorem physicalT3_nativeUV_wickSign_of_insertion
    {V : Type*} [Fintype V] [LinearOrder V] {q t : ℕ}
    (a A : GaussianOccurrenceFamily V (q + q + t))
    (e : Equiv.Perm (Fin (q + q + t)))
    (hWord : ∀ v, let b := Pi.basisFun ℂ (Fin (q + q + t))
      a.insertion (b ∘ e) v = A.insertion b v) :
    a.wickSign * (Equiv.Perm.sign e : ℂ) = A.wickSign := by
  let b := Pi.basisFun ℂ (Fin (q + q + t))
  have hProduct := congrArg (fun f : V → ExteriorAlgebra ℂ (Fin (q + q + t) → ℂ) =>
    ((Finset.univ.sort (· ≤ ·)).map f).prod) (funext hWord)
  rw [a.product, A.product] at hProduct
  have hPerm := (ExteriorAlgebra.ιMulti ℂ (q + q + t)).map_perm b e
  have hPerm' : ExteriorAlgebra.ιMulti ℂ (q + q + t) (b ∘ e) =
      (Equiv.Perm.sign e : ℂ) • ExteriorAlgebra.ιMulti ℂ (q + q + t) b := by
    simpa only [Units.smul_def, Int.cast_smul_eq_zsmul] using hPerm
  rw [hPerm', smul_smul] at hProduct
  have hSign := smul_left_injective ℂ (full_basis_wedge_ne_zero (q + q + t)) hProduct
  unfold GaussianOccurrenceFamily.wickSign
  rw [mul_right_comm, hSign]

/-- Extending the two colour permutations independently to the grouped
occurrence carrier multiplies their signs. The external block is fixed. -/
@[expose] def physicalT3NativeUVColourPermutation {q : ℕ} (t : ℕ)
    (b w : Equiv.Perm (Fin q)) : Equiv.Perm (Fin (q + q + t)) :=
  (finSumFinEquiv.symm.trans
    ((finSumFinEquiv.symm.trans ((b.sumCongr w).trans finSumFinEquiv)).sumCongr
      (Equiv.refl (Fin t)))).trans finSumFinEquiv

theorem physicalT3_nativeUVColourPermutation_sign {q : ℕ} (t : ℕ)
    (b w : Equiv.Perm (Fin q)) :
    (physicalT3NativeUVColourPermutation t b w).sign = b.sign * w.sign := by
  rw [physicalT3NativeUVColourPermutation, Equiv.Perm.sign_symm_trans_trans,
    Equiv.Perm.sign_sumCongr, ← Equiv.trans_assoc, Equiv.Perm.sign_symm_trans_trans,
    Equiv.Perm.sign_sumCongr]
  simp

@[simp] theorem physicalT3_nativeUVColourPermutation_black {q : ℕ} (t : ℕ)
    (b w : Equiv.Perm (Fin q)) (j : Fin q) :
    physicalT3NativeUVColourPermutation t b w (Fin.castAdd t (Fin.castAdd q j)) =
      Fin.castAdd t (Fin.castAdd q (b j)) := by
  simp [physicalT3NativeUVColourPermutation]

@[simp] theorem physicalT3_nativeUVColourPermutation_white {q : ℕ} (t : ℕ)
    (b w : Equiv.Perm (Fin q)) (j : Fin q) :
    physicalT3NativeUVColourPermutation t b w (Fin.castAdd t (Fin.natAdd q j)) =
      Fin.castAdd t (Fin.natAdd q (w j)) := by
  simp only [physicalT3NativeUVColourPermutation, Equiv.trans_apply,
    finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
    finSumFinEquiv_symm_apply_natAdd, Sum.map_inr, finSumFinEquiv_apply_right,
    finSumFinEquiv_apply_left]

@[simp] theorem physicalT3_nativeUVColourPermutation_external {q : ℕ} (t : ℕ)
    (b w : Equiv.Perm (Fin q)) (j : Fin t) :
    physicalT3NativeUVColourPermutation t b w (Fin.natAdd (q + q) j) =
      Fin.natAdd (q + q) j := by
  simp [physicalT3NativeUVColourPermutation]

/-- Two fully integrated occurrence families with equal complete
insertions have Wick signs that differ by their two colour
permutations, even when the carriers use different cardinality expressions. -/
theorem physicalT3_nativeUV_wickSign_of_colourBlocks
    {V : Type*} [Fintype V] [LinearOrder V] {q Q t u : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + t))
    (A : GaussianOccurrenceFamily V (Q + Q + u))
    (e : Fin (q + q + t) ≃ Fin (Q + Q + u)) (b w : Fin q ≃ Fin Q)
    (ht : t = 0) (hu : u = 0)
    (hb : ∀ j, e (Fin.castAdd t (Fin.castAdd q j)) = Fin.castAdd u (Fin.castAdd Q (b j)))
    (hw : ∀ j, e (Fin.castAdd t (Fin.natAdd q j)) = Fin.castAdd u (Fin.natAdd Q (w j)))
    (hWord : ∀ v, let basis := Pi.basisFun ℂ (Fin (Q + Q + u))
      a.insertion (basis ∘ e) v = A.insertion basis v) :
    let h : q = Q := by simpa only [Fintype.card_fin] using Fintype.card_congr b
    a.wickSign * ((Equiv.Perm.sign (b.trans (finCongr h.symm)) : ℂ) *
      (Equiv.Perm.sign (w.trans (finCongr h.symm)) : ℂ)) = A.wickSign := by
  have h : q = Q := by simpa only [Fintype.card_fin] using Fintype.card_congr b
  subst Q
  subst t
  subst u
  have he : e = physicalT3NativeUVColourPermutation 0 b w := by
    apply Equiv.ext
    intro j
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases j with j | j
    · obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
      rcases j with j | j
      · simpa only [finSumFinEquiv_apply_left, physicalT3_nativeUVColourPermutation_black]
          using hb j
      · simpa only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          physicalT3_nativeUVColourPermutation_white] using hw j
    · exact j.elim0
  subst e
  have hSign := physicalT3_nativeUV_wickSign_of_insertion a A _ hWord
  rw [physicalT3_nativeUVColourPermutation_sign] at hSign
  simpa only [finCongr_refl, Equiv.trans_refl, Units.val_mul, Int.cast_mul] using hSign

end TiltedIsing.Impl.RG.Packet3
