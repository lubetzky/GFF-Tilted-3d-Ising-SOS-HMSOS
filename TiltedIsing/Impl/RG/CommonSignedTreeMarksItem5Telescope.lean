-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelMarks

import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Tactic

/-! # Signed finite differences at child and line occurrences -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- A product telescope chooses a slot and replaces it by its difference.
Earlier slots have already been replaced. This description allows zero
unchanged factors and zero differences. -/
noncomputable def item5ProductMark {n : ℕ} (old new : Fin n → ℂ) (i : Fin n) : ℂ :=
  (∏ j ∈ Finset.univ.erase i, if j < i then new j else old j) * (new i - old i)

/-- The finite product difference is exactly the sum over selected
occurrences, even when several occurrences have identical values. -/
theorem item5_product_sub_eq {n : ℕ} (old new : Fin n → ℂ) :
    (∏ i, new i) - (∏ i, old i) = ∑ i, item5ProductMark old new i := by
  let P := MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ
  have h := P.map_sub_map_piecewise new old (Finset.univ : Finset (Fin n))
  simp only [P, MultilinearMap.mkPiAlgebra_apply, Finset.piecewise_univ, Finset.mem_univ,
    true_implies] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  have he : (fun j => if j < i then new j else if i = j then new j - old j else old j) =
      Function.update (fun j => if j < i then new j else old j) i (new i - old i) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [hj, Ne.symm hj]
  rw [he, Finset.prod_update_of_mem (Finset.mem_univ i), item5ProductMark, mul_comm,
    Finset.sdiff_singleton_eq_erase]

/-- The BBF integrand changes by a child mark, a line mark or a residual
determinant difference. When this identity is used in a source allocation,
the unchanged children retain their original allocated subwords. -/
theorem bbfProduct_sub_eq_item5_marks {t l r : ℕ} (X Y : KernelOcc t l r → ℂ) :
    let childX : Fin t → ℂ := fun i => X (.inl i)
    let childY : Fin t → ℂ := fun i => Y (.inl i)
    let lineX : Fin l → ℂ := fun i => X (.inr (.inl i))
    let lineY : Fin l → ℂ := fun i => Y (.inr (.inl i))
    let MX : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j => X (.inr (.inr (i, j)))
    let MY : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j => Y (.inr (.inr (i, j)))
    bbfProduct Y - bbfProduct X =
      (∑ i, item5ProductMark childX childY i) * (∏ i, lineX i) * MX.det +
      (∏ i, childY i) * (∑ i, item5ProductMark lineX lineY i) * MX.det +
      (∏ i, childY i) * (∏ i, lineY i) * (MY.det - MX.det) := by
  intro childX childY lineX lineY MX MY
  rw [← item5_product_sub_eq childX childY, ← item5_product_sub_eq lineX lineY]
  unfold bbfProduct
  change (∏ i, childY i) * (∏ i, lineY i) * MY.det -
    (∏ i, childX i) * (∏ i, lineX i) * MX.det = _
  ring

/-- Only the physical divisors occur in a ratio mark. The marked
difference multiplies the surviving inverse normalization factors. -/
theorem item5_inverseRatio_sub (z z' : ℂ) (hz : 1 + z ≠ 0) (hz' : 1 + z' ≠ 0) :
    (1 + z')⁻¹ - (1 + z)⁻¹ = (z - z') * ((1 + z')⁻¹ * (1 + z)⁻¹) := by
  field_simp
  ring

/-- The prepared source coefficient telescopes at its incoming coefficient
or at one of the normalization factors, including at degree zero. -/
theorem item5_normalize_sub (U V : Raw) (z z' : ℂ)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    sourceRGRawNormalize (1 + z') V n a x - sourceRGRawNormalize (1 + z) U n a x =
      (1 + z')⁻¹ ^ (n / 2) * (V n a x - U n a x) +
      (∑ i : Fin (n / 2), item5ProductMark (fun _ => (1 + z)⁻¹) (fun _ => (1 + z')⁻¹) i) *
        U n a x := by
  rw [← item5_product_sub_eq]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, sourceRGRawNormalize]
  ring

end TiltedIsing.Impl.RG.Packet3
