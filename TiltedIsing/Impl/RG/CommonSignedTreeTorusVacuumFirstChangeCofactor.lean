-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeBorderGram
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePatch
import TiltedIsing.Impl.RG.ForestFormulaTensor
import Mathlib.Tactic

/-! # Patch bounds on the cofactor with the original column mask -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Matrix MeasureTheory
open scoped InnerProductSpace TensorProduct

private noncomputable def complementEquivOfEmbedding {p q : ℕ}
    (e : Fin p ↪ Fin q) : Fin p ⊕ Fin (q-p) ≃ Fin q := by
  classical
  let s := Set.range e
  let a := Equiv.ofInjective e e.injective
  have hcard : Fintype.card (↥sᶜ : Type) = q-p := by
    rw [Fintype.card_compl_set, Fintype.card_fin, ← Fintype.card_congr a, Fintype.card_fin]
  exact (Equiv.sumCongr a (Fintype.equivFinOfCardEq hcard).symm).trans (Equiv.sumCompl (· ∈ s))

private theorem complementEquivOfEmbedding_inl {p q : ℕ}
    (e : Fin p ↪ Fin q) (i : Fin p) : complementEquivOfEmbedding e (.inl i) = e i := rfl

/-- The full patch can be applied before taking an arbitrary minor.
Bounding the squared row masses of the patch suffices to charge the
deleted columns, in any ordering. -/
theorem vacuumFirstChange_minor_le_of_patchGram
    {p q : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (rows cols : Fin p ↪ Fin q) (C A : Matrix (Fin q) (Fin q) ℂ) (U V : Fin q → H)
    (hGram : ∀ i j, (C * A) i j = ⟪U i, V j⟫_ℂ)
    {B : ℝ} (hB : ∀ i, (∑ j, ‖A i j‖^2) ≤ B) :
    ‖(C.submatrix rows cols).det‖ * ‖A.det‖ ≤
      ((∏ i, max 1 ‖U i‖) * ∏ j, max 1 ‖V j‖) *
        Real.exp (((1 + B) / 2) * (q-p : ℕ)) := by
  have h := vacuumFirstChange_borderedMinor_le_of_patchGram
    (complementEquivOfEmbedding rows) (complementEquivOfEmbedding cols) C A U V hGram
    (fun i => hB _)
  simpa only [Function.comp_def, complementEquivOfEmbedding_inl, Fintype.card_fin] using h

/-- Forest interpolation preserves the patched Gram costs when the
patch joins only occurrences of the same endpoint. This applies to a
column mix before patching, with the actual column mask. -/
theorem vacuumFirstChange_forestMinor_le_of_patchGram
    {V H : Type*} [Fintype V] [DecidableEq V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {p q : ℕ} (rows cols : Fin p ↪ Fin q) (b w : Fin q → V)
    (A C : Matrix (Fin q) (Fin q) ℂ)
    (hA : ∀ i j, A i j ≠ 0 → w i = w j)
    (g : SimpleGraph V) (t : Sym2 V → ℝ) (U W : Fin q → H)
    (hGram : ∀ i j, (C * A) i j = ⟪U i, W j⟫_ℂ)
    {B : ℝ} (hB : ∀ i, (∑ j, ‖A i j‖^2) ≤ B) :
    let M : Matrix (Fin q) (Fin q) ℂ := fun i j => (forestInterpolation g t (b i) (w j) : ℂ) * C i j
    ‖(M.submatrix rows cols).det‖ * ‖A.det‖ ≤
      ((∏ i, max 1 ‖U i‖) * ∏ j, max 1 ‖W j‖) * Real.exp (((1+B)/2) * (q-p : ℕ)) := by
  intro M
  obtain ⟨v, hv, hvNorm⟩ := forestInterpolation_exists_complex_unit_gram g t
  have hM (i j : Fin q) : (M * A) i j =
      ⟪v (b i) ⊗ₜ[ℂ] U i, v (w j) ⊗ₜ[ℂ] W j⟫_ℂ := by
    rw [TensorProduct.inner_tmul, hv, ← hGram, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : A k j = 0
    · simp [hk]
    · change ((forestInterpolation g t (b i) (w k) : ℂ) * C i k) * A k j = _
      rw [hA k j hk, mul_assoc]
  have h := vacuumFirstChange_minor_le_of_patchGram rows cols M A _ _ hM hB
  simpa only [TensorProduct.norm_tmul, hvNorm, one_mul] using h

end TiltedIsing.Impl.RG.Packet3

