-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalPatchStencil
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitTorusPatch
import Mathlib.Tactic

/-! # The principal history residual with its original complete patch -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Matrix Lozenge Transfer Weak51
open scoped InnerProductSpace

/-- Add the patched section correction to the bare unit stencil before
taking the residual determinant. The two small Gram budgets are added
on the complete rows. The unpatched principal Gram factors control
the incomplete rows, and the original patch determinant multiplies
the entire residual. -/
theorem uvPrincipalResidual_mul_patch_le_of_sectionGram
    {T : RGTorusShape} (y : Fin 3 → ℂ) (weight : LiquidHoneycombWeights)
    (hy : ∀ d, ‖y d‖ = 1)
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    {p q : ℕ} {n t : V → ℕ} (P : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (e : Fin p ≃ Σ v, Fin (n v))
    (tree : Finset (ForestPair V)) (b w : Fin p → V)
    (he : ∀ i, (e i).1 = b i)
    (slotsB slotsW : Fin q ↪ Fin p)
    (hist : ContractionHistory q tree.toList.length)
    (x z : ∀ v, Fin (n v) → HexCoord) (ξ : Fin p → HexCoord)
    (hx : ∀ v i, (x v i : HexCoord ⧸ rgPeriodLattice T.basis) = ((P v).black i).val.1)
    (hz : ∀ v l, (z v l : HexCoord ⧸ rgPeriodLattice T.basis) = ((P v).white l).val.1)
    (bad : Finset (Fin p))
    (hcomplete : ∀ i ∉ bad, let v := (e i).1; let l := (e i).2
      (P v).patch l ≠ none ∧ ∀ d, ∃ l', (P v).patch l' = (P v).patch l ∧
        z v l' = x v l + honeycombOffset d)
    {H₀ H₁ H : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (base : HexCoord → HexCoord → ℂ) (J : Matrix (Fin p) (Fin p) ℂ)
    (U₀ W₀ : HexCoord → H₀) (U₁ W₁ : Fin p → H₁) (F G : Fin p → H)
    {η M a₀ a₁ c₀ c₁ : ℝ} (hη : 0 < η) (hM : 0 ≤ M)
    (hUL : a₀ + a₁ ≤ η/2) (hWR : c₀ + c₁ ≤ η/4)
    (hU₀ : ∀ i, ‖U₀ i‖ ≤ a₀) (hW₀ : ∀ i, ‖W₀ i‖ ≤ c₀)
    (hU₁ : ∀ i, ‖U₁ i‖ ≤ a₁) (hW₁ : ∀ i, ‖W₁ i‖ ≤ c₁)
    (hF : ∀ i, ‖F i‖ ≤ M) (hG : ∀ i, ‖G i‖ ≤ M)
    (hbase : ∀ x k, (∑ d : Fin 3, rgBerezinLiquidEdgeWeight weight d * y d *
      base (x + honeycombOffset d) k) = (if x = k then 1 else 0) + ⟪U₀ x,W₀ k⟫_ℂ) :
    let A := vacuumFirstChangeLeftPatch P e weight y
    let C₀ : Matrix (Fin p) (Fin p) ℂ := fun i j => base (z (e i).1 (e i).2) (ξ j)
    let C := C₀ + J
    (∀ i j, (A * J) i j = ⟪U₁ i,W₁ j⟫_ℂ) →
    (∀ i j, C i j = ⟪F i,G j⟫_ℂ) →
    ‖outerResidualIntegral tree (b ∘ slotsB) (w ∘ slotsW) hist (C.submatrix slotsB slotsW)‖ *
      (∏ v, ‖(rgTorusPatchMatrix (P v)
        (torusEntropyPatches_actualBerezinPatchKernel T weight y)).det‖) ≤
      (Real.exp (η*p) * (1+(4*(1+M)/η)*(3*M))^bad.card) *
        Real.exp (4 * (p-q+tree.toList.length : ℕ)) * (4 : ℝ)^(p-q+tree.toList.length) := by
  classical
  letI patchDecidableEq : DecidableEq V := fun a b => Classical.propDecidable (a = b)
  intro A C₀ C hJ hC
  let X (i : Fin p) := x (e i).1 (e i).2
  let U (i : Fin p) : WithLp 2 (H₀ × H₁) := WithLp.toLp 2 (U₀ (X i), U₁ i)
  let W (j : Fin p) : WithLp 2 (H₀ × H₁) := WithLp.toLp 2 (W₀ (ξ j), W₁ j)
  have hA : ∀ i j, A i j ≠ 0 → b i = b j := by
    intro i j hne
    rw [← he i, ← he j]
    by_contra hdiff
    apply hne
    cases hi : e i with
    | mk v l =>
      cases hj : e j with
      | mk u k =>
        simp only [hi,hj] at hdiff
        simp only [A,vacuumFirstChangeLeftPatch,Matrix.submatrix_apply,hi,hj]
        let K a := rgTorusPatchMatrix (P a) (torusEntropyPatches_actualBerezinPatchKernel T weight y)
        exact Matrix.blockDiagonal'_apply_ne K l k hdiff
  have norm_pair_le (u : H₀) (v : H₁) :
      ‖(WithLp.toLp 2 (u, v) : WithLp 2 (H₀ × H₁))‖ ≤ ‖u‖ + ‖v‖ := by
    rw [WithLp.prod_norm_eq_of_L2, Real.sqrt_le_iff]
    change 0 ≤ ‖u‖ + ‖v‖ ∧ ‖u‖^2 + ‖v‖^2 ≤ (‖u‖ + ‖v‖)^2
    exact ⟨by positivity, by nlinarith [mul_nonneg (norm_nonneg u) (norm_nonneg v)]⟩
  have hU (i : Fin p) : ‖U i‖ ≤ η/2 :=
    (norm_pair_le _ _).trans ((add_le_add (hU₀ _) (hU₁ i)).trans hUL)
  have hW (j : Fin p) : ‖W j‖ ≤ η/4 :=
    (norm_pair_le _ _).trans ((add_le_add (hW₀ _) (hW₁ j)).trans hWR)
  have hgood (i : Fin p) (hi : i ∉ bad) (j : Fin p) :
      (A*C) i j = (if X i = ξ j then 1 else 0) + ⟪U i,W j⟫_ℂ := by
    obtain ⟨v, l, hl⟩ : ∃ v l, e i = ⟨v,l⟩ := ⟨(e i).1,(e i).2,by cases e i <;> rfl⟩
    let complete (u : Σ v, Fin (n v)) :=
      (P u.1).patch u.2 ≠ none ∧ ∀ d, ∃ l', (P u.1).patch l' = (P u.1).patch u.2 ∧
        z u.1 l' = x u.1 u.2 + honeycombOffset d
    have hv : complete (e i) := hcomplete i hi
    rw [hl] at hv
    have hi' : e.symm ⟨v,l⟩ = i := e.symm_apply_eq.mpr hl.symm
    have hstencil := uvPrincipalLeftPatch_mul_eq_stencil y weight P e x z hx hz C₀
      (fun j u => base u (ξ j)) (fun _ _ => rfl) v l hv.1 hv.2 j
    rw [hi'] at hstencil
    have hAC : A * C = A * C₀ + A * J := Matrix.mul_add _ _ _
    have hX : X i = x v l := congrArg (fun u : Σ v, Fin (n v) => x u.1 u.2) hl
    rw [hAC, Matrix.add_apply, hJ]
    change (vacuumFirstChangeLeftPatch P e weight y * C₀) i j + _ = _
    rw [hstencil, hbase, hX]
    simp only [U, W, WithLp.prod_inner_apply, hX, add_assoc]
  obtain ⟨hrow,hcol⟩ := vacuumFirstChangeLeftPatch_bounds P e weight y hy
  have hdet := physicalField_outerResidual_mul_leftPatchDet_le_of_completeStencil
    tree b w slotsB slotsW hist C A hA
    X ξ bad hη hM (by norm_num : (0:ℝ) ≤ 3) hrow hcol U W F G hC hF hG hU hW hgood
  simpa only [A,vacuumFirstChangeLeftPatch_det,norm_prod,show (3 : ℝ)+1 = 4 by norm_num] using hdet

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
