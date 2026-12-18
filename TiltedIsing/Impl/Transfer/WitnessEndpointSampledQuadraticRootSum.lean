-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepCoordinates
import TiltedIsing.Impl.RG.JetKernelOneStepRowTransport
import Mathlib.Tactic

/-! # Summation with the complete marked word held fixed -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped BigOperators Classical

/-- For the spatial sum keep every position of the marked word absolute.
For an ordinary word only its anchor is separated from its relative row. -/
abbrev WitnessEndpointFixedRootRows {r : ℕ} (f : Fin r → ℕ)
    (root : Fin r) (pivot : (i : Fin r) → Fin (f i)) (L X : Type*) [Zero X] :=
  (i : Fin r) → {y : Fin (f i) → L × X // i ≠ root → (y (pivot i)).2 = 0}

/-- All rows in the original positions are enumerated once, including
coincident fields. The translation of the marked word is fixed to zero. -/
@[expose] def witnessEndpointFixedRootEquiv {r : ℕ} (f : Fin r → ℕ)
    (root : Fin r) (pivot : (i : Fin r) → Fin (f i)) (L X : Type*) [AddCommGroup X] :
    ((i : Fin r) → Fin (f i) → L × X) ≃
      (WitnessEndpointFixedRootRows f root pivot L X) × {x : Fin r → X // x root = 0} where
  toFun y :=
    let x i := if i = root then 0 else (y i (pivot i)).2
    (fun i => ⟨fun j => ((y i j).1, (y i j).2 - x i), by
      intro hi
      simp [x, hi]⟩, ⟨x, by simp [x]⟩)
  invFun p i j := (((p.1 i).val j).1, ((p.1 i).val j).2 + p.2.val i)
  left_inv y := by
    funext i j
    exact Prod.ext rfl (sub_add_cancel _ _)
  right_inv p := by
    have hx (i : Fin r) :
        (if i = root then 0 else ((p.1 i).val (pivot i)).2 + p.2.val i) = p.2.val i := by
      by_cases hi : i = root
      · subst i
        simp [p.2.property]
      · simp [hi, (p.1 i).property hi]
    apply Prod.ext
    · funext i
      apply Subtype.ext
      funext j
      refine Prod.ext rfl ?_
      change ((p.1 i).val j).2 + p.2.val i -
        (if i = root then 0 else ((p.1 i).val (pivot i)).2 + p.2.val i) = ((p.1 i).val j).2
      rw [hx, add_sub_cancel_right]
    · exact Subtype.ext (funext hx)

/-- The phase used to move the marked fields multiplies the entire
physical quadratic coefficient by one unit. This transports the
signed defect back to the original covariance and exterior factors. -/
theorem witnessEndpoint_sampledQuadraticDefect_norm_rephase
    {r q : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + 2))
    (ha : ∀ i, Even (a.words i).length) (M M₀ : Matrix (Fin q) (Fin q) ℂ)
    (u v : Fin q → ℂ) (E E₀ z₀ z₁ : ℂ)
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1) (hz₀ : ‖z₀‖ = 1) (hz₁ : ‖z₁‖ = 1) :
    let phase := ((∏ i, u i) * ∏ i, v i) * (z₀ * z₁)
    let M' : Matrix (Fin q) (Fin q) ℂ := fun i j => u i * v j * M i j
    ‖(z₀ * z₁ * E) * renormalizedVertexCumulant a M' -
        E₀ * renormalizedVertexCumulant a M₀‖ =
      ‖E * renormalizedVertexCumulant a M -
        phase⁻¹ * (E₀ * renormalizedVertexCumulant a M₀)‖ := by
  intro phase M'
  have hphase : ‖phase‖ = 1 := by simp [phase, norm_prod, hu, hv, hz₀, hz₁]
  have hn : phase ≠ 0 := by
    intro h
    rw [h, norm_zero] at hphase
    norm_num at hphase
  rw [show renormalizedVertexCumulant a M' = _ from
    jetKernelOneStep_cumulant_row_column a ha M u v]
  rw [show (z₀ * z₁ * E) * (((∏ i, u i) * ∏ i, v i) * renormalizedVertexCumulant a M) -
      E₀ * renormalizedVertexCumulant a M₀ =
      phase * (E * renormalizedVertexCumulant a M -
        phase⁻¹ * (E₀ * renormalizedVertexCumulant a M₀)) by
    rw [mul_sub, ← mul_assoc phase phase⁻¹, mul_inv_cancel₀ hn, one_mul]
    dsimp only [phase]
    ring, norm_mul, hphase, one_mul]

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. First sum the signed contraction defect over
ordinary translations for fixed relative words and one fixed marked
word. The ordinary row coefficients use the same relative masses
as the unshifted chart. The displacement factor enters only the mass
of the marked row. -/
theorem witnessEndpoint_fixedRootDefect_sum_le
    {r : ℕ} (f : Fin r → ℕ) (root : Fin r) (pivot : (i : Fin r) → Fin (f i))
    {L X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype L] [Fintype X]
    (K : (i : Fin r) → (Fin (f i) → L × X) → ℂ)
    (hK : ∀ i, i ≠ root → ∀ y (x : X),
      ‖K i (fun j => ((y j).1, (y j).2 + x))‖ = ‖K i y‖)
    (D : ((i : Fin r) → Fin (f i) → L × X) → ℂ)
    (G : (Fin (f root) → L × X) → ℝ) (C : ℝ) :
    let R := witnessEndpointFixedRootEquiv f root pivot L X
    let W (i : Fin r) (y : {y : Fin (f i) → L × X // i ≠ root → (y (pivot i)).2 = 0}) :=
      ‖K i y.val‖ * (if h : i = root then G (fun j => y.val (Fin.cast (congrArg f h.symm) j)) else 1)
    (∀ y, (∑ x, ‖D (R.symm (y, x))‖) ≤ C * G (y root).val) →
    (∑ y, ‖(∏ i, K i (y i)) * D y‖) ≤ C * ∏ i, ∑ y, W i y := by
  intro R W hD
  have hnorm (y : WitnessEndpointFixedRootRows f root pivot L X)
      (x : {x : Fin r → X // x root = 0}) (i : Fin r) :
      ‖K i (R.symm (y, x) i)‖ = ‖K i (y i).val‖ := by
    change ‖K i (fun j => (((y i).val j).1, ((y i).val j).2 + x.val i))‖ = _
    by_cases hi : i = root
    · subst i
      simp [x.property]
    · exact hK i hi (y i).val (x.val i)
  rw [← R.symm.sum_comp (fun y => ‖(∏ i, K i (y i)) * D y‖), Fintype.sum_prod_type]
  simp only [norm_mul, norm_prod, hnorm, ← Finset.mul_sum]
  have hpoint (y : WitnessEndpointFixedRootRows f root pivot L X) :
      (∏ i, ‖K i (y i).val‖) * (∑ x, ‖D (R.symm (y, x))‖) ≤ C * ∏ i, W i (y i) := by
    refine (mul_le_mul_of_nonneg_left (hD y) (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans_eq ?_
    have hGprod : (∏ i : Fin r,
        if h : i = root then G (fun j => (y i).val (Fin.cast (congrArg f h.symm) j)) else 1) =
        G (y root).val := by
      rw [Finset.prod_eq_single root]
      · rw [dite_eq_left rfl]
        rfl
      · intro i _ hi
        exact dite_eq_right hi
      · simp
    simp only [W, Finset.prod_mul_distrib, hGprod]
    ring
  refine (Finset.sum_le_sum fun y _ => hpoint y).trans_eq ?_
  rw [← Finset.mul_sum, Fintype.prod_sum]

end TiltedIsing.Impl.Transfer
