-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceMatchedGram
public import TiltedIsing.Impl.RG.JetKernelOneStepRescaling
import Mathlib.Tactic

/-! # Uniform residual vector estimates after jet transport -/

public section

namespace TiltedIsing.Impl.RG

open scoped InnerProductSpace

/-- Rescaling a Gram vector by its jet degree preserves its relative
spatial displacement bound because both positions have the same label.
The uniform norm bound is the one used for undifferentiated Gram rows
(the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceShellRescaledVector_bounds_of_displacement
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {s M R : ℝ} (hs : 0 < s) (hR : 0 ≤ R) (A : JetLeg × (ℤ × ℤ) → E)
    (hA : ∀ l, ‖A l‖ ≤ M * s ^ l.1.2.order)
    (hD : ∀ (l : JetLeg) (x y : ℤ × ℤ),
      ‖A (l, x) - A (l, y)‖ ≤ R * ‖jetShellSite x - jetShellSite y‖ * ‖A (l, y)‖) :
    let B := jetKernelOneStepRescaledVector s (fun l => l.1.2.order) A
    (∀ l, ‖B l‖ ≤ M) ∧
    (∀ (l : JetLeg) (x y : ℤ × ℤ),
      ‖B (l, x) - B (l, y)‖ ≤ R * ‖jetShellSite x - jetShellSite y‖ * M) := by
  intro B
  have hB := jetKernelOneStep_rescaled_norm s M (fun l => l.1.2.order) A hs hA
  refine ⟨hB, fun l x y => ?_⟩
  have h : ‖B (l, x) - B (l, y)‖ ≤
      R * ‖jetShellSite x - jetShellSite y‖ * ‖B (l, y)‖ := by
    dsimp only [B, jetKernelOneStepRescaledVector, Prod.fst]
    rw [← smul_sub, norm_smul, norm_smul, ← mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hD l x y) (norm_nonneg _)
  exact h.trans (mul_le_mul_of_nonneg_left (hB (l, y)) (mul_nonneg hR (norm_nonneg _)))

/-- The same actual shell Gram space realizes the rescaled pairing.
The two vector displacement estimates use the same momentum radius
and have no jet-order factors left in their row norms
(the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem JetKernelTreeShellControl.rescaledGram_of_displacement
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ R : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ)
    (hR : 0 ≤ R) (hD : G.HasDisplacementBound R) :
    letI := G.normedGroup
    letI := G.innerSpace
    let A := jetKernelOneStepRescaledVector s (fun l => l.1.2.order) G.left
    let B := jetKernelOneStepRescaledVector s (fun l => l.1.2.order) G.right
    let M := Real.sqrt (cΓ * s)
    (∀ l m, jetKernelOneStepJetPairing s g.value l m = ⟪A l, B m⟫_ℂ) ∧
      (∀ l, ‖A l‖ ≤ M) ∧ (∀ l, ‖B l‖ ≤ M) ∧
      (∀ (l : JetLeg) (x y : ℤ × ℤ),
        ‖A (l, x) - A (l, y)‖ ≤ R * ‖jetShellSite x - jetShellSite y‖ * M) ∧
      (∀ (l : JetLeg) (x y : ℤ × ℤ),
        ‖B (l, x) - B (l, y)‖ ≤ R * ‖jetShellSite x - jetShellSite y‖ * M) := by
  let := G.normedGroup
  let := G.innerSpace
  have h := jetKernelOneStep_concrete_gram s cΓ G.scale_pos g.value G.left G.right
    G.gram G.left_bound G.right_bound
  have ha := sourceShellRescaledVector_bounds_of_displacement G.scale_pos hR
    G.left G.left_bound hD.1
  have hb := sourceShellRescaledVector_bounds_of_displacement G.scale_pos hR
    G.right G.right_bound hD.2
  exact ⟨h.1, ha.1, hb.1, ha.2, hb.2⟩

/-- The ordinary rescaled tree rows retain their full spatial weight
and have a common row bound before the jet labels are chosen
(the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem JetKernelTreeShellControl.rescaledLine_summable
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (l m : JetLeg) :
    let row (x : ℤ × ℤ) :=
      ‖jetKernelOneStepJetPairing s g.value (l, x) (m, 0)‖ *
        jetKernelOneStepLineWeight κ s x
    Summable row ∧ (∑' x, row x) ≤ c₁ / s := by
  intro row
  have hrow (x : ℤ × ℤ) : row x = (s ^ (l.2.order + m.2.order))⁻¹ *
      (‖g.value (l, x) (m, 0)‖ * jetKernelOneStepLineWeight κ s x) := by
    simp only [row, jetKernelOneStepJetPairing, norm_mul, norm_inv, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos G.scale_pos, pow_add, mul_inv_rev]
    ring
  let f (x : ℤ × ℤ) := ‖g.value (l, x) (m, 0)‖ * jetKernelOneStepLineWeight κ s x
  let a := (s ^ (l.2.order + m.2.order))⁻¹
  have he : row = fun x => a * f x := funext hrow
  rw [he]
  have hf : Summable f := G.line_summable l m
  refine ⟨hf.mul_left a, ?_⟩
  rw [tsum_mul_left]
  have hab : 0 ≤ a := inv_nonneg.mpr (pow_nonneg G.scale_pos.le _)
  have hbound : (∑' x, f x) ≤ c₁ * s ^ (l.2.order + m.2.order) / s := G.line_bound l m
  apply (mul_le_mul_of_nonneg_left hbound hab).trans_eq
  have hn : s ≠ 0 := G.scale_pos.ne'
  dsimp only [a]
  field_simp

/-- A smaller spatial exponent keeps the same Gram vectors and reduces
only the row weights. This permits the ordinary and displaced selected
rows to use one common positive exponent. -/
@[expose] noncomputable def JetKernelTreeShellControl.shrinkSpatialExponent
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ κ' s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hκ' : 0 ≤ κ') (hκ : κ' ≤ κ) :
    JetKernelTreeShellControl g κ' s c₁ cΓ := by
  let row (c : ℝ) (l m : JetLeg) (x : ℤ × ℤ) :=
    ‖g.value (l, x) (m, 0)‖ * jetKernelOneStepLineWeight c s x
  have hrow (l m : JetLeg) (x : ℤ × ℤ) : row κ' l m x ≤ row κ l m x := by
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right hκ (Real.sqrt_nonneg _)
  have hsum (l m : JetLeg) : Summable (row κ' l m) :=
    (G.line_summable l m).of_nonneg_of_le
      (fun x => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) (hrow l m)
  exact
    { G with
      kappa_nonneg := hκ'
      line_summable := hsum
      line_bound := fun l m =>
        ((hsum l m).tsum_le_tsum (hrow l m) (G.line_summable l m)).trans (G.line_bound l m) }

/-- Changing only the spatial exponent preserves the actual Gram
displacement estimates in the same Hilbert space. -/
theorem JetKernelTreeShellControl.hasDisplacementBound_shrinkSpatialExponent
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ κ' s c₁ cΓ R : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hκ' : 0 ≤ κ') (hκ : κ' ≤ κ)
    (hD : G.HasDisplacementBound R) :
    (G.shrinkSpatialExponent hκ' hκ).HasDisplacementBound R :=
  hD

end TiltedIsing.Impl.RG
