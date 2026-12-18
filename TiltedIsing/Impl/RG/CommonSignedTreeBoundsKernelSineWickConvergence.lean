-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickCoefficient
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelWickMass

import TiltedIsing.Impl.RG.JetKernelOneStepInputMass
import TiltedIsing.Impl.RG.JetKernelOneStepContraction
import Mathlib.Tactic

/-! # Signed row convergence from the actual input kernels -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators InnerProductSpace

/-- Absolute convergence of the original complete Wick row used for the
signed reindexing. This requires only finite child norms at the current
shell. The grouped position estimates can then be sharper than this
convergence argument, in particular for the incoming sine slopes. -/
theorem wickSineCompleteRow_summable_of_finiteAt
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    {g : JetKernelOneStepPairingData p} {κ η b s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p)
    (hη : 0 ≤ η) (hb : 0 < b) (hK : ∀ i, (K i).FiniteAt η b s)
    (hdeg : ∀ i, 2 ≤ (d.words i).length)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1))) :
    Summable (fun z : {z : Fin (q + q + (n + 1)) → JetLeg × Pt //
        (z ((d.words root).get (pivot root))).2 = 0} =>
      wickSineCompleteRow d h g s mask K z.val) := by
  letI shellNormedGroup := S.normedGroup
  letI shellInnerSpace := S.innerSpace
  let gs := jetKernelOneStepJetPairing s g.value
  let M := jetKernelOneStepMaskedInput d mask (fun i => (K i).rescaleJets s)
  have htrans t l m : gs (l.1, l.2 + t) (m.1, m.2 + t) = gs l m := by
    simp only [gs, jetKernelOneStepJetPairing, g.translate]
  obtain ⟨hg, hU, hV⟩ := jetKernelOneStep_concrete_gram s cΓ S.scale_pos g.value
    S.left S.right S.gram S.left_bound S.right_bound
  have hgs (l m : JetLeg) :
      Summable (fun x : Pt => ‖gs (l, x) (m, 0)‖ * jetKernelOneStepLineWeight (0 * Real.sqrt (Real.sqrt 2)) s x) ∧
      (∑' x : Pt, ‖gs (l, x) (m, 0)‖ * jetKernelOneStepLineWeight (0 * Real.sqrt (Real.sqrt 2)) s x) ≤ c₁ / s := by
    have he (x : Pt) :
        gs (l, x) (m, 0) =
          ((s : ℂ) ^ (l.2.order + m.2.order))⁻¹ * g.value (l, x) (m, 0) := by
      simp only [gs, jetKernelOneStepJetPairing, pow_add, mul_inv_rev]
      rw [mul_comm (((s : ℂ) ^ l.2.order)⁻¹)]
    let w (x : Pt) := ‖gs (l, x) (m, 0)‖ * jetKernelOneStepLineWeight κ s x
    have hw : Summable w := by
      simp only [w, he, norm_mul, mul_assoc]
      exact (S.line_summable l m).mul_left _
    have hwSum : ∑' x, w x ≤ c₁ / s := by
      dsimp only [w]
      simp_rw [he]
      exact (jetKernelOneStep_rescaled_tree_line s c₁ S.scale_pos (l.2.order + m.2.order)
        (fun x => g.value (l, x) (m, 0)) (jetKernelOneStepLineWeight κ s)
        (S.line_bound l m)).2
    have hle (x : Pt) :
        ‖gs (l, x) (m, 0)‖ * jetKernelOneStepLineWeight (0 * Real.sqrt (Real.sqrt 2)) s x ≤ w x := by
      simp only [zero_mul, jetKernelOneStepLineWeight, Real.exp_zero, mul_one, w]
      exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (mul_nonneg S.kappa_nonneg (Real.sqrt_nonneg _)))
    have hsm := hw.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) hle
    exact ⟨hsm, (hsm.tsum_le_tsum hle hw).trans hwSum⟩
  let A (i : Fin (r + 1)) (y : {y : Fin (d.words i).length → JetLeg × Pt // (y (pivot i)).2 = 0}) :=
    ‖M i (fun j => (y.val j).1) (fun j => (y.val j).2)‖
  have hA (i : Fin (r + 1)) : Summable (A i) := by
    have hL : (d.words i).length = ((d.words i).length - 2) + 2 :=
      (Nat.sub_add_cancel (hdeg i)).symm
    have h₁ := ((hK i).masked_joint_of_length hb S.scale_pos _ _ hL (pivot i) 1 (mask i)).1
    have h₂ := h₁.mul_left (s ^ 2)
    refine h₂.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro y
    simp only [one_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ S.scale_pos.ne'), A, M,
      jetKernelOneStepMaskedInput]
    apply le_mul_of_one_le_left (norm_nonneg _)
    exact Real.one_le_exp (mul_nonneg hη (Real.sqrt_nonneg _))
  have hrow := (wickHistory_pinnedMass_le_of_rows d h mask (fun i => (K i).rescaleJets s)
    gs htrans 0 s (c₁ / s) (Real.sqrt (cΓ * s)) le_rfl S.scale_pos.le
    (div_nonneg S.line_pos.le S.scale_pos.le) (Real.sqrt_nonneg _)
    _ _ hg hU hV (fun l m => (hgs l m).1) (fun l m => (hgs l m).2)
    0 root pivot hpin (fun i => ∑' y, A i y)
    (fun i => by simpa only [zero_mul, Real.exp_zero, one_mul, A, M] using hA i)
    (fun i => by simp only [zero_mul, Real.exp_zero, one_mul, A, M]; exact le_rfl)).1
  have hm :
      Summable (fun z : {z : Fin (q + q + (n + 1)) → JetLeg × Pt //
          (z (Fin.natAdd (q + q) (0 : Fin (n + 1)))).2 = 0} =>
        ‖wickSineCompleteRow d h g s mask K z.val‖) := by
    have he (z : Fin (q + q + (n + 1)) → JetLeg × Pt) :
        wickSineCompleteRow d h g s mask K z =
          jetKernelOneStepInputProduct d M z *
            renormalizedVertexBBFChannel d
              (jetKernelOneStepCovariance gs (fun i => z (Fin.castAdd (n + 1) i)))
              h.1.val h.2.val := by
      rw [wickSineCompleteRow]
      rfl
    simp_rw [he]
    simpa only [zero_mul, Real.exp_zero, one_mul, M] using hrow
  let E : {z : Fin (q + q + (n + 1)) → JetLeg × Pt //
      (z ((d.words root).get (pivot root))).2 = 0} ↪
      {z : Fin (q + q + (n + 1)) → JetLeg × Pt //
      (z (Fin.natAdd (q + q) (0 : Fin (n + 1)))).2 = 0} :=
    ⟨fun z => ⟨z.val, (congrArg (fun k => (z.val k).2) hpin).symm.trans z.property⟩,
      fun _ _ he => Subtype.ext (congrArg (fun z : {z : Fin (q + q + (n + 1)) → JetLeg × Pt //
        (z (Fin.natAdd (q + q) (0 : Fin (n + 1)))).2 = 0} => z.val) he)⟩
  exact (hm.comp_injective E.injective).of_norm

end TiltedIsing.Impl.RG.Packet3
