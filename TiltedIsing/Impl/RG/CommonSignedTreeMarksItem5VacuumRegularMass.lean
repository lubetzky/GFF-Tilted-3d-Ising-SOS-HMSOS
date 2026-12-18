-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRootMass
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFieldChannel

import TiltedIsing.Impl.RG.JetKernelOneStepRescaling

/-! # The physical regular vacuum history at the primitive shell prices -/

public section

open scoped BigOperators InnerProductSpace

namespace TiltedIsing.Impl.RG.Packet3

/-- A field-free regular history moves all jet powers into the complete
child slices. Only the root child requires an absolute source-pinned
slice. This uses ordinary primitive line and Gram control on either
chart at shell zero. -/
theorem item5_vacuumHistory_mass_le_of_shellControl
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) {r q n : ℕ} (hn : n = 0)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (A : (i : Fin (r + 1)) →
      {z : Fin (a.words i).length → JetLeg × Pt // (z (pivot i)).2 = 0} → ℝ)
    (hA : ∀ i z, 0 ≤ A i z) (hAs : ∀ i, Summable (A i)) :
    let K' (i : Fin (r + 1)) (l : Fin (a.words i).length → JetLeg) (x : Fin (a.words i).length → Pt) :=
      (s : ℂ) ^ jetWordOrder l * K i l x
    (∀ (i : Fin (r + 1)), i ≠ root → ∀ (t : Pt)
        (z : {z : Fin (a.words i).length → JetLeg × Pt // (z (pivot i)).2 = 0}),
      ‖K' i (Prod.fst ∘ z.val) (fun k => (z.val k).2 + t)‖ ≤ A i z) →
    Summable (fun z : Fin (a.words root).length → JetLeg × Pt =>
      ‖K' root (Prod.fst ∘ z) (Prod.snd ∘ z)‖) →
    let row (z : Fin (q + q + n) → JetLeg × Pt) :=
      ‖jetKernelOneStepInputProduct a K z *
        renormalizedVertexBBFChannel a
          (jetKernelOneStepCovariance g.value (fun i => z (Fin.castAdd n i))) h.1.val h.2.val‖
    let N (i : Fin (r + 1)) := if i = root then
      ∑' z : Fin (a.words root).length → JetLeg × Pt,
        ‖K' root (Prod.fst ∘ z) (Prod.snd ∘ z)‖
      else ∑' z, A i z
    Summable row ∧ (∑' z, row z) ≤ (cΓ * s) ^ (q - r) * (∏ i, N i) * (c₁ / s) ^ r := by
  subst n
  classical
  intro K' hK hroot row N
  letI shellNormedGroup := S.normedGroup
  letI shellInnerSpace := S.innerSpace
  let gs := sourceRGRescaledPairing g s
  have hgs : gs.value = jetKernelOneStepJetPairing s g.value := rfl
  obtain ⟨hg, hU, hV⟩ := jetKernelOneStep_concrete_gram s cΓ S.scale_pos g.value
    S.left S.right S.gram S.left_bound S.right_bound
  have hline (l m : JetLeg) :
      Summable (fun t : Pt => ‖gs.value (l, t) (m, 0)‖) ∧
        (∑' t : Pt, ‖gs.value (l, t) (m, 0)‖) ≤ c₁ / s := by
    have hpoint (t : Pt) :
        gs.value (l, t) (m, 0) = ((s : ℂ) ^ (l.2.order + m.2.order))⁻¹ * g.value (l, t) (m, 0) := by
      simp only [hgs, jetKernelOneStepJetPairing, pow_add, mul_inv_rev]
      rw [mul_comm (((s : ℂ) ^ l.2.order)⁻¹)]
    have hsum : Summable (fun t : Pt => ‖gs.value (l, t) (m, 0)‖ *
        jetKernelOneStepLineWeight κ s t) := by
      simpa only [hpoint, norm_mul, ← mul_assoc] using
        (S.line_summable l m).mul_left ‖((s : ℂ) ^ (l.2.order + m.2.order))⁻¹‖
    have htotal : (∑' t : Pt, ‖gs.value (l, t) (m, 0)‖ * jetKernelOneStepLineWeight κ s t) ≤ c₁ / s := by
      simp_rw [hpoint]
      exact (jetKernelOneStep_rescaled_tree_line s c₁ S.scale_pos (l.2.order + m.2.order)
        (fun x => g.value (l, x) (m, 0)) (jetKernelOneStepLineWeight κ s) (S.line_bound l m)).2
    have hκ : 0 ≤ κ := S.kappa_nonneg
    have hle (t : Pt) : ‖gs.value (l, t) (m, 0)‖ ≤
        ‖gs.value (l, t) (m, 0)‖ * jetKernelOneStepLineWeight κ s t :=
      le_mul_of_one_le_right (norm_nonneg _) (by
        unfold jetKernelOneStepLineWeight
        exact Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _)))
    have h := hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hle
    exact ⟨h, (h.tsum_le_tsum hle hsum).trans htotal⟩
  have hh := item5_regularWickHistory_mass_le_of_absoluteRoot a h gs.value gs.translate
    (jetKernelOneStepRescaledVector s (fun l => l.1.2.order) S.left)
    (jetKernelOneStepRescaledVector s (fun l => l.1.2.order) S.right)
    (Real.sqrt (cΓ * s)) (c₁ / s) (Real.sqrt_nonneg _) (div_nonneg S.line_pos.le S.scale_pos.le)
    hg hU hV hline K' root pivot A hA hAs hK hroot
  dsimp only at hh
  have hrow (z : Fin (q + q + 0) → JetLeg × Pt) :
      ‖jetKernelOneStepInputProduct a K' z *
        renormalizedVertexBBFChannel a
          (jetKernelOneStepCovariance gs.value (fun i => z (Fin.castAdd 0 i))) h.1.val h.2.val‖ = row z := by
    simpa only [K', gs, row, jetWordOrder, Finset.sum_of_isEmpty, pow_zero, one_mul] using
      sourceRGFieldChannel_norm_eq_rescaled g S.scale_pos a h z K
  rw [show (Real.sqrt (cΓ * s)) ^ (2 * (q - r)) = (cΓ * s) ^ (q - r) by
    rw [pow_mul, Real.sq_sqrt (mul_nonneg S.gram_pos.le S.scale_pos.le)]] at hh
  simpa only [hrow, N] using hh

end TiltedIsing.Impl.RG.Packet3
