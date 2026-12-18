-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickPairing

import TiltedIsing.Impl.RG.FirstTreesCumulant
import Mathlib.Tactic

/-! # Residual Gram mass of the averaged Wick row -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators InnerProductSpace

/-- After the independent signed site sums, each displaced residual
slot costs one momentum-radius factor. The selected-line product
stays available for the weighted position sums. The estimate includes
the full interpolation integral and applies to the empty tree-line
product of a unary contraction. -/
theorem wickHistory_sineDisplacements_mass_le_of_shellControl
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ R : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (hS : S.HasDisplacementBound R) (hR : 0 ≤ R)
    {r q n : ℕ} (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (a b : Fin q → Option (Fin 2)) (l m : Fin q → JetLeg × Pt) :
    letI := S.normedGroup
    letI := S.innerSpace
    let U (i : Fin q) (x : Pt) := S.left ((l i).1, x)
    let V (j : Fin q) (y : Pt) := S.right ((m j).1, y)
    let C (u v : Fin q → Bool) : Matrix (Fin q) (Fin q) ℂ :=
      fun i j => ⟪U i (sineWickSite (a i) (l i).2 (u i)),
        V j (sineWickSite (b j) (m j).2 (v j))⟫_ℂ
    let L (i : Fin q) := (a i).elim (S.left (l i)) (fun e => sineCentral e (U i) (l i).2)
    let M (j : Fin q) := (b j).elim (S.right (m j)) (fun e => sineCentral e (V j) (m j).2)
    let E : Matrix (Fin q) (Fin q) ℂ := fun i j => ⟪L i, M j⟫_ℂ
    let f i := (a i).elim 1 (fun _ => R) * s ^ (l i).1.2.order
    let g j := (b j).elim 1 (fun _ => R) * s ^ (m j).1.2.order
    ‖∑ u : Fin q → Bool, ∑ v : Fin q → Bool,
      ((∏ i, (sineWickWeight (a i) (u i) : ℂ)) * (∏ j, (sineWickWeight (b j) (v j) : ℂ))) *
        renormalizedVertexBBFChannel d (C u v) h.1.val h.2.val‖ ≤
      ‖contractionCovarianceProduct E h.2.val‖ * ((cΓ * s) ^ (q - r) *
        ((∏ i, f (contractionResidualBlack h.2.val i)) *
         (∏ j, g (contractionResidualWhite h.2.val j)))) := by
  letI shellNormedGroup := S.normedGroup
  letI shellInnerSpace := S.innerSpace
  intro U V C L M E f g'
  have he :
      (∑ u : Fin q → Bool, ∑ v : Fin q → Bool,
        ((∏ i, (sineWickWeight (a i) (u i) : ℂ)) * (∏ j, (sineWickWeight (b j) (v j) : ℂ))) *
          renormalizedVertexBBFChannel d (C u v) h.1.val h.2.val) =
        renormalizedVertexBBFChannel d E h.1.val h.2.val :=
    wickHistory_sum_sineDisplacements d h a b (fun i => (l i).2) (fun j => (m j).2) U V
  rw [he]
  have hlen := (renormalizedVertexBBF_residual_degree h.1.property h.2.val).1
  have hvec (F : JetLeg × Pt → S.gramSpace)
      (hf : ∀ z, ‖F z‖ ≤ Real.sqrt (cΓ * s) * s ^ z.1.2.order)
      (hd : ∀ j x y, ‖F (j, x) - F (j, y)‖ ≤
        R * ‖jetShellSite x - jetShellSite y‖ * ‖F (j, y)‖)
      (z : JetLeg × Pt) (axis : Option (Fin 2)) :
      ‖axis.elim (F z) (fun e => sineCentral e (fun x => F (z.1, x)) z.2)‖ ≤
        Real.sqrt (cΓ * s) * (axis.elim 1 (fun _ => R) * s ^ z.1.2.order) := by
    cases axis with
    | none => simpa only [Option.elim_none, one_mul] using hf z
    | some e =>
      simpa only [Option.elim_some, mul_left_comm] using
        (norm_sineCentral_le_of_displacement (fun x => F (z.1, x)) e z.2 (hd z.1)).trans
          (mul_le_mul_of_nonneg_left (hf z) hR)
  have hweight : firstTreeResidualGramWeight L M h.2.val ≤
      (cΓ * s) ^ (q - r) *
        ((∏ i, f (contractionResidualBlack h.2.val i)) *
         (∏ j, g' (contractionResidualWhite h.2.val j))) := by
    unfold firstTreeResidualGramWeight
    calc
      _ ≤ (∏ i, Real.sqrt (cΓ * s) * f (contractionResidualBlack h.2.val i)) *
          (∏ j, Real.sqrt (cΓ * s) * g' (contractionResidualWhite h.2.val j)) := by
        apply mul_le_mul
        · exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hvec S.left S.left_bound hS.1 _ _)
        · exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hvec S.right S.right_bound hS.2 _ _)
        · exact Finset.prod_nonneg (fun _ _ => norm_nonneg _)
        · exact Finset.prod_nonneg
            (fun i _ => (norm_nonneg _).trans (hvec S.left S.left_bound hS.1 (l _) (a _)))
      _ = _ := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have he' : Real.sqrt (cΓ * s) ^ (q - h.1.val.toList.length) *
            Real.sqrt (cΓ * s) ^ (q - h.1.val.toList.length) = (cΓ * s) ^ (q - r) := by
          rw [hlen, ← mul_pow, ← sq, Real.sq_sqrt (mul_nonneg S.gram_pos.le S.scale_pos.le)]
        rw [← he']
        ac_rfl
  obtain ⟨σ, hσ⟩ := d.wickSign_is_unit_sign
  unfold renormalizedVertexBBFChannel
  rw [norm_mul, norm_mul, norm_mul, norm_mul, hσ, firstTree_unitSign_norm, firstTree_unitSign_norm,
    one_mul, one_mul]
  change _ * renormalizedExternalExtractionCost n ≤ _
  rw [renormalizedExternalExtractionCost_eq_one, mul_one]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (firstTreeResidualIntegral_le _ _ _ L M h.2.val).trans hweight

end TiltedIsing.Impl.RG.Packet3
