-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedOrdinaryLines

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickLineBirthMass
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickAverage

/-! # The complete inherited Wick channel summed over the rooted child anchors -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- At fixed relative child configurations, integrate every selected line of
the complete signed channel by varying the field pivots away from the root.
The residual bound uses the ordinary Gram space of the inherited pairing.
Each contracted leg occurs once in the resulting product of jet and
displacement factors. -/
theorem item5_rootedCenteredChannel_sum_le_of_shell
    {D : KernelChart} (j : ℕ) (g : JetKernelOneStepPairingData D.p)
    {κ c₁ cΓ M : ℝ} (hκ : 0 ≤ κ) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl j g (κ * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : ChannelIx a) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot)
    (α β : Fin q → Option (Fin 2)) (l m : Fin q → JetLeg)
    (haxes : D.loc = .sine ∧ 0 < j ∨ (∀ i, α i = none) ∧ (∀ i, β i = none)) :
    let s := infraredScale D.shell j
    let P := {x : Fin (r + 1) → Pt // x root = 0}
    let z (x : P) := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm
      (y, x)).val
    let B (x : P) (i : Fin q) := (l i, (z x (Fin.castAdd n (Fin.castAdd q i))).2)
    let W (x : P) (i : Fin q) := (m i, (z x (Fin.castAdd n (Fin.natAdd q i))).2)
    let C (x : P) : Matrix (Fin q) (Fin q) ℂ := fun i k =>
      sineWickCovariance g.value (α i) (β k) (B x i) (W x k)
    let weight (x : P) := ∏ i, Real.exp (κ * conditionalRGScaledEdgeLength s
      (wickLineSites h.2.val (Prod.snd ∘ z x) i).1 (wickLineSites h.2.val (Prod.snd ∘ z x) i).2)
    let row (x : P) := ‖renormalizedVertexBBFChannel a (C x) h.1.val h.2.val‖ * weight x
    Summable row ∧ (∑' x, row x) ≤
      (cΓ * s) ^ (q - r) * (c₁ / s) ^ r *
        ((∏ i, item5CenteredLegCost (M * s) s (α i) (l i)) *
          ∏ i, item5CenteredLegCost (M * s) s (β i) (m i)) := by
  intro s P z B W C weight row
  let k := h.1.val.toList.length
  let bi := jetKernelOneStepHistoryBlackEmbedding h.2.val
  let wi := jetKernelOneStepHistoryWhiteEmbedding h.2.val
  let f i := item5CenteredLegCost (M * s) s (α i) (l i)
  let f' i := item5CenteredLegCost (M * s) s (β i) (m i)
  let R := (cΓ * s) ^ (q - k) *
    ((∏ i, f (contractionResidualBlack h.2.val i)) *
      ∏ i, f' (contractionResidualWhite h.2.val i))
  let U (x : P) := ‖∏ i : Fin k, C x (bi i) (wi i)‖ * weight x
  have hU : Summable U ∧ (∑' x, U x) ≤ ∏ i : Fin k, (c₁ / s) * f (bi i) * f' (wi i) :=
    item5_rootedOrdinaryLines_sum_le_of_shell j g hκ hg a h root pivot y α β l m haxes
  have hw (x : P) : 0 ≤ weight x := Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
  have hs : 0 ≤ s := (div_pos D.shell.dStar.property (by positivity)).le
  have hcost (ax : Option (Fin 2)) (leg : JetLeg) : 0 ≤ item5CenteredLegCost (M * s) s ax leg := by
    cases ax <;> simp only [item5CenteredLegCost, Option.elim_none, Option.elim_some] <;> positivity
  have hR : 0 ≤ R := mul_nonneg (pow_nonneg (mul_nonneg hΓ hs) _)
    (mul_nonneg (Finset.prod_nonneg fun _ _ => hcost _ _)
      (Finset.prod_nonneg fun _ _ => hcost _ _))
  have hpoint (x : P) : row x ≤ U x * R := by
    obtain ⟨t, -, hdet⟩ := wickResidualIntegral_norm_le_at_cube_point h.1.val
      h.1.property a.blackVertex a.whiteVertex (C x) h.2.val
    have hgram : ‖(wickResidualMatrix h.1.val a.blackVertex a.whiteVertex (C x) t h.2.val).det‖ ≤ R :=
      item5_centeredResidual_det_le_of_shell j hg hΓ a h t α β (B x) (W x) haxes
    obtain ⟨ε, hε⟩ := a.wickSign_is_unit_sign
    unfold row
    simp only [renormalizedVertexBBFChannel, norm_mul, hε, firstTree_unitSign_norm, one_mul]
    change ((‖contractionCovarianceProduct (C x) h.2.val‖ *
      ‖∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex (C x) t h.2.val).det‖) *
      renormalizedExternalExtractionCost n) * weight x ≤ _
    rw [renormalizedExternalExtractionCost_eq_one, mul_one,
      jetKernelOneStep_history_covariance_prod]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hdet.trans hgram)
      (norm_nonneg _)) (hw x)).trans_eq (mul_right_comm _ _ _)
  have hsum : Summable row :=
    (hU.1.mul_right R).of_nonneg_of_le (fun x => mul_nonneg (norm_nonneg _) (hw x)) hpoint
  refine ⟨hsum, ?_⟩
  have hcount := renormalizedVertexBBF_residual_degree h.1.property h.2.val
  calc
    _ ≤ (∑' x, U x * R) := hsum.tsum_le_tsum hpoint (hU.1.mul_right R)
    _ = (∑' x, U x) * R := tsum_mul_right
    _ ≤ (∏ i : Fin k, (c₁ / s) * f (bi i) * f' (wi i)) * R :=
      mul_le_mul_of_nonneg_right hU.2 hR
    _ = _ := by
      have hp := wickHistory_slotFactor_product h.2.val (contractionHistory_le h.2.val) f f'
      rw [show (∏ i : Fin k, (c₁ / s) * f (bi i) * f' (wi i)) =
          (c₁ / s) ^ k * (∏ i : Fin k, f (bi i) * f' (wi i)) by
        simp only [mul_assoc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]]
      unfold R
      calc
        _ = ((cΓ * s) ^ (q - k) * (c₁ / s) ^ k) *
            ((∏ i : Fin k, f (bi i) * f' (wi i)) *
              ((∏ i, f (contractionResidualBlack h.2.val i)) *
                ∏ i, f' (contractionResidualWhite h.2.val i))) := by ac_rfl
        _ = _ := by
          have hk : k = r := hcount.1
          rw [hp, hk]

end TiltedIsing.Impl.RG.Packet3
