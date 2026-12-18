-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneSelectedTree
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneSelectedLineMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTreeLength
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFieldChannel
import all TiltedIsing.Impl.RG.CoefficientRgSourceMergerChannel
import Mathlib.Tactic

/-! # Reserved absolute mass for one compatible plane correction history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge
open scoped ENNReal BigOperators

private theorem correctionLine_lengthReserve_le (x : Pt) {κ s c : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) :
    Real.exp (c * Real.sqrt (s * firstIntegrationLatticeLength x)) *
      jetKernelOneStepLineWeight κ s x ≤ jetKernelOneStepLineWeight (κ + 2*c) s x := by
  have hd : firstIntegrationLatticeLength x ≤ 2 * ‖rgIntegerDisplacement x‖ :=
    (momentumNorm_le_sqrt_two_mul_productNorm (rgIntegerDisplacement x)).trans
      (mul_le_mul_of_nonneg_right (by norm_num : Real.sqrt 2 ≤ 2) (norm_nonneg _))
  have hx : 0 ≤ s * ‖rgIntegerDisplacement x‖ := by positivity
  have he : Real.sqrt (s * firstIntegrationLatticeLength x) ≤
      2 * Real.sqrt (s * ‖rgIntegerDisplacement x‖) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ s * (2 * ‖rgIntegerDisplacement x‖) := mul_le_mul_of_nonneg_left hd hs
      _ = 2 * (s * ‖rgIntegerDisplacement x‖) := by ring
      _ ≤ (2 * Real.sqrt (s * ‖rgIntegerDisplacement x‖))^2 := by
        nlinarith only [Real.sq_sqrt hx, hx]
  unfold jetKernelOneStepLineWeight
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left he hc]

/-- The outgoing diameter and the Euclidean selected length reserve
are paid by the child diameters and the selected lines of this history.
The residual Gram factor uses the original rescaled covariance. -/
private theorem correctionHistory_weight_le
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c Ci Cg Cp : ℝ}
    (G : SourceMergerRowBounds g (κ + 2*c) s Ci Cg Cp) (hκ : 0 ≤ κ) (hc : 0 ≤ c)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) (root : Fin (r+1))
    (z : Fin (q+q+n) → JetLeg × Pt) :
    let C := jetKernelOneStepCovariance g.value (fun i => z (Fin.castAdd n i))
    let d (b w : Fin q) := firstIntegrationLatticeLength
      ((z (Fin.castAdd n (Fin.castAdd q b))).2 - (z (Fin.castAdd n (Fin.natAdd q w))).2)
    let b k := z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val k)))
    let w k := z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val k)))
    Real.exp (c * Real.sqrt (s * vacuumPlanarContractionLength d h.2.val)) *
      jetPositionWeight κ s (fun i => (z (sourceRetainedBlock q n i)).2) *
      ‖renormalizedVertexBBFChannel a C h.1.val h.2.val‖ ≤
      (Cg * s)^(q-h.1.val.toList.length) *
        (∏ i, jetPositionWeight κ s (fun j => (z ((a.words i).get j)).2)) *
        ∏ k, ‖g.value (b k) (w k)‖ * jetKernelOneStepLineWeight (κ + 2*c) s ((b k).2 - (w k).2) := by
  intro C d b w
  let F := jetPositionWeight κ s (fun i => (z (sourceRetainedBlock q n i)).2)
  let W := ∏ i, jetPositionWeight κ s (fun j => (z ((a.words i).get j)).2)
  let L (k : Fin h.1.val.toList.length) := jetKernelOneStepLineWeight κ s ((b k).2 - (w k).2)
  let R := Real.exp (c * Real.sqrt (s * vacuumPlanarContractionLength d h.2.val))
  let gram := (Cg * s)^(q-h.1.val.toList.length)
  let Cw : Matrix (Fin q) (Fin q) ℂ := fun i j => (Real.exp (c * Real.sqrt (s * d i j)) : ℂ)*C i j
  have hF : F ≤ W * ∏ k, L k :=
    jetKernelOneStep_weight_history a h root (Prod.snd ∘ z) κ s hκ G.scale_pos.le
  have hG : ‖renormalizedVertexBBFChannel a C h.1.val h.2.val‖ ≤
      ‖contractionCovarianceProduct C h.2.val‖ * gram := sourceMerger_bbfChannel_norm_le G a h z
  have hR : R * ‖contractionCovarianceProduct C h.2.val‖ ≤ ‖contractionCovarianceProduct Cw h.2.val‖ :=
    vacuumPlanar_contractionLength_weight_le_weightedProduct C d h.2.val
      (fun _ _ => momentumNorm_nonneg _) hc G.scale_pos.le
  have hG₀ : 0 ≤ gram := pow_nonneg (mul_nonneg G.gram_pos.le G.scale_pos.le) _
  have hW₀ : 0 ≤ W := Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
  have hL₀ : 0 ≤ ∏ k, L k := Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
  change R * F * _ ≤ gram * W * _
  calc
    _ ≤ R * (W * ∏ k, L k) * (‖contractionCovarianceProduct C h.2.val‖ * gram) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hF (Real.exp_nonneg _)) hG (norm_nonneg _)
        (mul_nonneg (Real.exp_nonneg _) (mul_nonneg hW₀ hL₀))
    _ = (gram * W) * ((R * ‖contractionCovarianceProduct C h.2.val‖) * ∏ k, L k) := by ring
    _ ≤ (gram * W) * (‖contractionCovarianceProduct Cw h.2.val‖ * ∏ k, L k) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR hL₀) (mul_nonneg hG₀ hW₀)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hG₀ hW₀)
      rw [jetKernelOneStep_history_row_product]
      apply Finset.prod_le_prod₀ (fun k _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
      intro k _
      simp only [Cw, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      change Real.exp (c * Real.sqrt (s * firstIntegrationLatticeLength ((b k).2 - (w k).2))) *
        ‖g.value (b k) (w k)‖ * L k ≤
          ‖g.value (b k) (w k)‖ * jetKernelOneStepLineWeight (κ+2*c) s ((b k).2 - (w k).2)
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (correctionLine_lengthReserve_le _ G.scale_pos.le hc) (norm_nonneg _)
        |>.trans_eq (mul_comm _ _)

/-- Integrate a fixed original BBF correction history, with an outgoing
raw pin and all other labelled positions free. The child factor can be
used for the sum of individual absolute histories at a literal query,
with its lower length reserve included. The Gram and line costs keep
their shell powers. -/
theorem uvPlaneCorrectionHistory_reservedMass_le_of_pinnedChildren
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {κ s c Ci Cg Cp : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) (κ + 2*c) s Ci Cg Cp)
    (hκ : 0 ≤ κ) (hc : 0 ≤ c)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) (pin : Fin n) (site : Pt)
    (K : (i : Fin (r+1)) → (Fin (a.words i).length → JetLeg × Pt) → ℂ)
    (N : Fin (r+1) → ℝ≥0∞) :
    let child (i : Fin (r+1)) (v : Fin (a.words i).length → JetLeg × Pt) :=
      ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ v) *
        jetPositionWeight κ s (Prod.snd ∘ v)) * ‖K i v‖ₑ
    (∀ i j t, (∑' v : {v : Fin (a.words i).length → JetLeg × Pt // (v j).2 = t},
      child i v.val) ≤ N i) →
    (∑' z : {z : Fin (q+q+n) → JetLeg × Pt // (z (sourceRetainedBlock q n pin)).2 = site},
      let C := jetKernelOneStepCovariance g.value (fun i => z.val (Fin.castAdd n i))
      let d (b w : Fin q) :=
        firstIntegrationLatticeLength ((z.val (Fin.castAdd n (Fin.castAdd q b))).2 -
          (z.val (Fin.castAdd n (Fin.natAdd q w))).2)
      ENNReal.ofReal (Real.exp (c * Real.sqrt (s * vacuumPlanarContractionLength d h.2.val)) *
        jetPositionWeight κ s (fun i => (z.val (sourceRetainedBlock q n i)).2) *
        s ^ jetWordOrder (fun i => (z.val (sourceRetainedBlock q n i)).1)) *
        ‖renormalizedVertexBBFChannel a C h.1.val h.2.val‖ₑ *
        ∏ i, ‖K i (z.val ∘ (a.words i).get)‖ₑ) ≤
      ENNReal.ofReal ((Cg*s)^(q-h.1.val.toList.length)) *
        ((Fintype.card JetLeg : ℝ≥0∞) * ENNReal.ofReal (Ci/s))^r * ∏ i, N i := by
  intro child hChild
  let g' := sourceRGRescaledPairing g s
  let gram := (Cg*s)^(q-h.1.val.toList.length)
  let l := uvPlaneSelectedLine g' (κ+2*c) s
  let M := (Fintype.card JetLeg : ℝ≥0∞) * ENNReal.ofReal (Ci/s)
  let B (z : Fin (q+q+n) → JetLeg × Pt) :=
    (∏ i, child i (z ∘ (a.words i).get)) *
      ∏ k : Fin h.1.val.toList.length,
        l (z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val k))))
          (z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val k))))
  have hB := uvPlaneSelectedTree_pinnedMass_le_of_childMasses a h pin site child
    l M N (uvPlaneSelectedLine_sum_le_of_shellBounds G) hChild
  refine le_trans (ENNReal.tsum_le_tsum (g := fun z =>
    ENNReal.ofReal gram * B z.val) (fun z => ?_)) ?_
  · let y := z.val
    let C (P : JetKernelOneStepPairingData p) := jetKernelOneStepCovariance P.value
      (fun i => y (Fin.castAdd n i))
    let H (P : JetKernelOneStepPairingData p) :=
      renormalizedVertexBBFChannel a (C P) h.1.val h.2.val
    let u (i : Fin (r+1)) := y ∘ (a.words i).get
    let T (i : Fin (r+1)) := s ^ jetWordOrder (Prod.fst ∘ u i)
    let W (i : Fin (r+1)) := jetPositionWeight κ s (Prod.snd ∘ u i)
    let Out := s ^ jetWordOrder (fun i => (y (sourceRetainedBlock q n i)).1)
    let d (b w : Fin q) := firstIntegrationLatticeLength
      ((y (Fin.castAdd n (Fin.castAdd q b))).2 - (y (Fin.castAdd n (Fin.natAdd q w))).2)
    let R := Real.exp (c * Real.sqrt (s * vacuumPlanarContractionLength d h.2.val))
    let F := jetPositionWeight κ s (fun i => (y (sourceRetainedBlock q n i)).2)
    have ht (i : Fin (r+1)) : 0 ≤ T i := pow_nonneg G.scale_pos.le _
    have hf : 0 ≤ R * F := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
    have hOut : 0 ≤ Out := pow_nonneg G.scale_pos.le _
    have hTransfer :
        (∏ i, T i * ‖K i (u i)‖) * ‖H g'‖ =
          Out * ((∏ i, ‖K i (u i)‖) * ‖H g‖) := by
      have ht' := sourceRGFieldChannel_norm_eq_rescaled g G.scale_pos a h y
        (fun i α x => K i (fun j => (α j,x j)))
      simpa only [H, C, g', T, Out, u, Function.comp_def, Prod.eta,
        norm_mul, norm_prod, norm_pow, Complex.norm_real, Real.norm_of_nonneg G.scale_pos.le,
        jetKernelOneStepInputProduct] using ht'
    have hWeight := correctionHistory_weight_le G hκ hc a h (a.owner (sourceRetainedBlock q n pin)) y
    change ENNReal.ofReal (R * F * Out) * ‖H g‖ₑ * (∏ i, ‖K i (u i)‖ₑ) ≤
      ENNReal.ofReal gram * B y
    have hLeft : (R * F * Out) * ‖H g‖ * (∏ i, ‖K i (u i)‖) =
        (R * F * ‖H g'‖) * ∏ i, T i * ‖K i (u i)‖ := by
      calc
        _ = (R * F) * (Out * ((∏ i, ‖K i (u i)‖) * ‖H g‖)) := by ring
        _ = _ := by rw [← hTransfer]; ring
    let b k := y (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val k)))
    let w k := y (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val k)))
    let L (k : Fin h.1.val.toList.length) :=
      ‖g'.value (b k) (w k)‖ * jetKernelOneStepLineWeight (κ+2*c) s ((b k).2 - (w k).2)
    let V (i : Fin (r+1)) := T i * ‖K i (u i)‖
    have hV (i : Fin (r+1)) : 0 ≤ V i := mul_nonneg (ht i) (norm_nonneg _)
    have hL (k : Fin h.1.val.toList.length) : 0 ≤ L k :=
      mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    have hW (i : Fin (r+1)) : 0 ≤ W i := Real.exp_nonneg _
    have hg : 0 ≤ gram := pow_nonneg (mul_nonneg G.gram_pos.le G.scale_pos.le) _
    have hDom : (R * F * Out) * ‖H g‖ * (∏ i, ‖K i (u i)‖) ≤
        gram * ((∏ i, W i * V i) * ∏ k, L k) := by
      rw [hLeft, show (∏ i, W i * V i) = (∏ i, W i) * (∏ i, V i) from Finset.prod_mul_distrib]
      calc
        _ ≤ (gram * (∏ i, W i) * ∏ k, L k) * ∏ i, V i :=
          mul_le_mul_of_nonneg_right hWeight (Finset.prod_nonneg fun i _ => hV i)
        _ = _ := by ring
    have hToChild (i : Fin (r+1)) :
        ENNReal.ofReal (W i * V i) = child i (u i) := by
      change ENNReal.ofReal (W i * (T i * ‖K i (u i)‖)) =
        ENNReal.ofReal (T i * W i) * ‖K i (u i)‖ₑ
      rw [mul_left_comm, ← mul_assoc, ENNReal.ofReal_mul (mul_nonneg (ht i) (hW i)), ofReal_norm]
    have hProd : ENNReal.ofReal (∏ i, W i * V i) = ∏ i, child i (u i) := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg (hW i) (hV i))]
      exact Finset.prod_congr rfl fun i _ => hToChild i
    have h := ENNReal.ofReal_le_ofReal hDom
    rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hf hOut) (norm_nonneg _)),
      ENNReal.ofReal_mul (mul_nonneg hf hOut), ofReal_norm,
      ENNReal.ofReal_prod_of_nonneg (fun (i : Fin (r+1)) _ => norm_nonneg (K i (u i))),
      ENNReal.ofReal_mul hg, ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ =>
        mul_nonneg (hW i) (hV i)), hProd,
      ENNReal.ofReal_prod_of_nonneg (fun k _ => hL k)] at h
    simpa only [B, u, L, l, b, w, uvPlaneSelectedLine, ofReal_norm] using h
  · rw [ENNReal.tsum_mul_left, mul_assoc]
    exact mul_le_mul' le_rfl hB

end TiltedIsing.Impl.RG.Packet3
