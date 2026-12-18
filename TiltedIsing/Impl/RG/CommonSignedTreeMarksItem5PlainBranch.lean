-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SelectedChild
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ResidualMinor

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialWeight
import Mathlib.Tactic

/-! # Pointwise factors at a plain signed child replacement -/

public section

open scoped BigOperators InnerProductSpace

namespace TiltedIsing.Impl.RG.Packet3

/-- The ordinary primitive line bound gives a pointwise factor at
each retained line of the actual Wick history. -/
theorem item5_plainLine_norm_mul_weight_le
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ s c₁ cΓ τ : ℝ} (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (hτ : 0 ≤ τ) (hκ : τ * Real.sqrt (Real.sqrt 2) ≤ κ) (l m : JetLeg) (x y : Pt) :
    ‖g.value (l, x) (m, y)‖ * Real.exp (τ * conditionalRGScaledEdgeLength s x y) ≤
      (c₁ / s) * s ^ l.2.order * s ^ m.2.order := by
  have hterm := (S.line_summable l m).le_tsum (x - y)
    (fun (t : Pt) _ => mul_nonneg (norm_nonneg (g.value (l, t) (m, 0)))
      (Real.exp_nonneg _))
  have hg := g.translate y (l, x - y) (m, 0)
  simp only [sub_add_cancel, zero_add] at hg
  have hw := sourceWickEdgeWeight_le_lineWeight τ s hτ S.scale_pos.le x y
  have hmono : jetKernelOneStepLineWeight (τ * Real.sqrt (Real.sqrt 2)) s (x - y) ≤
      jetKernelOneStepLineWeight κ s (x - y) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ (Real.sqrt_nonneg _))
  rw [hg]
  refine (mul_le_mul_of_nonneg_left (hw.trans hmono) (norm_nonneg _)).trans
    (hterm.trans ((S.line_bound l m).trans_eq ?_))
  rw [pow_add]
  ring

/-- The plain residual minor keeps exactly the surviving jet factors,
including for a singular matrix. -/
theorem item5_plainResidual_det_le
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ s c₁ cΓ : ℝ} (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (u : h.1.val → ℝ) (l m : Fin q → JetLeg × Pt) :
    ‖(wickResidualMatrix h.1.val a.blackVertex a.whiteVertex
      (fun i j => g.value (l i) (m j)) u h.2.val).det‖ ≤
      (cΓ * s) ^ (q - h.1.val.toList.length) *
        ((∏ i, s ^ (l (contractionResidualBlack h.2.val i)).1.2.order) *
          ∏ j, s ^ (m (contractionResidualWhite h.2.val j)).1.2.order) := by
  letI shellNormedGroup := S.normedGroup
  letI shellInnerSpace := S.innerSpace
  let B i := Real.sqrt (cΓ * s) * s ^ (l i).1.2.order
  let C j := Real.sqrt (cΓ * s) * s ^ (m j).1.2.order
  have hb := item5_wickResidualConvex_minor_bound h.1.val a.blackVertex a.whiteVertex u h.2.val
    (S.left ∘ l) (S.right ∘ m) (S.left ∘ l) (S.right ∘ m) B C
    (fun i => S.left_bound (l i)) (fun i => S.left_bound (l i))
    (fun j => S.right_bound (m j)) (fun j => S.right_bound (m j))
    0 ⟨le_rfl, zero_le_one⟩ (fun i : Fin (q - h.1.val.toList.length) => i) (fun j => j)
  simp only [Function.comp_apply, ← S.gram, sub_self, smul_zero, add_zero] at hb
  refine hb.trans_eq ?_
  simp only [B, C, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [show (cΓ * s) ^ (q - h.1.val.toList.length) =
      (Real.sqrt (cΓ * s)) ^ (q - h.1.val.toList.length) *
      (Real.sqrt (cΓ * s)) ^ (q - h.1.val.toList.length) by
    rw [← mul_pow, Real.mul_self_sqrt (mul_nonneg S.gram_pos.le S.scale_pos.le)]]
  ring

/-- At one complete plain Wick label the selected child replacement
has one quarter-power factor for each path. Primitive shell control
pays the line and residual factors. The recursive child bounds in
hc carry the unspent reserve, also when the two paths coincide. -/
theorem item5_signedPlainBranch_child_le_of_child_bounds
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {ω s c₁ cΓ κ τ : ℝ} (S : JetKernelTreeShellControl g ω s c₁ cΓ)
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hω : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ ω)
    {r q n m : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : ChannelIx a) (u : h.1.val → ℝ) (z : Fin (q + q + n) → JetLeg × Pt)
    (y : Fin (m + 1) → Pt) (owner : Fin (m + 1) → Fin (r + 1))
    (j : ℕ) (T : Fin (r + 1) → OccurrenceTree)
    (i k : Fin (r + 1)) (f : Located (T i)) (g' : Located (T k))
    (hT : (vertexShape h.1.val h.2.val j T).ScalesOrdered)
    (K K' : Fin (r + 1) → ℂ) (A : Fin (r + 1) → ℝ)
    (hc : ∀ l, ‖item5ChildMarkFactors K K' i l‖ *
      Real.exp ((κ + τ) * wickSpatialLength (item5ChildSites a s (Prod.snd ∘ z) y owner l)) ≤
        A l * item5BranchPathWeight (7 / 8) j T i k f g' l) :
    let l (b : Fin q) := z (Fin.castAdd n (Fin.castAdd q b))
    let m' (b : Fin q) := z (Fin.castAdd n (Fin.natAdd q b))
    let L (b : Fin q) := s ^ (l b).1.2.order
    let R (b : Fin q) := s ^ (m' b).1.2.order
    let C : Matrix (Fin q) (Fin q) ℂ := fun b d => g.value (l b) (m' d)
    let P := wickSpatialSites s (Fin.append (fun b => (z (Fin.natAdd (q + q) b)).2) y)
    let v := (vertexShape h.1.val h.2.val j T).meetingScale (.descend i f) (.descend k g')
    ∀ x ∈ P, ∀ x' ∈ P,
      ‖item5WickChildChange a h u C K K' i‖ *
        (Real.exp (κ * wickSpatialLength P) * Real.exp (τ * Real.sqrt (dist x x'))) ≤
      (memory (1 / 4) j f.scale * memory (1 / 4) j g'.scale) *
        (memory (5 / 8) v f.scale * memory (5 / 8) v g'.scale * memory (3 / 8) j v) *
        (((cΓ * s) ^ (q - h.1.val.toList.length) *
          ((∏ b, L (contractionResidualBlack h.2.val b)) *
            ∏ d, R (contractionResidualWhite h.2.val d))) *
          (∏ b, A b) * ∏ d : Fin h.1.val.toList.length,
            (c₁ / s) * L (jetKernelOneStepHistoryBlackEmbedding h.2.val d) *
              R (jetKernelOneStepHistoryWhiteEmbedding h.2.val d)) := by
  intro l m' L R C P v x hx x' hx'
  let black := jetKernelOneStepHistoryBlackEmbedding h.2.val
  let white := jetKernelOneStepHistoryWhiteEmbedding h.2.val
  let line d := C (black d) (white d)
  let R₀ := (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex C u h.2.val).det
  have hline (d : Fin h.1.val.toList.length) :
      ‖line d‖ * Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
        (wickLineSites h.2.val (Prod.snd ∘ z) d).1
        (wickLineSites h.2.val (Prod.snd ∘ z) d).2) ≤
      (c₁ / s) * L (black d) * R (white d) :=
    item5_plainLine_norm_mul_weight_le S (add_nonneg hκ hτ) hω
      (l (black d)).1 (m' (white d)).1 (l (black d)).2 (m' (white d)).2
  rw [item5WickChildChange, jetKernelOneStep_history_covariance_prod]
  exact item5_jointCover_weightedChildMark_le_of_factors a h s κ τ S.scale_pos hκ hτ
    (Prod.snd ∘ z) y owner j T i k f g' hT K K' A line R₀ _ _
    (item5_plainResidual_det_le S a h u l m') hc hline x hx x' hx'

end TiltedIsing.Impl.RG.Packet3
