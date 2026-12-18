-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthLineShell
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickLineEquiv

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthLineShell
import TiltedIsing.Impl.RG.JetKernelOneStepPositiveSum

/-! # Ordinary line product on the rooted complete Wick label -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- Integrate the complete signed covariance on every selected tree line.
The reindexing uses the black-minus-white displacement in the original
line order. The Euclidean weight includes the joined cover and the current
segment charge at their combined rate. -/
theorem item5_rootedOrdinaryLines_sum_le_of_shell
    {D : KernelChart} (j : ℕ) (g : JetKernelOneStepPairingData D.p)
    {κ c₁ cΓ M : ℝ} (hκ : 0 ≤ κ)
    (hg : D.item5ShellControl j g (κ * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot)
    (α β : Fin q → Option (Fin 2)) (l m : Fin q → JetLeg)
    (haxes : D.loc = .sine ∧ 0 < j ∨ (∀ i, α i = none) ∧ (∀ i, β i = none)) :
    let k := h.1.val.toList.length
    let s := infraredScale D.shell j
    let P := {x : Fin (r + 1) → Pt // x root = 0}
    let z (x : P) := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm (y, x)).val
    let bi := jetKernelOneStepHistoryBlackEmbedding h.2.val
    let wi := jetKernelOneStepHistoryWhiteEmbedding h.2.val
    let B (x : P) (i : Fin q) := (l i, (z x (Fin.castAdd n (Fin.castAdd q i))).2)
    let W (x : P) (i : Fin q) := (m i, (z x (Fin.castAdd n (Fin.natAdd q i))).2)
    let row (x : P) := ‖∏ i : Fin k, sineWickCovariance g.value (α (bi i)) (β (wi i))
      (B x (bi i)) (W x (wi i))‖ *
      ∏ i : Fin k, Real.exp (κ * conditionalRGScaledEdgeLength s (B x (bi i)).2 (W x (wi i)).2)
    Summable row ∧ (∑' x, row x) ≤ ∏ i : Fin k, (c₁ / s) *
      item5CenteredLegCost (M * s) s (α (bi i)) (l (bi i)) *
      item5CenteredLegCost (M * s) s (β (wi i)) (m (wi i)) := by
  intro k s P z bi wi B W row
  let V := {i : Fin (r + 1) // i ≠ root}
  let key : V ≃ Fin k := jetKernelOneStepParentLineIndex h.1.val h.1.property root
  let A : (Fin k → Pt) ≃ P :=
    (Equiv.arrowCongr key.symm (Equiv.refl Pt)).trans (wickSineRestrictRootZeroEquiv root).symm
  let E : (Fin k → Pt) ≃ P := A.trans (wickSineLineAnchorsEquiv a h root pivot y)
  let rate := κ * Real.sqrt (Real.sqrt 2)
  let line (i : Fin k) (t : Pt) :=
    ‖sineWickCovariance g.value (α (bi i)) (β (wi i)) (l (bi i), t) (m (wi i), 0)‖ *
      jetKernelOneStepLineWeight rate s t
  let C (i : Fin k) := (c₁ / s) *
    item5CenteredLegCost (M * s) s (α (bi i)) (l (bi i)) *
    item5CenteredLegCost (M * s) s (β (wi i)) (m (wi i))
  have hline i : Summable (line i) ∧ (∑' t, line i t) ≤ C i := by
    have hax : D.loc = .sine ∧ 0 < j ∨ α (bi i) = none ∧ β (wi i) = none :=
      haxes.imp_right fun h => ⟨h.1 _, h.2 _⟩
    simpa only [line, C, add_zero, zero_add, sub_zero] using
      (centeredLine_rows_of_shell j g hg (l (bi i)) (m (wi i))
        (α (bi i)) (β (wi i)) 0 0 hax).1
  have hpos i t : 0 ≤ line i t := mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  have hprod := jetKernelOneStep_fintype_product_rows line C hpos
    (fun i => (hline i).1) (fun i => (hline i).2)
  have hdisp (f : Fin k → Pt) (i : Fin k) :
      (B (E f) (bi i)).2 - (W (E f) (wi i)).2 = f i := by
    let v := key.symm i
    have hv : key v = i := key.apply_symm_apply i
    have hx : (A f).val v.val = f i := by
      calc
        _ = (wickSineRestrictRootZeroEquiv root (A f)) v := rfl
        _ = f (key v) := by
          change ((wickSineRestrictRootZeroEquiv root)
            ((wickSineRestrictRootZeroEquiv root).symm (fun v => f (key v)))) v = _
          rw [Equiv.apply_symm_apply]
        _ = _ := congrArg f hv
    have hd := wickSineLineAnchors_displacement a h root pivot y (A f).val v
    dsimp only at hd
    rw [← wickSineLineAnchorsEquiv_apply] at hd
    change (B (E f) (bi (key v))).2 - (W (E f) (wi (key v))).2 = (A f).val v.val at hd
    simpa only [hv, hx] using hd
  have hpoint (f : Fin k → Pt) : row (E f) ≤ ∏ i, line i (f i) := by
    simp only [row, norm_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀
    · exact fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    · intro i _
      let u := B (E f) (bi i)
      let v := W (E f) (wi i)
      have hl := sineWickCovariance_translate g.value g.translate (α (bi i)) (β (wi i)) v.2
        (l (bi i), f i) (m (wi i), 0)
      have hu : f i + v.2 = u.2 := (eq_sub_iff_add_eq.mp (hdisp f i).symm)
      simp only [hu, zero_add] at hl
      change ‖sineWickCovariance g.value (α (bi i)) (β (wi i)) u v‖ *
        Real.exp (κ * conditionalRGScaledEdgeLength s u.2 v.2) ≤ line i (f i)
      change sineWickCovariance g.value (α (bi i)) (β (wi i)) u v = _ at hl
      rw [hl]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
      have hv : u.2 - v.2 = f i := hdisp f i
      rw [← hv]
      exact sourceWickEdgeWeight_le_lineWeight κ s hκ hs.le u.2 v.2
  have hr (x : P) : 0 ≤ row x :=
    mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)
  have hsum : Summable (fun f => row (E f)) := hprod.1.of_nonneg_of_le (fun f => hr (E f)) hpoint
  refine ⟨E.summable_iff.mp hsum, ?_⟩
  rw [← E.tsum_eq row]
  exact (hsum.tsum_le_tsum hpoint hprod.1).trans hprod.2

end TiltedIsing.Impl.RG.Packet3
