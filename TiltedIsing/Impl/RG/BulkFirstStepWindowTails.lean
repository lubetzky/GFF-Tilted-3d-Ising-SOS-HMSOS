-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesEffectiveKernels
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Tactic

/-! # Absolute anchored tails under increasing input windows

Dominated convergence for the rooted labelled cumulants of the proof of Theorem 5.13 [`thm:bulk-first-step`]. The input footprint is independent of the external support:
the latter can extend outside the input window through convolution legs.
These are distinctly named analytic helpers, not the bulk source node.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators Topology ENNReal
namespace TiltedIsing.Impl.RG

/-- Restrict every input of a cumulant tuple to the physical window.
External convolution legs are not restricted to that window. -/
noncomputable def firstBulkRestrictedSummand {I X : Type*}
    (footprint : I → Finset X) (w : I → Finset FieldOccurrence → ℂ)
    (window : Finset X) (i : I) (S : Finset FieldOccurrence) : ℂ :=
  if footprint i ⊆ window then w i S else 0

/-- The actual complex connected series after restricting its inputs.
Its norm bound follows by domination before summation. -/
noncomputable def firstBulkRestrictedKernel {I X : Type*}
    (footprint : I → Finset X) (w : I → Finset FieldOccurrence → ℂ)
    (window : Finset X) : Finset FieldOccurrence → ℂ :=
  firstTreeEffectiveKernel (firstBulkRestrictedSummand footprint w window)

/-- Restricting inputs preserves the same positive anchored bound,
uniformly in the physical window. -/
theorem firstBulkRestrictedKernel_norm_le_of_absolute_bound {I X : Type*}
    (footprint : I → Finset X) (w : I → Finset FieldOccurrence → ℂ)
    (a c : {x : ℝ // 0 < x}) (δ : ℝ≥0∞)
    (habs : ∀ root : FieldOccurrence,
      (∑' i, ∑' S : Finset FieldOccurrence, if root ∈ S then ENNReal.ofReal
        (‖w i S‖*c.val^S.card*Real.exp (a.val*anchoredTreeLength S)) else 0) ≤ δ)
    (window : Finset X) :
    anchoredKernelNorm (firstBulkRestrictedKernel footprint w window) a c ≤ δ := by
  apply firstTreeEffectiveKernel_norm_le_of_absolute_bound _ a c δ
  intro root
  apply le_trans _ (habs root)
  apply ENNReal.tsum_le_tsum
  intro i
  apply ENNReal.tsum_le_tsum
  intro S
  by_cases hroot : root ∈ S
  · simp only [hroot,ite_true,firstBulkRestrictedSummand]
    split_ifs
    · exact le_rfl
    · simp
  · simp [hroot]

/-- The absolute anchored weight of a complex cumulant summand, using
the actual spatial and external-degree weights of eq. (5.5) [`eq:correct-rg-norm`]. -/
noncomputable def firstBulkAnchoredWeight {I : Type*}
    (w : I → Finset FieldOccurrence → ℂ) (a c : {x : ℝ // 0 < x})
    (root : FieldOccurrence) (z : I × Finset FieldOccurrence) : ℝ :=
  if root ∈ z.2 then
    ‖w z.1 z.2‖*c.val^z.2.card*Real.exp (a.val*anchoredTreeLength z.2) else 0

theorem firstBulkAnchoredWeight_nonneg {I : Type*}
    (w : I → Finset FieldOccurrence → ℂ) (a c : {x : ℝ // 0 < x})
    (root : FieldOccurrence) (z : I × Finset FieldOccurrence) :
    0 ≤ firstBulkAnchoredWeight w a c root z := by
  have hc := c.property
  unfold firstBulkAnchoredWeight
  split_ifs <;> positivity

/-- The existing finite extended-nonnegative anchored bound gives a
genuinely summable real majorant on pairs (input tuple, output support). -/
theorem firstBulkAnchoredWeight_summable_of_bound {I : Type*}
    (w : I → Finset FieldOccurrence → ℂ) (a c : {x : ℝ // 0 < x})
    (root : FieldOccurrence) (δ : ℝ≥0∞) (hδ : δ ≠ ∞)
    (hbound : (∑' i, ∑' S : Finset FieldOccurrence, if root ∈ S then
      ENNReal.ofReal (‖w i S‖*c.val^S.card*Real.exp (a.val*anchoredTreeLength S)) else 0) ≤ δ) :
    Summable (firstBulkAnchoredWeight w a c root) := by
  have he : (∑' z : I × Finset FieldOccurrence,
      ENNReal.ofReal (firstBulkAnchoredWeight w a c root z)) =
      ∑' i, ∑' S : Finset FieldOccurrence, if root ∈ S then
        ENNReal.ofReal (‖w i S‖*c.val^S.card*Real.exp (a.val*anchoredTreeLength S)) else 0 := by
    rw [ENNReal.tsum_prod']
    apply tsum_congr
    intro i
    apply tsum_congr
    intro S
    by_cases h : root ∈ S <;> simp [firstBulkAnchoredWeight,h]
  have hfinite : (∑' z : I × Finset FieldOccurrence,
      ENNReal.ofReal (firstBulkAnchoredWeight w a c root z)) ≠ ∞ := by
    rw [he]
    exact ne_top_of_le_ne_top hδ hbound
  simpa only [ENNReal.toReal_ofReal (firstBulkAnchoredWeight_nonneg w a c root _)] using
    ENNReal.summable_toReal hfinite

/-- Absolute omitted cumulants anchored at a fixed output location.
The finite footprint records every input of the tuple (the proof of Theorem 5.13 [`thm:bulk-first-step`]). -/
noncomputable def firstBulkWindowTail {I X : Type*}
    (footprint : I → Finset X) (w : I → Finset FieldOccurrence → ℂ)
    (a c : {x : ℝ // 0 < x}) (root : FieldOccurrence) (window : Finset X) : ℝ :=
  ∑' z : I × Finset FieldOccurrence,
    if footprint z.1 ⊆ window then 0 else firstBulkAnchoredWeight w a c root z

/-- Every input-window tail is summable with the same anchored majorant. -/
theorem firstBulkWindowTail_summable {I X : Type*}
    (footprint : I → Finset X) (w : I → Finset FieldOccurrence → ℂ)
    (a c : {x : ℝ // 0 < x}) (root : FieldOccurrence)
    (hs : Summable (firstBulkAnchoredWeight w a c root)) (window : Finset X) :
    Summable (fun z : I × Finset FieldOccurrence =>
      if footprint z.1 ⊆ window then 0 else firstBulkAnchoredWeight w a c root z) := by
  apply hs.of_nonneg_of_le
  · intro z
    split_ifs
    · exact le_rfl
    · exact firstBulkAnchoredWeight_nonneg w a c root z
  · intro z
    split_ifs
    · exact firstBulkAnchoredWeight_nonneg w a c root z
    · exact le_rfl

/-- Dominated convergence removes input windows in the absolute rooted
sum. The root stays fixed; no supremum over roots escaping with the
window is asserted (the proof of Theorem 5.13 [`thm:bulk-first-step`]). -/
theorem firstBulkWindowTail_tendsto_zero_of_summable {I X : Type*}
    (footprint : I → Finset X) (w : I → Finset FieldOccurrence → ℂ)
    (a c : {x : ℝ // 0 < x}) (root : FieldOccurrence)
    (hs : Summable (firstBulkAnchoredWeight w a c root)) :
    Tendsto (firstBulkWindowTail footprint w a c root) atTop (nhds 0) := by
  have hpoint (z : I × Finset FieldOccurrence) :
      Tendsto (fun window : Finset X => if footprint z.1 ⊆ window then 0
        else firstBulkAnchoredWeight w a c root z) atTop (nhds (0 : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_finset_atTop_subset (footprint z.1)] with window hwindow
    simp [hwindow]
  have hdom : ∀ᶠ window : Finset X in atTop,
      ∀ z : I × Finset FieldOccurrence,
      ‖if footprint z.1 ⊆ window then (0 : ℝ) else firstBulkAnchoredWeight w a c root z‖ ≤
        firstBulkAnchoredWeight w a c root z := by
    apply Eventually.of_forall
    intro window z
    split_ifs
    · simpa using firstBulkAnchoredWeight_nonneg w a c root z
    · rw [Real.norm_eq_abs,abs_of_nonneg (firstBulkAnchoredWeight_nonneg w a c root z)]
  change Tendsto (fun window : Finset X => ∑' z : I × Finset FieldOccurrence,
    if footprint z.1 ⊆ window then 0 else firstBulkAnchoredWeight w a c root z) atTop (nhds 0)
  simpa only [tsum_zero] using
    tendsto_tsum_of_dominated_convergence hs hpoint hdom

/-- Absolute summability on input tuples and weighted outputs gives
convergence in the full output `l¹` norm after input-window restriction.
Apply this to the spatially weighted coefficients at one fixed root;
pointwise coefficient convergence alone would not suffice for the proof of Theorem 5.13 [`thm:bulk-first-step`]. -/
theorem firstBulkWindowKernel_l1_tendsto_of_summable
    {I X Y V : Type*} [NormedAddCommGroup V] [CompleteSpace V]
    (footprint : I → Finset X) (v : I → Y → V)
    (hs : Summable (fun z : I × Y => ‖v z.1 z.2‖)) :
    Tendsto (fun window : Finset X => ∑' y : Y,
      ‖(∑' i : I, if footprint i ⊆ window then v i y else 0) - ∑' i : I, v i y‖)
      atTop (nhds 0) := by
  have hper (y : Y) : Summable (fun i : I => ‖v i y‖) := hs.prod_symm.prod_factor y
  have houter : Summable (fun y : Y => ∑' i : I, ‖v i y‖) := hs.prod_symm.prod
  have hpoint (y : Y) : Tendsto (fun window : Finset X =>
      ‖(∑' i : I, if footprint i ⊆ window then v i y else 0) - ∑' i : I, v i y‖)
      atTop (nhds (0 : ℝ)) := by
    have hlim : Tendsto (fun window : Finset X =>
        ∑' i : I, if footprint i ⊆ window then v i y else 0)
        atTop (nhds (∑' i : I, v i y)) := by
      apply tendsto_tsum_of_dominated_convergence (hper y)
      · intro i
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_finset_atTop_subset (footprint i)] with window hwindow
        simp [hwindow]
      · apply Eventually.of_forall
        intro window i
        split_ifs
        · exact le_rfl
        · simpa using norm_nonneg (v i y)
    have hconst : Tendsto (fun _ : Finset X => ∑' i : I, v i y) atTop
        (nhds (∑' i : I, v i y)) := tendsto_const_nhds
    simpa using (hlim.sub hconst).norm
  have hbound (window : Finset X) (y : Y) :
      ‖(∑' i : I, if footprint i ⊆ window then v i y else 0) - ∑' i : I, v i y‖ ≤
        2*(∑' i : I, ‖v i y‖) := by
    have hi : ‖∑' i : I, if footprint i ⊆ window then v i y else 0‖ ≤
        ∑' i : I, ‖v i y‖ := by
      apply tsum_of_norm_bounded (hper y).hasSum
      intro i
      split_ifs
      · exact le_rfl
      · simpa using norm_nonneg (v i y)
    have hg := norm_tsum_le_tsum_norm (hper y)
    exact (norm_sub_le _ _).trans (by linarith)
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence (houter.mul_left 2)
    hpoint (Eventually.of_forall fun window y => by
      simpa only [norm_norm] using hbound window y)

/-- A finite anchored absolute cumulant bound gives convergence of the
actual summed kernels in the weighted anchored norm at a fixed root.
The only restriction is on the finite footprint of every input tuple. -/
theorem firstBulkRestrictedKernel_anchored_tendsto_of_absolute_bound {I X : Type*}
    (footprint : I → Finset X) (w : I → Finset FieldOccurrence → ℂ)
    (a c : {x : ℝ // 0 < x}) (root : FieldOccurrence) (δ : ℝ≥0∞) (hδ : δ ≠ ∞)
    (hbound : (∑' i, ∑' S : Finset FieldOccurrence, if root ∈ S then ENNReal.ofReal
      (‖w i S‖*c.val^S.card*Real.exp (a.val*anchoredTreeLength S)) else 0) ≤ δ) :
    Tendsto (fun window : Finset X => ∑' S : Finset FieldOccurrence,
      if root ∈ S then ‖firstBulkRestrictedKernel footprint w window S - firstTreeEffectiveKernel w S‖ *
        c.val^S.card*Real.exp (a.val*anchoredTreeLength S) else 0) atTop (nhds 0) := by
  let q := fun S : Finset FieldOccurrence => c.val^S.card*Real.exp (a.val*anchoredTreeLength S)
  have hq (S : Finset FieldOccurrence) : 0 < q S := by
    have hc := c.property
    dsimp [q]
    positivity
  let v := fun i S => if root ∈ S then (q S : ℂ)*w i S else 0
  have heq : (fun z : I × Finset FieldOccurrence => ‖v z.1 z.2‖) =
      firstBulkAnchoredWeight w a c root := by
    funext z
    by_cases h : root ∈ z.2
    · simp only [v,h,ite_true,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (hq z.2),firstBulkAnchoredWeight]
      dsimp [q]
      ring
    · simp [v,firstBulkAnchoredWeight,h]
  have hs : Summable (fun z : I × Finset FieldOccurrence => ‖v z.1 z.2‖) := by
    rw [heq]
    exact firstBulkAnchoredWeight_summable_of_bound w a c root δ hδ hbound
  have hlim := firstBulkWindowKernel_l1_tendsto_of_summable footprint v hs
  convert hlim using 1
  funext window
  apply tsum_congr
  intro S
  by_cases h : root ∈ S
  · have hr : (∑' i : I, if footprint i ⊆ window then v i S else 0) =
        (q S : ℂ)*firstBulkRestrictedKernel footprint w window S := by
      simp only [v,h,ite_true]
      change (∑' i : I, if footprint i ⊆ window then (q S : ℂ)*w i S else 0) =
        (q S : ℂ)*(∑' i : I, if footprint i ⊆ window then w i S else 0)
      rw [← tsum_mul_left]
      apply tsum_congr
      intro i
      split_ifs <;> simp
    have hg : (∑' i : I, v i S) = (q S : ℂ)*firstTreeEffectiveKernel w S := by
      simp only [v,h,ite_true,tsum_mul_left,firstTreeEffectiveKernel]
    rw [hr,hg,← mul_sub,norm_mul]
    simp only [h,ite_true,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hq S)]
    dsimp [q]
    ring
  · simp [v,h]

end TiltedIsing.Impl.RG
