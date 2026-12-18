-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveGluing
import TiltedIsing.Impl.RG.JetKernelOneStepPositiveSum
import Mathlib.Tactic

/-! # Selected Wick rows with several prescribed source anchors -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- Given the positions of the pinned vertices, the parent displacements
of the remaining vertices determine the whole placement. -/
private theorem sourceMerger_unpinnedDisplacements_injective
    {V X : Type*} [AddCommGroup X] (G : SimpleGraph V) (hc : G.Connected)
    (root : V) (pins : Finset {v : V // v ≠ root}) (anchor : pins → X) :
    Function.Injective (fun (x : {x : V → X // x root = 0 ∧ ∀ i : pins, x i.val.val = anchor i})
      (i : {i : {v : V // v ≠ root} // i ∉ pins}) =>
        x.val i.val.val - x.val (renormalizedAnchorParent G hc root i.val)) := by
  intro x y he
  apply Subtype.ext
  funext v
  induction hdist : G.dist v root using Nat.strong_induction_on generalizing v with
  | h d ih =>
    by_cases hr : v = root
    · subst v
      exact x.property.1.trans y.property.1.symm
    let i : {v : V // v ≠ root} := ⟨v, hr⟩
    by_cases hm : i ∈ pins
    · exact (x.property.2 ⟨i, hm⟩).trans (y.property.2 ⟨i, hm⟩).symm
    have hp : G.dist (renormalizedAnchorParent G hc root i) root < d :=
      (renormalizedAnchorParent_decreases G hc root i).trans_eq hdist
    have hd := congrFun he ⟨i, hm⟩
    change x.val v - x.val (renormalizedAnchorParent G hc root i) =
      y.val v - y.val (renormalizedAnchorParent G hc root i) at hd
    rw [ih _ hp _ rfl] at hd
    exact sub_left_injective hd

/-- Each additional fixed child removes one displacement from the sum
of selected parent rows. The omitted rows use pointwise bounds and
the remaining rows use integrated bounds. The estimate is uniform in
all of the prescribed positions, including coincident ones
(the proof of Lemma 5.33 [`lem:source-shell-summability`] and GMT20 (6.132)). -/
theorem sourceMerger_pinnedAnchorRows_sum_le_of_rowBounds
    {V X : Type*} [Fintype V] [DecidableEq V] [AddCommGroup X]
    (G : SimpleGraph V) (hc : G.Connected)
    (root : V) (pins : Finset {v : V // v ≠ root}) (anchor : pins → X)
    (row : {v : V // v ≠ root} → X → ℝ) (P B : {v : V // v ≠ root} → ℝ)
    (h0 : ∀ i x, 0 ≤ row i x) (hP : ∀ i ∈ pins, ∀ x, row i x ≤ P i)
    (hS : ∀ i ∉ pins, Summable (row i))
    (hB : ∀ i ∉ pins, ∑' x, row i x ≤ B i) :
    let f (x : {x : V → X // x root = 0 ∧ ∀ i : pins, x i.val.val = anchor i}) :=
      ∏ i : {v : V // v ≠ root},
        row i (x.val i.val - x.val (renormalizedAnchorParent G hc root i))
    Summable f ∧ (∑' x, f x) ≤ (∏ i ∈ pins, P i) *
      ∏ i : {i : {v : V // v ≠ root} // i ∉ pins}, B i.val := by
  intro f
  let Xp := {x : V → X // x root = 0 ∧ ∀ i : pins, x i.val.val = anchor i}
  let I := {i : {v : V // v ≠ root} // i ∉ pins}
  let d (x : Xp) (i : I) := x.val i.val.val - x.val (renormalizedAnchorParent G hc root i.val)
  let P' := ∏ i ∈ pins, P i
  have hP' : 0 ≤ P' := Finset.prod_nonneg fun i hi => (h0 i 0).trans (hP i hi 0)
  have hdi : Function.Injective d :=
    sourceMerger_unpinnedDisplacements_injective G hc root pins anchor
  obtain ⟨ht, htb⟩ := jetKernelOneStep_fintype_product_rows
    (fun i : I => row i.val) (fun i => B i.val)
    (fun i => h0 i.val) (fun i => hS i.val i.property) (fun i => hB i.val i.property)
  let F (z : I → X) := P' * ∏ i, row i.val (z i)
  have hF : Summable F := ht.mul_left P'
  have hf (x : Xp) : 0 ≤ f x := Finset.prod_nonneg fun i _ => h0 i _
  have hle (x : Xp) : f x ≤ F (d x) := by
    let w (i : {v : V // v ≠ root}) :=
      row i (x.val i.val - x.val (renormalizedAnchorParent G hc root i))
    have hw : ∏ i : I, w i.val = ∏ i ∈ pinsᶜ, w i := by
      exact (Finset.prod_subtype pinsᶜ (fun _ => by simp) w).symm
    change ∏ i, w i ≤ P' * ∏ i : I, w i.val
    rw [hw, ← Finset.prod_mul_prod_compl pins w]
    exact mul_le_mul_of_nonneg_right
      (Finset.prod_le_prod₀ (fun i _ => h0 i _) (fun i hi => hP i hi _))
      (Finset.prod_nonneg fun i _ => h0 i _)
  have hsum := (hF.comp_injective hdi).of_nonneg_of_le hf hle
  refine ⟨hsum, ?_⟩
  calc
    _ ≤ ∑' z, F z := hsum.tsum_le_tsum_of_inj d hdi
      (fun z _ => mul_nonneg hP' (Finset.prod_nonneg fun i _ => h0 i.val _)) hle hF
    _ = P' * ∑' z : I → X, ∏ i, row i.val (z i) := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left htb hP'

/-- The pinned sum on the covariance product of an actual selected
Wick history. Each additional pin costs `Cpoint * s ^ 3`, and each
summed parent row costs `Cint * s`. The rows retain their selected
slots and line weights (the proof of Lemma 5.33 [`lem:source-shell-summability`] and GMT20 (6.132)). -/
theorem jetKernelOneStep_pinnedCovarianceProduct_sum_le_of_shellBounds
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (κ s Cint Cpoint : ℝ) (hs : 0 < s)
    (hL1 : ∀ l m : JetLeg,
      Summable (fun u => ‖g.value (l, u) (m, 0)‖ * jetKernelOneStepLineWeight κ s u) ∧
      (∑' u, ‖g.value (l, u) (m, 0)‖ * jetKernelOneStepLineWeight κ s u) ≤ Cint / s)
    (hLinf : ∀ l m : JetLeg × (ℤ × ℤ),
      ‖g.value l m‖ * jetKernelOneStepLineWeight κ s (l.2 - m.2) ≤ Cpoint * s)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
    (pins : Finset {v : Fin (r + 1) // v ≠ root}) (anchor : pins → ℤ × ℤ) :
    let f (x : {x : Fin (r + 1) → ℤ × ℤ // x root = 0 ∧ ∀ i : pins, x i.val.val = anchor i}) :=
      let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
        a root pivot).symm (y, ⟨x.val, x.property.1⟩)).val
      ‖contractionCovarianceProduct
        (jetKernelOneStepCovariance g.value (fun i => z (Fin.castAdd n i))) h.2.val‖ *
        jetKernelOneStepHistoryLineWeight a κ s h z
    Summable f ∧ (∑' x, f x) ≤ (∏ _ ∈ pins, Cpoint * s ^ 3) *
      ∏ _ : {i : {v : Fin (r + 1) // v ≠ root} // i ∉ pins}, Cint * s := by
  intro f
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.val.1)
    (fun e => e.val.2) h.1.val
  let hc := (wickSpanningTrees_isTree h.1.property).connected
  let row := jetKernelOneStepParentRow a g.value κ s root pivot h y
  have hB (i : {v : Fin (r + 1) // v ≠ root}) :
      Summable (row i) ∧ (∑' t, row i t) ≤ Cint * s := by
    have hrow := jetKernelOneStepParentRow_summable a g.value g.translate κ s (Cint / s)
      (fun l m => (hL1 l m).1) (fun l m => (hL1 l m).2) root pivot h y i
    exact ⟨hrow.1, hrow.2.trans_eq (by field_simp [hs.ne'])⟩
  have hp (i : {v : Fin (r + 1) // v ≠ root}) (t : ℤ × ℤ) : row i t ≤ Cpoint * s ^ 3 := by
    unfold row jetKernelOneStepParentRow
    calc
      _ ≤ s ^ 2 * (Cpoint * s) := mul_le_mul_of_nonneg_left (hLinf _ _) (sq_nonneg _)
      _ = _ := by ring
  have h0 (i : {v : Fin (r + 1) // v ≠ root}) (t : ℤ × ℤ) : 0 ≤ row i t := by
    unfold row jetKernelOneStepParentRow jetKernelOneStepLineWeight
    positivity
  have hf (x : {x : Fin (r + 1) → ℤ × ℤ // x root = 0 ∧ ∀ i : pins, x i.val.val = anchor i}) :
      f x = ∏ i, row i (x.val i.val - x.val (renormalizedAnchorParent G hc root i)) :=
    jetKernelOneStep_parent_rows_product a g.value g.translate κ s root pivot h y
      ⟨x.val, x.property.1⟩
  rw [funext hf]
  exact sourceMerger_pinnedAnchorRows_sum_le_of_rowBounds G hc root pins anchor row
    (fun _ => Cpoint * s ^ 3) (fun _ => Cint * s) h0 (fun i _ => hp i)
    (fun i _ => (hB i).1) (fun i _ => (hB i).2)

end TiltedIsing.Impl.RG

end
