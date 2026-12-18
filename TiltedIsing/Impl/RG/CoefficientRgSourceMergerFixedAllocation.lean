-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgBulkSourceCarrier
public import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveGluing
public import TiltedIsing.Impl.RG.SelectedPatchMatrix
import TiltedIsing.Impl.RG.CoefficientRgSourceMergerPinnedRows
import Mathlib.Tactic

/-! # Fixed physical source coordinates at a merger -/

public section

namespace TiltedIsing.Impl.RG

/-- At fixed child-relative source offsets, the absolute fermion pivots
are determined in each marked child. Referencing them to the root
pivot reindexes the labelled source fibre without a translation sum
(the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
@[expose] def sourceMerger_fixedAllocationEquiv
    {V X : Type*} [AddCommGroup X] {m : ℕ}
    (root : V) (owner : Fin m → V) (e offset : Fin m → X)
    (rootMark : Fin m) (hr : owner rootMark = root) :
    {x : V → X // ∀ j, offset j + x (owner j) = e j} ≃
      {x : V → X // x root = 0 ∧
        ∀ j, x (owner j) = e j - offset j - (e rootMark - offset rootMark)} where
  toFun x := ⟨fun i => x.val i - (e rootMark - offset rootMark), by
    have hx (j : Fin m) : x.val (owner j) = e j - offset j :=
      (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (x.property j)))
    refine ⟨?_, fun j => congrArg (· - (e rootMark - offset rootMark)) (hx j)⟩
    change x.val root - (e rootMark - offset rootMark) = 0
    rw [← hr, hx, sub_self]⟩
  invFun x := ⟨fun i => x.val i + (e rootMark - offset rootMark), fun j => by
    change offset j + (x.val (owner j) + (e rootMark - offset rootMark)) = e j
    rw [x.property.2 j, sub_add_cancel]
    exact add_sub_cancel _ _⟩
  left_inv x := Subtype.ext (funext fun i => sub_add_cancel _ _)
  right_inv x := Subtype.ext (funext fun i => add_sub_cancel_right _ _)

/-- The actual line product on the fibre of a fixed physical source
tuple, with the source sites put in the ordered kernel's Fourier
coordinates. Each extra marked child has a chosen source occurrence in the
allocation. All source equations, including the other occurrences in
the same child, remain imposed on the fibre. The only summation here is
over the compatible fermion pivots, with the relative child profiles held
fixed (the proof of Lemma 5.33 [`lem:source-shell-summability`] and GMT20 (6.132)). -/
theorem jetKernelOneStep_fixedSourceRows_sum_le_of_shellBounds
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r q n m : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (κ s Cint Cpoint : ℝ) (hs : 0 < s)
    (hL1 : ∀ l b : JetLeg,
      Summable (fun u => ‖g.value (l, u) (b, 0)‖ * jetKernelOneStepLineWeight κ s u) ∧
      (∑' u, ‖g.value (l, u) (b, 0)‖ * jetKernelOneStepLineWeight κ s u) ≤ Cint / s)
    (hLinf : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖g.value l b‖ * jetKernelOneStepLineWeight κ s (l.2 - b.2) ≤ Cpoint * s)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
    (owner : Fin m → Fin (r + 1)) (e : Fin m → CoefficientRgEdge) (offset : Fin m → ℤ × ℤ)
    (rootMark : Fin m) (hr : owner rootMark = root)
    (pins : Finset {v : Fin (r + 1) // v ≠ root})
    (mark : pins → Fin m) (hm : ∀ i, owner (mark i) = i.val.val) :
    let f (x : {x : Fin (r + 1) → ℤ × ℤ //
        ∀ j, offset j + x (owner j) = selectedPatchFourierCoord (e j).1}) :=
      let z (i : Fin (q + q + n)) := ((jetKernelOneStepRelativeOccurrence a pivot y i).1,
        (jetKernelOneStepRelativeOccurrence a pivot y i).2 + x.val (a.owner i))
      ‖contractionCovarianceProduct
        (jetKernelOneStepCovariance g.value (fun i => z (Fin.castAdd n i))) h.2.val‖ *
        jetKernelOneStepHistoryLineWeight a κ s h z
    Summable f ∧ (∑' x, f x) ≤ (∏ _ ∈ pins, Cpoint * s ^ 3) *
      ∏ _ : {i : {v : Fin (r + 1) // v ≠ root} // i ∉ pins}, Cint * s := by
  classical
  intro f
  let site (j : Fin m) : ℤ × ℤ := selectedPatchFourierCoord (e j).1
  let t := site rootMark - offset rootMark
  let E := sourceMerger_fixedAllocationEquiv root owner site offset rootMark hr
  let X := {x : Fin (r + 1) → ℤ × ℤ // ∀ j, offset j + x (owner j) = site j}
  let Y := {x : Fin (r + 1) → ℤ × ℤ // x root = 0 ∧
    ∀ j, x (owner j) = site j - offset j - t}
  let anchor (i : pins) := site (mark i) - offset (mark i) - t
  let Z := {z : Fin (r + 1) → ℤ × ℤ // z root = 0 ∧ ∀ i : pins, z i.val.val = anchor i}
  let toPins (x : Y) : Z := ⟨x.val, x.property.1, fun i => by
    rw [← hm i]
    exact x.property.2 (mark i)⟩
  let F (z : Z) :=
    let w := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
      a root pivot).symm (y, ⟨z.val, z.property.1⟩)).val
    ‖contractionCovarianceProduct
      (jetKernelOneStepCovariance g.value (fun i => w (Fin.castAdd n i))) h.2.val‖ *
      jetKernelOneStepHistoryLineWeight a κ s h w
  have hF := jetKernelOneStep_pinnedCovarianceProduct_sum_le_of_shellBounds
    g a κ s Cint Cpoint hs hL1 hLinf root pivot h y pins anchor
  change Summable F ∧ (∑' z, F z) ≤ _ at hF
  have hi : Function.Injective (fun x : X => toPins (E x)) := by
    intro x x' he
    apply E.injective
    apply Subtype.ext
    exact congrArg (fun z : Z => z.val) he
  have he (x : X) : f x = F (toPins (E x)) := by
    let z (i : Fin (q + q + n)) := ((jetKernelOneStepRelativeOccurrence a pivot y i).1,
      (jetKernelOneStepRelativeOccurrence a pivot y i).2 + x.val (a.owner i))
    let z₀ := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
      a root pivot).symm (y, ⟨(E x).val, (E x).property.1⟩)).val
    have hz (i : Fin (q + q + n)) :
        z i = ((z₀ i).1, (z₀ i).2 + t) := by
      rw [show z₀ i = ((jetKernelOneStepRelativeOccurrence a pivot y i).1,
          (jetKernelOneStepRelativeOccurrence a pivot y i).2 + (E x).val (a.owner i)) from
        jetKernelOneStepSpatialEquiv_symm_occurrence a root pivot y _ i]
      let l := (jetKernelOneStepRelativeOccurrence a pivot y i).1
      let u := (jetKernelOneStepRelativeOccurrence a pivot y i).2
      change (l, u + x.val (a.owner i)) = (l, (u + (x.val (a.owner i) - t)) + t)
      simp only [add_assoc, sub_add_cancel]
    have hg : jetKernelOneStepCovariance g.value (fun i => z (Fin.castAdd n i)) =
        jetKernelOneStepCovariance g.value (fun i => z₀ (Fin.castAdd n i)) := by
      funext l b
      simp only [jetKernelOneStepCovariance, hz]
      exact g.translate t _ _
    have hw : jetKernelOneStepHistoryLineWeight a κ s h z =
        jetKernelOneStepHistoryLineWeight a κ s h z₀ := by
      unfold jetKernelOneStepHistoryLineWeight
      congr 1
      apply Finset.prod_congr rfl
      intro k _
      rw [hz, hz]
      simp only [add_sub_add_right_eq_sub]
    change ‖contractionCovarianceProduct
      (jetKernelOneStepCovariance g.value (fun i => z (Fin.castAdd n i))) h.2.val‖ *
      jetKernelOneStepHistoryLineWeight a κ s h z = _
    rw [hg, hw]
  have hf : f = fun x : X => F (toPins (E x)) := funext he
  rw [hf]
  have hsum := hF.1.comp_injective hi
  refine ⟨hsum, (hsum.tsum_le_tsum_of_inj _ hi (fun z _ => ?_) (fun _ => le_rfl) hF.1).trans hF.2⟩
  unfold F jetKernelOneStepHistoryLineWeight jetKernelOneStepLineWeight
  positivity

end TiltedIsing.Impl.RG
