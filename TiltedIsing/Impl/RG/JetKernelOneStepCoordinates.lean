-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepMajorant
public import TiltedIsing.Impl.RG.RenormalizedTreeFields
public import TiltedIsing.Impl.RG.JetKernelOneStepSpatial
import Mathlib.Tactic

/-!
# Exact coordinates for the positive spatial BBF sum

The proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. Every occurrence retains
its original input-word slot. The coordinate changes below separate
labels and relative child positions from the child anchors. They are
bijections even for repeated labels and coincident positions.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Complete occurrence configurations are exactly independent complete
input configurations in their original word order. -/
@[expose] noncomputable def jetKernelOneStepWordEquiv
    {s N : ℕ} (a : GaussianOccurrenceFamily (Fin s) N) (Y : Type*) :
    (Fin N → Y) ≃ ((i : Fin s) → Fin (a.words i).length → Y) where
  toFun y i j := y ((a.words i).get j)
  invFun y j := y (a.wordSlotsEquiv.symm j).1 (a.wordSlotsEquiv.symm j).2
  left_inv y := by
    funext j
    exact congrArg y (a.wordSlotsEquiv.apply_symm_apply j)
  right_inv y := by
    funext i j
    have h := a.wordSlotsEquiv.symm_apply_apply ⟨i, j⟩
    exact congrArg (fun p : Σ i, Fin (a.words i).length => y p.1 p.2) h

/-- Pinning a specified occurrence is preserved under word reindexing. -/
@[expose] noncomputable def jetKernelOneStepPinnedWordEquiv
    {L X : Type*} [Zero X] {s N : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) N)
    (root : Fin s) (pivot : (i : Fin s) → Fin (a.words i).length) :
    {y : Fin N → L × X // (y ((a.words root).get (pivot root))).2 = 0} ≃
      {y : (i : Fin s) → Fin (a.words i).length → L × X //
        (y root (pivot root)).2 = 0} where
  toFun y := ⟨jetKernelOneStepWordEquiv a (L × X) y.val, y.property⟩
  invFun y := ⟨(jetKernelOneStepWordEquiv a (L × X)).symm y.val, by
    have h := congrFun (congrFun
      ((jetKernelOneStepWordEquiv a (L × X)).apply_symm_apply y.val) root) (pivot root)
    exact (congrArg Prod.snd h).trans y.property⟩
  left_inv y := Subtype.ext ((jetKernelOneStepWordEquiv a (L × X)).symm_apply_apply y.val)
  right_inv y := Subtype.ext ((jetKernelOneStepWordEquiv a (L × X)).apply_symm_apply y.val)

/-- At every child choose an actual occurrence as its anchor. A pinned
complete configuration is uniquely a family of relative child configurations
and a pinned tuple of child anchors. Labels are unchanged. -/
@[expose] def jetKernelOneStepRelativeEquiv
    {L X : Type*} [AddCommGroup X] {s : ℕ} (f : Fin s → ℕ)
    (root : Fin s) (pivot : (i : Fin s) → Fin (f i)) :
    {y : (i : Fin s) → Fin (f i) → L × X // (y root (pivot root)).2 = 0} ≃
      (((i : Fin s) → {y : Fin (f i) → L × X // (y (pivot i)).2 = 0}) ×
        {x : Fin s → X // x root = 0}) where
  toFun y := (fun i => ⟨fun j => ((y.val i j).1,
      (y.val i j).2 - (y.val i (pivot i)).2), sub_self _⟩,
    ⟨fun i => (y.val i (pivot i)).2, y.property⟩)
  invFun y := ⟨fun i j => (((y.1 i).val j).1, ((y.1 i).val j).2 + y.2.val i), by
    change ((y.1 root).val (pivot root)).2 + y.2.val root = 0
    rw [(y.1 root).property, y.2.property, add_zero]⟩
  left_inv y := by
    apply Subtype.ext
    funext i j
    exact Prod.ext rfl (sub_add_cancel _ _)
  right_inv y := by
    apply Prod.ext
    · funext i
      apply Subtype.ext
      funext j
      refine Prod.ext (by rfl) ?_
      change ((y.1 i).val j).2 + y.2.val i -
        (((y.1 i).val (pivot i)).2 + y.2.val i) = ((y.1 i).val j).2
      rw [(y.1 i).property, zero_add, add_sub_cancel_right]
    · apply Subtype.ext
      funext i
      change ((y.1 i).val (pivot i)).2 + y.2.val i = y.2.val i
      rw [(y.1 i).property, zero_add]

/-- The combined bijection used in spatial tree summation. The pinned
occurrence belongs to `root`; every vertex anchor is an actual field slot. -/
@[expose] noncomputable def jetKernelOneStepSpatialEquiv
    {L X : Type*} [AddCommGroup X] {s N : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) N)
    (root : Fin s) (pivot : (i : Fin s) → Fin (a.words i).length) :=
  (jetKernelOneStepPinnedWordEquiv (L := L) (X := X) a root pivot).trans
    (jetKernelOneStepRelativeEquiv (L := L) (X := X) (fun i => (a.words i).length)
      root pivot)

/-- The external labels, pinned external positions and internal labelled
positions enumerate every complete pinned occurrence configuration once. -/
@[expose] def jetKernelOneStepExternalEquiv
    {L X : Type*} [Zero X] {q n : ℕ} (pin : Fin n) :
    ((Fin n → L) × {x : Fin n → X // x pin = 0} × (Fin (q + q) → L × X)) ≃
      {y : Fin (q + q + n) → L × X // (y (Fin.natAdd (q + q) pin)).2 = 0} where
  toFun y := ⟨jetKernelOneStepOccurrences y.2.2 y.1 y.2.1.val, by
    simpa only [jetKernelOneStepOccurrences, Fin.append_right] using y.2.1.property⟩
  invFun y := (fun i => (y.val (Fin.natAdd (q + q) i)).1,
    ⟨fun i => (y.val (Fin.natAdd (q + q) i)).2, y.property⟩,
    fun i => y.val (Fin.castAdd n i))
  left_inv y := by
    apply Prod.ext
    · funext i
      simp [jetKernelOneStepOccurrences]
    · apply Prod.ext
      · apply Subtype.ext
        funext i
        simp [jetKernelOneStepOccurrences]
      · funext i
        simp [jetKernelOneStepOccurrences]
  right_inv y := by
    apply Subtype.ext
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp [jetKernelOneStepOccurrences]
    · simp [jetKernelOneStepOccurrences]

/-- In relative coordinates the norm of the complete input product is
independent of all child anchors. Translation covariance with unit characters
supplies `hK` for the actual carrier. -/
theorem jetKernelOneStep_inputProduct_relative
    {L X : Type*} [AddCommGroup X] {s N : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) N)
    (root : Fin s) (pivot : (i : Fin s) → Fin (a.words i).length)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (hK : ∀ i α x t, ‖K i α (fun j => x j + t)‖ = ‖K i α x‖)
    (y : ((i : Fin s) → {y : Fin (a.words i).length → L × X //
      (y (pivot i)).2 = 0}) × {x : Fin s → X // x root = 0}) :
    ‖jetKernelOneStepInputProduct a K
      ((jetKernelOneStepSpatialEquiv (L := L) (X := X) a root pivot).symm y).val‖ =
      ∏ i, ‖K i (fun j => ((y.1 i).val j).1) (fun j => ((y.1 i).val j).2)‖ := by
  rw [jetKernelOneStepInputProduct, norm_prod]
  apply Finset.prod_congr rfl
  intro i _
  have h := congrFun (congrFun
    ((jetKernelOneStepWordEquiv a (L × X)).apply_symm_apply
      ((jetKernelOneStepRelativeEquiv (L := L) (X := X)
        (fun i => (a.words i).length) root pivot).symm y).val) i)
  change ‖K i
    (fun j => ((jetKernelOneStepWordEquiv a (L × X))
      ((jetKernelOneStepSpatialEquiv (L := L) (X := X) a root pivot).symm y).val i j).1)
    (fun j => ((jetKernelOneStepWordEquiv a (L × X))
      ((jetKernelOneStepSpatialEquiv (L := L) (X := X) a root pivot).symm y).val i j).2)‖ = _
  have he : (jetKernelOneStepWordEquiv a (L × X))
      ((jetKernelOneStepSpatialEquiv (L := L) (X := X) a root pivot).symm y).val =
      ((jetKernelOneStepRelativeEquiv (L := L) (X := X)
        (fun i => (a.words i).length) root pivot).symm y).val :=
    (jetKernelOneStepWordEquiv a (L × X)).apply_symm_apply _
  rw [he]
  exact hK i _ _ _

/-- `a` is the actual occurrence family and `root,pivot`
choose field anchors. `F` is any complete positive spatial integrand,
including the BBF tree-line and residual-Gram integrand. Its absolute
summability is equivalent in the two coordinate systems, and their sums
are equal. There is no multiplicity or volume factor. -/
theorem jetKernelOneStep_spatial_reindex
    {L X : Type*} [AddCommGroup X] {s N : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) N)
    (root : Fin s) (pivot : (i : Fin s) → Fin (a.words i).length)
    (F : {y : Fin N → L × X // (y ((a.words root).get (pivot root))).2 = 0} → ℝ) :
    let e := jetKernelOneStepSpatialEquiv (L := L) (X := X) a root pivot
    (Summable (fun y => F (e.symm y)) ↔ Summable F) ∧
      (∑' y, F (e.symm y)) = ∑' y, F y := by
  dsimp only
  exact ⟨(jetKernelOneStepSpatialEquiv (L := L) (X := X) a root pivot).symm.summable_iff,
    (jetKernelOneStepSpatialEquiv (L := L) (X := X) a root pivot).symm.tsum_eq F⟩

end TiltedIsing.Impl.RG
