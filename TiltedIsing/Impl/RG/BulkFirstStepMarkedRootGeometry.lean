-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepMarkedInputCombined
public import TiltedIsing.Impl.RG.BulkFirstStepMarkedOutputCombined
public import TiltedIsing.Impl.RG.FirstTreesCommonRootSeries
import Mathlib.Tactic

/-! # Input-source roots in the original spatial tree series

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. The root profile is the indicator of the actual
physical occurrence, so its total mass is at most one.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Lozenge

/-- Physical occurrence at a reflected honeycomb vertex. -/
def firstBulkReflectedOccurrence (x : HexVertex) : FieldOccurrence :=
  (if x.2 then 0 else 1,x.1)

/-- Reflection changes the coordinate but retains the original color. -/
theorem firstBulkReflectedOccurrence_reflect (x : HexVertex) :
    firstBulkReflectedOccurrence (firstTreePatchVertexEquiv x) = firstTreePlanarOccurrence x := rfl

/-- Distinct reflected physical vertices are distinct field occurrences. -/
theorem firstBulkReflectedOccurrence_injective : Function.Injective firstBulkReflectedOccurrence := by
  rintro ⟨x,b⟩ ⟨y,c⟩ h
  have hxy := congrArg Prod.snd h
  have hbc := congrArg Prod.fst h
  cases b <;> cases c <;> simp_all [firstBulkReflectedOccurrence]

/-- The input-root leg used when the anchor is a source endpoint. -/
noncomputable def firstBulkInputRootLeg (root : FieldOccurrence) (x : HexVertex) : ℝ≥0∞ :=
  if firstBulkReflectedOccurrence x = root then 1 else 0

/-- Source rooting pays at most one physical site, independently of volume. -/
theorem firstBulkInputRootLeg_tsum_le (root : FieldOccurrence) :
    (∑' x, firstBulkInputRootLeg root x) ≤ 1 := by
  by_cases h : ∃ x, firstBulkReflectedOccurrence x = root
  · obtain ⟨x,hx⟩ := h
    rw [tsum_eq_single x]
    · simp [firstBulkInputRootLeg,hx]
    · intro y hy
      have hn : firstBulkReflectedOccurrence y ≠ root := fun he =>
        hy (firstBulkReflectedOccurrence_injective (he.trans hx.symm))
      simp [firstBulkInputRootLeg,hn]
  · simp only [not_exists] at h
    simp [firstBulkInputRootLeg,h]

/-- All original locations of a tuple, before any contraction. -/
noncomputable def firstBulkTupleLocations {r : ℕ}
    (p : Fin r → FirstSourceCombinedInput) : Finset FieldOccurrence :=
  Finset.univ.biUnion (fun v =>
    (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (p v))).image firstTreePlanarOccurrence)

/-- A root in the original tuple can be charged to an original input
support, retaining all labels and allowing repeated inputs. -/
theorem firstBulkTupleLocations_root_le {r : ℕ}
    (p : Fin r → FirstSourceCombinedInput) (root : FieldOccurrence) :
    (if root ∈ firstBulkTupleLocations p then (1 : ℝ≥0∞) else 0) ≤
      ∑ v, ∑ y ∈ (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (p v))).image
        firstTreePatchVertexEquiv, firstBulkInputRootLeg root y := by
  split_ifs with h
  · obtain ⟨v,_,hv⟩ := Finset.mem_biUnion.mp h
    obtain ⟨x,hx,hroot⟩ := Finset.mem_image.mp hv
    have hy : firstTreePatchVertexEquiv x ∈
        (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (p v))).image
          firstTreePatchVertexEquiv := Finset.mem_image.mpr ⟨x,hx,rfl⟩
    have hleg : firstBulkInputRootLeg root (firstTreePatchVertexEquiv x) = 1 := by
      simp [firstBulkInputRootLeg,firstBulkReflectedOccurrence_reflect,hroot]
    rw [← hleg]
    apply (Finset.single_le_sum (fun _ _ => bot_le) hy).trans
    exact Finset.single_le_sum (f := fun v => ∑ y ∈
      (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (p v))).image
        firstTreePatchVertexEquiv, firstBulkInputRootLeg root y)
      (fun _ _ => bot_le) (Finset.mem_univ v)
  · exact bot_le

/-- The input-source root is bounded by the same rooted pattern series
as the external root, with profile mass at most one. -/
theorem firstBulkInputRootSeries_bound {P : Type*}
    (input : P → FirstSourceCombinedInput) (activity : P → ℝ≥0∞)
    (k : HexVertex → HexVertex → ℝ≥0∞) (hk : ∀ x y, k x y = k y x)
    (root : FieldOccurrence) (δ : ℝ≥0∞)
    (hrooted : ∀ x, firstTreePatternSeries
      (fun p => (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input p))).image
        firstTreePatchVertexEquiv) activity k x ≤ δ) :
    (∑' r : ℕ, (∑' p : Fin (r+1) → P,
      firstTreePatternTupleWeight
        (fun p => (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input p))).image
          firstTreePatchVertexEquiv) activity k p *
        (if root ∈ firstBulkTupleLocations (input ∘ p) then 1 else 0)) /
          ((r+1).factorial : ℝ≥0∞)) ≤ δ := by
  apply le_trans (ENNReal.tsum_le_tsum (fun r =>
    ENNReal.div_le_div_right (ENNReal.tsum_le_tsum (fun p =>
      mul_le_mul_of_nonneg_left (firstBulkTupleLocations_root_le (input ∘ p) root) bot_le)) _))
  apply (firstTreePatternMarkedSeries_bound _ activity k hk (firstBulkInputRootLeg root) δ hrooted).trans
  exact (mul_le_mul_of_nonneg_left (firstBulkInputRootLeg_tsum_le root) bot_le).trans_eq (mul_one δ)

end TiltedIsing.Impl.RG
