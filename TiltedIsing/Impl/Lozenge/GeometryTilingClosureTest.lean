-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryTilingClosureLocality

/-!
# Intrinsic closure tests in a common finite pattern

Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]: the positive-area closure of an open core is contained
in P exactly when the core is contained in its covered geometric region.
Consequently that containment test and the resulting closure do not
use the surrounding reference tiling.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open MeasureTheory Set
noncomputable section
attribute [local instance] Classical.propDecidable

theorem volume_lozengeRegion_inter_eq_zero (e f : HexVertex × HexVertex)
    (h : e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2) :
    volume (lozengeRegion e ∩ lozengeRegion f) = 0 := by
  have heq : lozengeRegion e ∩ lozengeRegion f =
      ((triangleRegion e.1 ∩ triangleRegion f.1) ∪ (triangleRegion e.1 ∩ triangleRegion f.2)) ∪
      ((triangleRegion e.2 ∩ triangleRegion f.1) ∪ (triangleRegion e.2 ∩ triangleRegion f.2)) := by
    ext x
    simp only [lozengeRegion, Set.mem_inter_iff, Set.mem_union]
    tauto
  rw [heq]
  apply measure_union_null_iff.mpr
  constructor <;> apply measure_union_null_iff.mpr
  · exact ⟨volume_triangleRegion_inter_eq_zero h.1, volume_triangleRegion_inter_eq_zero h.2.1⟩
  · exact ⟨volume_triangleRegion_inter_eq_zero h.2.2.1,
      volume_triangleRegion_inter_eq_zero h.2.2.2⟩

theorem perfectMatching_volume_inter_eq_zero (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) {e f : HexVertex × HexVertex}
    (he : e ∈ φ) (hf : f ∈ φ) (hne : e ≠ f) : volume (lozengeRegion e ∩ lozengeRegion f) = 0 := by
  apply volume_lozengeRegion_inter_eq_zero
  have hunique (v : HexVertex) (hve : v = e.1 ∨ v = e.2)
      (hvf : v = f.1 ∨ v = f.2) : False := by
    obtain ⟨g, hg, huniq⟩ := hφ.2 v
    exact hne ((huniq e ⟨he, hve⟩).trans (huniq f ⟨hf, hvf⟩).symm)
  refine ⟨fun h => hunique e.1 (Or.inl rfl) (Or.inl h),
    fun h => hunique e.1 (Or.inl rfl) (Or.inr h),
    fun h => hunique e.2 (Or.inr rfl) (Or.inl h),
    fun h => hunique e.2 (Or.inr rfl) (Or.inr h)⟩

/-- A core contained in a pattern cannot select a tile outside that
pattern by a positive-area intersection (Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]). -/
theorem tilingClosure_subset_of_core_subset (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (P : Finset (HexVertex × HexVertex))
    (hP : (P : Set _) ⊆ φ) (A : Set DiagonalPoint)
    (hA : A ⊆ coveredRegion (P : Set _)) : tilingClosure φ A ⊆ (P : Set _) := by
  intro e he
  by_contra hn
  have hnull (f : {f // f ∈ P}) : volume (lozengeRegion e ∩ lozengeRegion f.val) = 0 := by
    apply perfectMatching_volume_inter_eq_zero φ hφ he.1 (hP f.property)
    intro hef
    exact hn (hef ▸ f.property)
  have hu := measure_iUnion_null hnull
  have hs : lozengeRegion e ∩ A ⊆ ⋃ f : {f // f ∈ P}, lozengeRegion e ∩ lozengeRegion f.val := by
    intro x hx
    obtain ⟨f, hf, hxf⟩ := Set.mem_iUnion₂.mp (hA hx.2)
    exact Set.mem_iUnion.mpr ⟨⟨f, hf⟩, hx.1, hxf⟩
  have hz : volume (lozengeRegion e ∩ A) = 0 := measure_mono_null hs hu
  have harea : diagonalArea (lozengeRegion e ∩ A) = 0 := by simp [diagonalArea, hz]
  exact (ne_of_gt he.2) harea

/-- The geometric core-containment test for an open ball union, in a
fixed reference tiling (Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]). -/
theorem tilingClosure_subset_iff_core_subset (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (P : Finset (HexVertex × HexVertex))
    (hP : (P : Set _) ⊆ φ) (A : Set DiagonalPoint) (hA : IsOpen A) :
    tilingClosure φ A ⊆ (P : Set _) ↔ A ⊆ coveredRegion (P : Set _) := by
  refine ⟨?_, tilingClosure_subset_of_core_subset φ hφ P hP A⟩
  intro hcl x hx
  obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.mp (openCore_subset_coveredRegion φ hφ hA hx)
  exact Set.mem_iUnion₂.mpr ⟨e, hcl he, hxe⟩

/-- If an open core closes inside a common pattern, both ambient
tilings give exactly the same closure (Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]). -/
theorem tilingClosure_eq_of_subset_commonPattern
    (φ ψ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (hψ : IsPerfectHoneycombMatching ψ)
    (P : Finset (HexVertex × HexVertex))
    (hPφ : (P : Set _) ⊆ φ) (hPψ : (P : Set _) ⊆ ψ)
    (A : Set DiagonalPoint) (hA : IsOpen A) (hcl : tilingClosure φ A ⊆ (P : Set _)) :
    tilingClosure ψ A = tilingClosure φ A := by
  have hcore := (tilingClosure_subset_iff_core_subset φ hφ P hPφ A hA).mp hcl
  have hclψ := tilingClosure_subset_of_core_subset ψ hψ P hPψ A hcore
  ext e
  constructor
  · intro he
    exact ⟨hPφ (hclψ he), he.2⟩
  · intro he
    exact ⟨hPψ (hcl he), he.2⟩

end
end TiltedIsing.Impl.Lozenge
