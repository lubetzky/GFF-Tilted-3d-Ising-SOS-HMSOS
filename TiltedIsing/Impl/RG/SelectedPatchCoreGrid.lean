-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPatchGridComplete
public import TiltedIsing.Impl.Lozenge.GeometryTilingClosureTest
import Mathlib.Tactic

/-! # Mixed-cell budget for a finite partial pattern

The core-grid argument in the proof of Lemma 5.4 [`lem:fat-coverage`] does not require extension
of the partial matching to a complete plane tiling. This module works
directly with finite tile regions covering a ball core.
-/

public section
open Classical MeasureTheory Metric Set
namespace TiltedIsing.Impl.RG
open Lozenge

/-- A triangle absent from a finite tile support has a point outside
its covered region. Distinct elementary triangles overlap only in a
null set. No completion of the partial matching is required. -/
theorem selectedPatch_absent_triangle_exterior
    (U : Finset (HexVertex × HexVertex)) (v : HexVertex)
    (hv : v ∉ triangleSupport U) {A : Set DiagonalPoint}
    (hA : A ⊆ coveredRegion (U : Set _)) :
    ∃ x ∈ triangleRegion v, x ∉ A := by
  have hne (e : {e // e ∈ U}) : v ≠ e.val.1 ∧ v ≠ e.val.2 := by
    constructor <;> intro he <;> apply hv <;> apply Finset.mem_biUnion.mpr
    · exact ⟨e.val,e.property,by simp [he]⟩
    · exact ⟨e.val,e.property,by simp [he]⟩
  have hn (e : {e // e ∈ U}) : volume (triangleRegion v ∩ lozengeRegion e.val) = 0 := by
    rw [lozengeRegion,Set.inter_union_distrib_left]
    exact measure_union_null_iff.mpr ⟨volume_triangleRegion_inter_eq_zero (hne e).1,
      volume_triangleRegion_inter_eq_zero (hne e).2⟩
  have hs : triangleRegion v ∩ coveredRegion (U : Set _) ⊆
      ⋃ e : {e // e ∈ U}, triangleRegion v ∩ lozengeRegion e.val := by
    rintro x ⟨hx,hU⟩
    obtain ⟨e,he,hxe⟩ := Set.mem_iUnion₂.mp hU
    exact Set.mem_iUnion.mpr ⟨⟨e,he⟩,hx,hxe⟩
  have hz := measure_mono_null hs (measure_iUnion_null hn)
  by_contra h
  push_neg at h
  have hsub : triangleRegion v ⊆ triangleRegion v ∩ coveredRegion (U : Set _) :=
    fun x hx => ⟨hx,hA (h x hx)⟩
  have hz' := measure_mono_null hsub hz
  have hd : diagonalArea (triangleRegion v) = 0 := by simp [diagonalArea,hz']
  exact (ne_of_gt (diagonalArea_triangleRegion_pos v)) hd

/-- An occupied cell is near the ball core when each retained tile
actually intersects the core. -/
theorem selectedPatch_core_cell_near (L : ℕ+) (U : Finset (HexVertex × HexVertex))
    (hU : ∀ e ∈ U, honeycomb.Adj e.1 e.2) (A : Set GeometryPlane)
    (hhit : ∀ e ∈ U, (lozengeRegion e ∩ diagonalEuclidean ⁻¹' A).Nonempty)
    {p : HexCoord} (hp : p ∈ supportCells L (triangleSupport U)) :
    diagonalEuclidean (supportCellCenter L p) ∈ thickening (16*(L : ℝ)) A := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨e,he,hve⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨y,hye,hyA⟩ := hhit e he
  have hve' : v = e.1 ∨ v = e.2 := by simpa using hve
  have hva : latticePoint v.1 ∈ lozengeRegion e := by
    rcases hve' with rfl | rfl
    · exact Or.inl (latticePoint_mem_triangleRegion e.1)
    · exact Or.inr (latticePoint_mem_triangleRegion e.2)
  have hc := supportCellCenter_triangle_dist_lt L v (latticePoint_mem_triangleRegion v)
  have ht := lozengeRegion_dist_lt_eight (hU e he) hva hye
  refine mem_thickening_iff.mpr ⟨diagonalEuclidean y,hyA,?_⟩
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast Nat.succ_le_of_lt L.pos
  have hd := dist_triangle (diagonalEuclidean (supportCellCenter L (supportCell L v)))
    (diagonalEuclidean (latticePoint v.1)) (diagonalEuclidean y)
  linarith

/-- A mixed cell is also near the complement: its missing triangle
provides an actual exterior point. -/
theorem selectedPatch_core_mixed_cell_near_compl (L : ℕ+)
    (U : Finset (HexVertex × HexVertex)) (A : Set GeometryPlane)
    (hcover : diagonalEuclidean ⁻¹' A ⊆ coveredRegion (U : Set _))
    {p : HexCoord} (hp : p ∈ mixedSupportCells L (triangleSupport U)) :
    diagonalEuclidean (supportCellCenter L p) ∈ thickening (16*(L : ℝ)) Aᶜ := by
  have hlabel := (Finset.mem_filter.mp hp).2
  have hnf : ¬cellTriangles L p ⊆ triangleSupport U := by
    intro h
    have hf := (supportCellLabel_full L (triangleSupport U) p).mpr h
    rw [hlabel] at hf
    norm_num at hf
  obtain ⟨v,hvcell,hv⟩ := Finset.not_subset.mp hnf
  obtain ⟨x,hx,hxA⟩ := selectedPatch_absent_triangle_exterior U v hv hcover
  have hd := supportCellCenter_triangle_dist_lt L v hx
  rw [(mem_cellTriangles L p v).mp hvcell] at hd
  refine mem_thickening_iff.mpr ⟨diagonalEuclidean x,hxA,?_⟩
  have hL : (0 : ℝ) < L := by exact_mod_cast L.pos
  linarith

/-- The quantitative mixed-cell estimate for a finite partial pattern
covering a ball core. This extends the tiling-closure estimate
to the carrier needed by arbitrary fat monomials. -/
theorem selectedPatch_core_mixed_triangles_le (L : ℕ+)
    (U : Finset (HexVertex × HexVertex))
    (hU : ∀ e ∈ U, honeycomb.Adj e.1 e.2)
    (centers : Set GeometryPlane) (R : ℝ) (hR : 0 < R) (hLR : 64*(L : ℝ) ≤ R)
    (hhit : ∀ e ∈ U,
      (lozengeRegion e ∩ diagonalEuclidean ⁻¹' ballUnion centers R).Nonempty)
    (hcover : diagonalEuclidean ⁻¹' ballUnion centers R ⊆ coveredRegion (U : Set _)) :
    ((mixedGridTriangles L (triangleSupport U)).card : ℝ) ≤
      166400*(L : ℝ)/R*U.card := by
  have hL : (0 : ℝ) < L := by exact_mod_cast L.pos
  have harea : volume (ballUnion centers R) ≤ ENNReal.ofReal (64*Real.pi)*U.card := by
    apply (measure_mono (t := diagonalEuclidean '' coveredRegion (U : Set _)) ?_).trans
      (volume_coveredRegion_le U hU)
    intro x hx
    obtain ⟨y,rfl⟩ := diagonalEuclidean_surjective x
    exact ⟨y,hcover hx,rfl⟩
  have hp := supportCells_mixed_packing L (mixedSupportCells L (triangleSupport U))
    centers hR (by positivity : 0 ≤ 16*(L : ℝ))
    (by linarith : 16*(L : ℝ)+(L : ℝ)/4 ≤ R/2)
    (fun p hp => selectedPatch_core_cell_near L U hU _ hhit (Finset.mem_filter.mp hp).1)
    (fun p hp => selectedPatch_core_mixed_cell_near_compl L U _ hcover hp)
  have hb : ENNReal.ofReal (Real.pi/16*(L : ℝ)^2)*
      (mixedSupportCells L (triangleSupport U)).card ≤
      ENNReal.ofReal (Real.pi*(5200*(L : ℝ)/R*U.card)) := by
    calc
      _ ≤ ENNReal.ofReal (5*(16*(L : ℝ)+(L : ℝ)/4)/R)*volume (ballUnion centers R) := hp
      _ ≤ ENNReal.ofReal (5*(16*(L : ℝ)+(L : ℝ)/4)/R)*
          (ENNReal.ofReal (64*Real.pi)*U.card) := mul_le_mul' le_rfl harea
      _ = _ := by
        rw [← mul_assoc,← ENNReal.ofReal_natCast U.card,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 5*(16*(L : ℝ)+(L : ℝ)/4)/R),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 5*(16*(L : ℝ)+(L : ℝ)/4)/R*(64*Real.pi))]
        congr 1
        ring
  have hq := supportCells_card_le_of_packing L _
    (by positivity : 0 ≤ 5200*(L : ℝ)/R*(U.card : ℝ)) hb
  have hc : ((mixedGridTriangles L (triangleSupport U)).card : ℝ) ≤
      2*(L : ℝ)^2*(mixedSupportCells L (triangleSupport U)).card := by
    exact_mod_cast card_mixedGridTriangles_le L (triangleSupport U)
  calc
    _ ≤ 2*((L : ℝ)^2*(mixedSupportCells L (triangleSupport U)).card) := by
      simpa only [mul_assoc] using hc
    _ ≤ 2*(16*(5200*(L : ℝ)/R*U.card)) := mul_le_mul_of_nonneg_left hq (by norm_num)
    _ = _ := by ring

end TiltedIsing.Impl.RG
