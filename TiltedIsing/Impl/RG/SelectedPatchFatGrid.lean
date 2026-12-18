-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPatchCoreSelection
import Mathlib.Tactic

/-! # Quantitative grid deficit from the geometric fatness decomposition

See the proof of Lemma 5.4 [`lem:fat-coverage`]. These estimates use actual partial matching tiles,
their positive-area core selection, and full fundamental-cell squares.
-/

public section
open Classical MeasureTheory Set
namespace TiltedIsing.Impl.RG
open Lozenge

/-- Exceptional tile count obtained from the area remainder in the
source fatness definition. The numerical constant is absolute. -/
theorem selectedPatchCoreTiles_discarded_card_le
    (P : Finset (HexVertex × HexVertex))
    (hP : ∀ e ∈ P, honeycomb.Adj e.1 e.2)
    (hdisj : ∀ e ∈ P, ∀ f ∈ P,
      (e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2) → e = f)
    (A B : Set DiagonalPoint) (ε : ℝ) (hε : 0 ≤ ε)
    (hdecomp : coveredRegion (P : Set _) = A ∪ B)
    (harea : diagonalArea B ≤ ENNReal.ofReal ε * diagonalArea (coveredRegion (P : Set _))) :
    ((P \ selectedPatchCoreTiles P A).card : ℝ) ≤ 32*ε*P.card := by
  let E := P \ selectedPatchCoreTiles P A
  have hE : E ⊆ P := Finset.sdiff_subset
  have hv : volume B ≤ ENNReal.ofReal ε*volume (coveredRegion (P : Set _)) := by
    have hk : ENNReal.ofReal (1/Real.sqrt 3) ≠ 0 := by positivity
    simp only [diagonalArea,mul_left_comm (ENNReal.ofReal ε)] at harea
    exact (ENNReal.mul_le_mul_iff_right hk ENNReal.ofReal_ne_top).mp harea
  have hc : ENNReal.ofReal (1/16)*E.card ≤ ENNReal.ofReal ε*(2*P.card) := by
    calc
      _ ≤ volume (coveredRegion (E : Set _)) := selectedPatch_partial_card_le_volume E
        (fun e he => hP e (hE he)) (fun e he f hf => hdisj e (hE he) f (hE hf))
      _ ≤ volume B := selectedPatchCoreTiles_discarded_volume_le P A B hdecomp
      _ ≤ ENNReal.ofReal ε*volume (coveredRegion (P : Set _)) := hv
      _ ≤ ENNReal.ofReal ε*(2*P.card) := mul_le_mul' le_rfl (volume_coveredRegion_le_two P)
  have hr := ENNReal.toReal_mono (by finiteness : ENNReal.ofReal ε*(2*P.card) ≠ ⊤) hc
  norm_num [ENNReal.toReal_mul,ENNReal.toReal_ofReal hε] at hr
  change (E.card : ℝ) ≤ _
  nlinarith

/-- The full cells retained inside a finite triangle support. -/
@[expose] def selectedPatchFullCells (L : ℕ+) (V : Finset HexVertex) : Finset HexCoord :=
  (supportCells L V).filter fun p => cellTriangles L p ⊆ V

/-- The literal union of full cells. -/
@[expose] def selectedPatchFullGrid (L : ℕ+) (V : Finset HexVertex) : Finset HexVertex :=
  (selectedPatchFullCells L V).biUnion (cellTriangles L)

theorem selectedPatchFullGrid_mem (L : ℕ+) (V : Finset HexVertex) (v : HexVertex) :
    v ∈ selectedPatchFullGrid L V ↔ v ∈ V ∧ cellTriangles L (supportCell L v) ⊆ V := by
  constructor
  · intro h
    obtain ⟨p,hp,hv⟩ := Finset.mem_biUnion.mp h
    have he := (mem_cellTriangles L p v).mp hv
    have hsub := (Finset.mem_filter.mp hp).2
    exact ⟨hsub hv,he.symm ▸ hsub⟩
  · rintro ⟨hv,hsub⟩
    exact Finset.mem_biUnion.mpr ⟨supportCell L v,Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨v,hv,rfl⟩,hsub⟩,(mem_cellTriangles L _ v).mpr rfl⟩

/-- Every vertex missed by the full-cell grid belongs either to a
discarded tile or to a mixed cell of the retained core selection. -/
theorem selectedPatch_grid_deficit_subset (L : ℕ+)
    (P U : Finset (HexVertex × HexVertex)) (hUP : U ⊆ P) :
    triangleSupport P \ selectedPatchFullGrid L (triangleSupport P) ⊆
      triangleSupport (P \ U) ∪ mixedGridTriangles L (triangleSupport U) := by
  intro v hv
  obtain ⟨hvP,hvgrid⟩ := Finset.mem_sdiff.mp hv
  by_cases hvU : v ∈ triangleSupport U
  · apply Finset.mem_union_right
    have hnf : supportCellLabel L (triangleSupport U) (supportCell L v) ≠ 1 := by
      intro hf
      apply hvgrid
      apply (selectedPatchFullGrid_mem L (triangleSupport P) v).mpr
      refine ⟨hvP,?_⟩
      apply ((supportCellLabel_full L (triangleSupport U) _).mp hf).trans
      intro w hw
      obtain ⟨e,he,hwe⟩ := Finset.mem_biUnion.mp hw
      exact Finset.mem_biUnion.mpr ⟨e,hUP he,hwe⟩
    have hmix := supportCellLabel_mixed L (triangleSupport U) hvU hnf
    exact Finset.mem_biUnion.mpr ⟨supportCell L v,Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨v,hvU,rfl⟩,hmix⟩,(mem_cellTriangles L _ v).mpr rfl⟩
  · apply Finset.mem_union_left
    obtain ⟨e,he,hve⟩ := Finset.mem_biUnion.mp hvP
    have heU : e ∉ U := fun h => hvU (Finset.mem_biUnion.mpr ⟨e,h,hve⟩)
    exact Finset.mem_biUnion.mpr ⟨e,Finset.mem_sdiff.mpr ⟨he,heU⟩,hve⟩

/-- Quantitative finite-grid deficit from the actual ball core.
The two terms are the exceptional tile area and the inner boundary
layer; both constants precede every geometric datum. -/
theorem selectedPatch_grid_deficit_le_of_core
    (L : ℕ+) (P : Finset (HexVertex × HexVertex))
    (hP : ∀ e ∈ P, honeycomb.Adj e.1 e.2)
    (hdisj : ∀ e ∈ P, ∀ f ∈ P,
      (e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2) → e = f)
    (centers : Set GeometryPlane) (R : ℝ) (hR : 0 < R) (hLR : 64*(L : ℝ) ≤ R)
    (B : Set DiagonalPoint) (ε : ℝ) (hε : 0 ≤ ε)
    (hdecomp : coveredRegion (P : Set _) = (diagonalEuclidean ⁻¹' ballUnion centers R) ∪ B)
    (harea : diagonalArea B ≤ ENNReal.ofReal ε*diagonalArea (coveredRegion (P : Set _))) :
    ((triangleSupport P \ selectedPatchFullGrid L (triangleSupport P)).card : ℝ) ≤
      (64*ε+166400*(L : ℝ)/R)*P.card := by
  let A := diagonalEuclidean ⁻¹' ballUnion centers R
  let U := selectedPatchCoreTiles P A
  have hUP : U ⊆ P := selectedPatchCoreTiles_subset P A
  have hA : IsOpen A :=
    (isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball).preimage
      diagonalEuclideanEquiv.continuous
  have hcover : A ⊆ coveredRegion (P : Set _) := by rw [hdecomp]; exact Set.subset_union_left
  have hm := selectedPatch_core_mixed_triangles_le L U (fun e he => hP e (hUP he))
    centers R hR hLR (selectedPatchCoreTiles_inter_nonempty P A)
    (selectedPatchCoreTiles_cover P A hA hcover)
  have he := selectedPatchCoreTiles_discarded_card_le P hP hdisj A B ε hε hdecomp harea
  have hc := (Finset.card_le_card (selectedPatch_grid_deficit_subset L P U hUP)).trans
    (Finset.card_union_le _ _)
  have hc' : ((triangleSupport P \ selectedPatchFullGrid L (triangleSupport P)).card : ℝ) ≤
      (triangleSupport (P \ U)).card + (mixedGridTriangles L (triangleSupport U)).card := by
    exact_mod_cast hc
  have hs : ((triangleSupport (P \ U)).card : ℝ) ≤ 2*(P \ U).card := by
    exact_mod_cast card_triangleSupport_le (P \ U)
  have hu : (U.card : ℝ) ≤ P.card := by exact_mod_cast Finset.card_le_card hUP
  have hcoef : 0 ≤ 166400*(L : ℝ)/R := by positivity
  have hm' := hm.trans (mul_le_mul_of_nonneg_left hu hcoef)
  nlinarith

end TiltedIsing.Impl.RG
