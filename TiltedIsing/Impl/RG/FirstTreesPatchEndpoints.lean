-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstNodePatchForms
public import TiltedIsing.Impl.RG.FirstTreesFastSymmetric
import Mathlib.Tactic

/-! # Physical endpoints of every selected-patch input

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. A transformed column is anchored at its white vertex
inside a patch, and at its original black vertex in the identity
complement. The colour tag distinguishes the two cases. These are
actual vertices of the input, and the anchor map is injective. No
bound on the number or shape of patches is required.
-/

@[expose] public section
open Classical
open scoped BigOperators InnerProductSpace ENNReal
namespace TiltedIsing.Impl.RG
open Lozenge Grassmann

/-- The white row endpoint in the source Fourier coordinates. -/
def firstTreePatchWhitePosition {n t : ℕ} (S : SelectedPatchSupport n t)
    (i : Fin n) : HexVertex := (selectedPatchFourierCoord (-S.white i),false)

/-- A transformed column is based at its patch white vertex; an identity
column keeps its original black vertex. -/
noncomputable def firstTreePatchBlackPosition {n t : ℕ} (S : SelectedPatchSupport n t)
    (i : Fin n) : HexVertex :=
  if S.patch i = none then (selectedPatchFourierCoord (-S.black i),true)
  else firstTreePatchWhitePosition S i

/-- The whole input support, in the reflected Fourier lattice. -/
noncomputable def firstTreePatchSupport {n t : ℕ} (S : SelectedPatchSupport n t) :
    Finset HexVertex :=
  Finset.univ.image (fun i => (selectedPatchFourierCoord (-S.black i),true)) ∪
    Finset.univ.image (firstTreePatchWhitePosition S)

private theorem coord_injective : Function.Injective
    (fun x : HexCoord => selectedPatchFourierCoord (-x)) := by
  intro x y h
  simpa [selectedPatchFourierCoord,Prod.ext_iff] using h

theorem firstTreePatchWhitePosition_injective {n t : ℕ} (S : SelectedPatchSupport n t) :
    Function.Injective (firstTreePatchWhitePosition S) := by
  intro i j h
  exact S.white_injective (coord_injective (congrArg Prod.fst h))

theorem firstTreePatchBlackPosition_injective {n t : ℕ} (S : SelectedPatchSupport n t) :
    Function.Injective (firstTreePatchBlackPosition S) := by
  intro i j h
  unfold firstTreePatchBlackPosition at h
  split_ifs at h with hi hj hj
  · exact S.black_injective (coord_injective (congrArg Prod.fst h))
  · have := congrArg Prod.snd h
    simp [firstTreePatchWhitePosition] at this
  · have := congrArg Prod.snd h
    simp [firstTreePatchWhitePosition] at this
  · exact firstTreePatchWhitePosition_injective S h

theorem firstTreePatchWhitePosition_mem {n t : ℕ} (S : SelectedPatchSupport n t) (i : Fin n) :
    firstTreePatchWhitePosition S i ∈ firstTreePatchSupport S := by
  simp [firstTreePatchSupport]

theorem firstTreePatchBlackPosition_mem {n t : ℕ} (S : SelectedPatchSupport n t) (i : Fin n) :
    firstTreePatchBlackPosition S i ∈ firstTreePatchSupport S := by
  unfold firstTreePatchBlackPosition
  split_ifs <;> simp [firstTreePatchSupport]

theorem firstTreePatchSupport_card {n t : ℕ} (S : SelectedPatchSupport n t) :
    (firstTreePatchSupport S).card = 2*n := by
  rw [firstTreePatchSupport,Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (fun i j h =>
        S.black_injective (coord_injective (congrArg Prod.fst h))),
      Finset.card_image_of_injective _ (firstTreePatchWhitePosition_injective S)]
    simp; omega
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp hy
    have := congrArg Prod.snd he
    simp [firstTreePatchWhitePosition] at this

/-- Every actual transformed column, including the identity complement,
is bounded at its injective physical anchor by the common fast kernel. -/
theorem firstTreePatchCovariance_majorant {n t : ℕ} (S : SelectedPatchSupport n t)
    (D : FirstIntegrationCutoff) (i : Fin n) (y : ℤ × ℤ) :
    ‖correctGramCovariance D (firstNodePatchForm S D.weights i) y‖ ≤
      firstIntegrationFastMajorant D ((firstTreePatchBlackPosition S i).1-y) := by
  rw [firstNodePatchForm_covariance]
  by_cases hi : S.patch i = none
  · rw [firstIntegrationPatch_column_complement S D.weights i _ hi]
    simpa [firstTreePatchBlackPosition,hi] using
      firstIntegrationFastMajorant_ordinary_le D (selectedPatchFourierCoord (-S.black i)-y)
  · simpa [firstTreePatchBlackPosition,firstTreePatchWhitePosition,hi] using
      firstIntegrationFastMajorant_patch_contraction S D i hi y

/-- Symmetric weighted edges before paying the two contraction orientations. -/
noncomputable def firstTreePatchEdges (D : FirstIntegrationCutoff) (a : ℝ)
    (x y : HexVertex) : ℝ≥0∞ :=
  firstTreeFastWeightedEdges D a x y + firstTreeFastWeightedEdges D a y x

theorem firstTreePatchEdges_symm (D : FirstIntegrationCutoff) (a : ℝ) (x y : HexVertex) :
    firstTreePatchEdges D a x y = firstTreePatchEdges D a y x := by
  exact add_comm _ _

/-- The weighted common edge bounds all cross-input transformed
covariances, without a geometric or Gram hypothesis on the input family. -/
theorem firstTreePatchCovariance_edge {n t : ℕ} (S : SelectedPatchSupport n t)
    (D : FirstIntegrationCutoff) (a : ℝ) (ha : 0 ≤ a) (i : Fin n) (y : HexVertex) :
    ENNReal.ofReal ‖correctGramCovariance D (firstNodePatchForm S D.weights i) y.1‖ ≤
      firstTreePatchEdges D a y (firstTreePatchBlackPosition S i) := by
  apply le_trans (ENNReal.ofReal_le_ofReal (firstTreePatchCovariance_majorant S D i y.1))
  apply le_trans _ (le_add_right le_rfl)
  apply ENNReal.ofReal_le_ofReal
  change firstIntegrationFastMajorant D _ ≤ firstIntegrationTreeSpatialWeight a _ * _
  have hw : 1 ≤ firstIntegrationTreeSpatialWeight a
      ((firstTreePatchBlackPosition S i).1-y.1) := by
    unfold firstIntegrationTreeSpatialWeight
    exact Real.one_le_exp (mul_nonneg ha (Real.sqrt_nonneg _))
  exact le_mul_of_one_le_left (firstIntegrationFastMajorant_nonneg D _) hw

end TiltedIsing.Impl.RG
