-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPatchReduction
import Mathlib.Tactic

/-! # The transpose convention for transformed black fields

§5.3 [`sec:first-integration`] transforms the black column by `K_Iᵀ`. Exchanging
the two colors and negating coordinates turns those columns into rows
with the same honeycomb offsets. This module proves that identification
for the actual patch matrix and frozen inverse kernel.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- Color exchange with coordinate inversion, preserving patch labels
and the arbitrary complement pairing. -/
@[expose] def SelectedPatchSupport.dual {n t : ℕ}
    (S : SelectedPatchSupport n t) : SelectedPatchSupport n t where
  black := fun i => -S.white i
  white := fun i => -S.black i
  black_injective := neg_injective.comp S.white_injective
  white_injective := neg_injective.comp S.black_injective
  patch := S.patch

theorem selectedPatch_edgeWeight_dual (w : LiquidHoneycombWeights) (x y : HexCoord) :
    planeEdgeWeight w (-y) (-x) = planeEdgeWeight w x y := by
  have h₀ : (-x = -y - (0,1)) ↔ y = x - (0,1) := by
    constructor <;> intro h <;> apply Prod.ext <;>
      have h₁ := congrArg Prod.fst h <;> have h₂ := congrArg Prod.snd h <;>
      simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub] at * <;> omega
  have h₁ : (-x = -y + (1,0)) ↔ y = x + (1,0) := by
    constructor <;> intro h <;> apply Prod.ext <;>
      have h₁ := congrArg Prod.fst h <;> have h₂ := congrArg Prod.snd h <;>
      simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add] at * <;> omega
  simp only [planeEdgeWeight, h₀, h₁, neg_inj, eq_comm]

/-- The actual dual patch matrix is precisely the transpose in the
source exterior transformation. -/
theorem selectedPatchMatrix_dual {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights) :
    selectedPatchMatrix S.dual w = (selectedPatchMatrix S w).transpose := by
  ext i j
  change (if S.patch i = none then (if i = j then 1 else 0)
    else if S.patch j = S.patch i then (planeEdgeWeight w (-S.white i) (-S.black j) : ℂ)
    else 0) = selectedPatchMatrix S w j i
  rw [selectedPatch_edgeWeight_dual]
  by_cases hi : S.patch i = none
  · by_cases hj : S.patch j = none
    · simp [selectedPatchMatrix, hi, hj, eq_comm]
    · have hne : i ≠ j := fun he => hj (he ▸ hi)
      simp [selectedPatchMatrix, hi, hj, hne, Ne.symm hj]
  · by_cases hj : S.patch j = none
    · have hne : j ≠ i := fun he => hi (he ▸ hj)
      simp [selectedPatchMatrix, hi, hj, hne, Ne.symm hi]
    · simp [selectedPatchMatrix, hi, hj, eq_comm]

/-- Color exchange also transposes the actual inverse minor. -/
theorem selectedPatchGreenMatrix_dual {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights) :
    selectedPatchGreenMatrix S.dual w = (selectedPatchGreenMatrix S w).transpose := by
  ext i j
  simp only [selectedPatchGreenMatrix, SelectedPatchSupport.dual, Matrix.transpose_apply,
    planeInverseKernel, Prod.fst_neg, Prod.snd_neg]
  congr 1
  ext <;> simp <;> ring

/-- Interiority for the black form indexed by a white vertex means
that its three black neighbors lie in its selected patch. -/
@[expose] def SelectedPatchSupport.IsWhiteInterior {n t : ℕ}
    (S : SelectedPatchSupport n t) (j : Fin n) : Prop := S.dual.IsInterior j

/-- The column version of the full-lattice inverse identity. This is
the convention needed when `K_Iᵀ` acts on the black fields. -/
theorem selectedPatchGreen_mul_matrix_whiteInterior {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights) (i j : Fin n)
    (hj : S.IsWhiteInterior j) :
    (selectedPatchGreenMatrix S w * selectedPatchMatrix S w) i j =
      if i = j then 1 else 0 := by
  have h := selectedPatchMatrix_mul_interior S.dual w j i hj
  rw [selectedPatchMatrix_dual, selectedPatchGreenMatrix_dual,
    ← Matrix.transpose_mul, Matrix.transpose_apply] at h
  simpa [eq_comm] using h

end TiltedIsing.Impl.RG
