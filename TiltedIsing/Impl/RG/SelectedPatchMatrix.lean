-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FatPatternResidualRows
public import TiltedIsing.Impl.Dimers.ExternalAdapters
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-! # The selected-patch matrix on an actual honeycomb support

See the proof of Proposition 5.5 [`prop:fat_pattern`]. Equal-size enumerations of each balanced patch allow
the same index labels on the black and white sides. `none` labels the
complement, whose vertices are paired by their common index. This module
does not assume a determinant bound or coverage estimate in the carrier.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- Enumerated balanced patches inside a finite balanced support
(the proof of Proposition 5.5 [`prop:fat_pattern`]). Black and white coordinates are the actual plane
honeycomb coordinates. A shared index pairs the complement vertices.
The number of selected patches may be zero. -/
structure SelectedPatchSupport (n t : ℕ) where
  black : Fin n → HexCoord
  white : Fin n → HexCoord
  black_injective : Function.Injective black
  white_injective : Function.Injective white
  patch : Fin n → Option (Fin t)

/-- Reflection from the honeycomb coordinates to the source
symbol coordinates; compare frozen `planeInverseKernel`. -/
@[expose] def selectedPatchFourierCoord (x : HexCoord) : ℤ × ℤ := (x.1, -x.2)

/-- `K_I`: the true restricted Kasteleyn matrix on each selected patch,
and the identity on its complement, the proof of Proposition 5.5 [`prop:fat_pattern`]. -/
@[expose] noncomputable def selectedPatchMatrix {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if S.patch i = none then (if i = j then 1 else 0)
    else if S.patch j = S.patch i then (planeEdgeWeight w (S.black i) (S.white j) : ℂ)
    else 0

/-- The actual inverse minor `G_S` has white rows and black columns,
the proof of Proposition 5.5 [`prop:fat_pattern`]. -/
@[expose] noncomputable def selectedPatchGreenMatrix {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => planeInverseKernel w (S.white i) (S.black j)

/-- Interior means that all three neighboring white vertices belong
to the same selected patch, the proof of Proposition 5.5 [`prop:fat_pattern`]. -/
@[expose] def SelectedPatchSupport.IsInterior {n t : ℕ}
    (S : SelectedPatchSupport n t) (i : Fin n) : Prop :=
  S.patch i ≠ none ∧ ∀ r : Fin 3, ∃ j : Fin n,
    S.patch j = S.patch i ∧ S.white j = honeycombNeighborCoord (S.black i) r

theorem selectedPatch_edgeWeight_sum (w : LiquidHoneycombWeights) (x y : HexCoord) :
    (planeEdgeWeight w x y : ℂ) = ∑ r : Fin 3,
      if y = honeycombNeighborCoord x r then
        (planeEdgeWeight w x (honeycombNeighborCoord x r) : ℂ) else 0 := by
  rcases x with ⟨x₁,x₂⟩
  rcases y with ⟨y₁,y₂⟩
  simp only [Fin.sum_univ_three]
  by_cases h₀ : (y₁,y₂) = (x₁,x₂) - (0,1)
  · simp_all [planeEdgeWeight, honeycombNeighborCoord, Prod.ext_iff]
  by_cases h₁ : (y₁,y₂) = (x₁,x₂) + (1,0)
  · simp_all [planeEdgeWeight, honeycombNeighborCoord, Prod.ext_iff]
  by_cases h₂ : (y₁,y₂) = (x₁,x₂)
  · simp_all [planeEdgeWeight, honeycombNeighborCoord, Prod.ext_iff]
  · simp_all only [Prod.ext_iff, Prod.mk_sub_mk, Prod.mk_add_mk, sub_zero, add_zero]
    simp [planeEdgeWeight, honeycombNeighborCoord, Prod.ext_iff, h₀, h₁, h₂]

/-- The product row is the sum of precisely the neighbor terms retained
in that patch. No assumption on interiority or coverage is used. -/
theorem selectedPatchMatrix_mul_row {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights) (i l : Fin n)
    (hi : S.patch i ≠ none) :
    (selectedPatchMatrix S w * selectedPatchGreenMatrix S w) i l =
      ∑ r : Fin 3, if ∃ j : Fin n,
          S.patch j = S.patch i ∧ S.white j = honeycombNeighborCoord (S.black i) r then
        (planeEdgeWeight w (S.black i) (honeycombNeighborCoord (S.black i) r) : ℂ) *
          planeInverseKernel w (honeycombNeighborCoord (S.black i) r) (S.black l)
      else 0 := by
  simp only [Matrix.mul_apply, selectedPatchMatrix, hi, ↓reduceIte,
    selectedPatchGreenMatrix]
  have hexpand (j : Fin n) :
      (if S.patch j = S.patch i then (planeEdgeWeight w (S.black i) (S.white j) : ℂ) else 0) =
      (if S.patch j = S.patch i then ∑ r : Fin 3,
        if S.white j = honeycombNeighborCoord (S.black i) r then
          (planeEdgeWeight w (S.black i) (honeycombNeighborCoord (S.black i) r) : ℂ)
        else 0 else 0) := by
    rw [selectedPatch_edgeWeight_sum w (S.black i) (S.white j)]
  simp_rw [hexpand]
  have hterm (j : Fin n) :
      (if S.patch j = S.patch i then
        ∑ r : Fin 3, if S.white j = honeycombNeighborCoord (S.black i) r then
          (planeEdgeWeight w (S.black i) (honeycombNeighborCoord (S.black i) r) : ℂ)
        else 0 else 0) * planeInverseKernel w (S.white j) (S.black l) =
      ∑ r : Fin 3, if S.patch j = S.patch i ∧
          S.white j = honeycombNeighborCoord (S.black i) r then
        (planeEdgeWeight w (S.black i) (honeycombNeighborCoord (S.black i) r) : ℂ) *
          planeInverseKernel w (honeycombNeighborCoord (S.black i) r) (S.black l)
      else 0 := by
    by_cases hj : S.patch j = S.patch i
    · simp only [hj, ↓reduceIte, true_and, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      split_ifs with h <;> simp [h]
    · simp [hj]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : ∃ j : Fin n,
      S.patch j = S.patch i ∧ S.white j = honeycombNeighborCoord (S.black i) r
  · obtain ⟨j, hj, he⟩ := hr
    rw [if_pos ⟨j, hj, he⟩]
    rw [Finset.sum_eq_single j]
    · simp [hj, he]
    · intro k _ hkj
      have hk : ¬ (S.patch k = S.patch i ∧
          S.white k = honeycombNeighborCoord (S.black i) r) := by
        intro hk
        exact hkj (S.white_injective (hk.2.trans he.symm))
      simp [hk]
    · simp
  · rw [if_neg hr]
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg (fun hj => hr ⟨j, hj⟩)]

/-- The unchanged complement row is exactly its original inverse row. -/
theorem selectedPatchMatrix_mul_complement {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights) (i l : Fin n)
    (hi : S.patch i = none) :
    (selectedPatchMatrix S w * selectedPatchGreenMatrix S w) i l =
      planeInverseKernel w (S.white i) (S.black l) := by
  simp [Matrix.mul_apply, selectedPatchMatrix, hi, selectedPatchGreenMatrix]

/-- Actual interior rows are identity rows. This uses the proved full
lattice `KG=1`, rather than storing the identity as carrier data. -/
theorem selectedPatchMatrix_mul_interior {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights) (i l : Fin n)
    (hi : S.IsInterior i) :
    (selectedPatchMatrix S w * selectedPatchGreenMatrix S w) i l =
      if i = l then 1 else 0 := by
  rw [selectedPatchMatrix_mul_row S w i l hi.1]
  simp_rw [if_pos (hi.2 _)]
  rw [planeKernelConvolution]
  simp only [S.black_injective.eq_iff]

end TiltedIsing.Impl.RG
