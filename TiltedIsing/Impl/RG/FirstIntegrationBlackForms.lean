-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPatchDual
public import TiltedIsing.Impl.RG.FirstIntegrationSelectedContraction
import Mathlib.Tactic

/-! # Actual transformed black forms and their cutoff contraction

§5.3 [`sec:first-integration`]. The transpose acts on the actual black fields. Each
patch column has only its retained neighbors; a complement column is
its original field. No independence between different monomials is used.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

theorem firstIntegrationPatch_row_action {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights) (i : Fin n) (f : HexCoord → ℂ)
    (hi : S.patch i ≠ none) :
    (∑ j, selectedPatchMatrix S w i j * f (S.white j)) =
      ∑ r : Fin 3, if ∃ j : Fin n,
          S.patch j = S.patch i ∧ S.white j = honeycombNeighborCoord (S.black i) r then
        (planeEdgeWeight w (S.black i) (honeycombNeighborCoord (S.black i) r) : ℂ) *
          f (honeycombNeighborCoord (S.black i) r)
      else 0 := by
  simp only [Matrix.mul_apply, selectedPatchMatrix, hi, ↓reduceIte,
    ]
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
        else 0 else 0) * f (S.white j) =
      ∑ r : Fin 3, if S.patch j = S.patch i ∧
          S.white j = honeycombNeighborCoord (S.black i) r then
        (planeEdgeWeight w (S.black i) (honeycombNeighborCoord (S.black i) r) : ℂ) *
          f (honeycombNeighborCoord (S.black i) r)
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

/-- A patch black form is a sum of at most three neighboring fields,
expressed in the dual coordinates which identify columns with rows. -/
theorem firstIntegrationPatch_column_action {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights)
    (i : Fin n) (f : HexCoord → ℂ) (hi : S.patch i ≠ none) :
    (∑ j, selectedPatchMatrix S w j i * f (-S.black j)) =
      ∑ r : Fin 3, if ∃ j : Fin n,
        S.dual.patch j = S.dual.patch i ∧
          S.dual.white j = honeycombNeighborCoord (S.dual.black i) r then
        (planeEdgeWeight w (S.dual.black i)
          (honeycombNeighborCoord (S.dual.black i) r) : ℂ) *
          f (honeycombNeighborCoord (S.dual.black i) r) else 0 := by
  have h := firstIntegrationPatch_row_action S.dual w i f hi
  rw [selectedPatchMatrix_dual] at h
  exact h

/-- The identity complement really leaves each black field unchanged. -/
theorem firstIntegrationPatch_column_complement {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights)
    (i : Fin n) (f : Fin n → ℂ) (hi : S.patch i = none) :
    (∑ j, selectedPatchMatrix S w j i * f j) = f i := by
  have hm : ∀ j, selectedPatchMatrix S w j i = if j = i then 1 else 0 := by
    intro j
    by_cases hj : S.patch j = none
    · simp [selectedPatchMatrix,hj]
    · have hne : j ≠ i := fun h => hj (h.symm ▸ hi)
      simp [selectedPatchMatrix,hj,hi,Ne.symm hj,hne]
  simp [hm]

/-- For an interior column, all three directions occur. This identifies
the actual finite matrix contraction with `1-χ_d`, including its nonlocal
Fourier cutoff term, in the reflected coordinates of the source symbol. -/
theorem firstIntegrationPatch_interior_fast_contraction {n t : ℕ}
    (S : SelectedPatchSupport n t) (D : FirstIntegrationCutoff)
    (i : Fin n) (hi : S.IsWhiteInterior i) (y : ℤ × ℤ) :
    (∑ j, selectedPatchMatrix S D.weights j i *
      firstIntegrationFastKernel D
        (selectedPatchFourierCoord (-S.black j)-y)) =
      latticeKroneckerDelta (selectedPatchFourierCoord (-S.white i)-y) -
        cutoffFourierKernel D (selectedPatchFourierCoord (-S.white i)-y) := by
  rw [firstIntegrationPatch_column_action S D.weights i
    (fun x => firstIntegrationFastKernel D (selectedPatchFourierCoord x-y)) hi.1]
  simp_rw [if_pos (hi.2 _)]
  have hn (x : HexCoord) (r : Fin 3) :
      selectedPatchFourierCoord (honeycombNeighborCoord x r) =
        fatPatternSymbolNeighbor (selectedPatchFourierCoord x) r.rev := by
    fin_cases r <;> simp [selectedPatchFourierCoord,honeycombNeighborCoord,
      fatPatternSymbolNeighbor,Fin.rev] <;> try abel
  have hw (x : HexCoord) (r : Fin 3) :
      planeEdgeWeight D.weights x (honeycombNeighborCoord x r) =
        fatPatternSymbolWeight D.weights r.rev := by
    rw [planeEdgeWeight_neighbor]
    fin_cases r <;> simp [fatPatternSymbolWeight,planeOrientationWeight,Fin.rev]
  simp_rw [hn,hw]
  have h := firstIntegrationSelectedPatch_neighbor_contraction D
    (selectedPatchFourierCoord (S.dual.black i)) y
  norm_num [Fin.sum_univ_three,Fin.rev,SelectedPatchSupport.dual] at h ⊢
  linear_combination h

end TiltedIsing.Impl.RG
