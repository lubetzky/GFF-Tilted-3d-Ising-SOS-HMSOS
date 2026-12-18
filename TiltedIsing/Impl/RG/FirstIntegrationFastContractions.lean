-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationFastMajorant
public import TiltedIsing.Impl.RG.SelectedPatchGram
import Mathlib.Tactic

/-! # The common majorant bounds actual matrix contractions

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. This identifies the previously constructed positive
kernel with the finite contractions of the actual transformed forms.
The analytic summability of the ordinary fast kernel is still separate.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

 theorem firstIntegrationFastMajorant_ordinary_le (D : FirstIntegrationCutoff) (x : ℤ × ℤ) :
    ‖firstIntegrationFastKernel D x‖ ≤ firstIntegrationFastMajorant D x := by
  have h := Finset.single_le_sum (fun (r : Fin 3) _ =>
    norm_nonneg (firstIntegrationFastKernel D (fatPatternSymbolNeighbor x r)))
    (Finset.mem_univ (0 : Fin 3))
  simpa [fatPatternSymbolNeighbor,firstIntegrationFastMajorant] using h

/-- Every retained neighbor of the actual patch column contributes
one of the three shifts in the common kernel, with coefficient at most
one. The bound is uniform in patch geometry and row/column deletions. -/
theorem firstIntegrationFastMajorant_patch_contraction {n t : ℕ}
    (S : SelectedPatchSupport n t) (D : FirstIntegrationCutoff)
    (i : Fin n) (hi : S.patch i ≠ none) (y : ℤ × ℤ) :
    ‖∑ j, selectedPatchMatrix S D.weights j i *
      firstIntegrationFastKernel D (selectedPatchFourierCoord (-S.black j)-y)‖ ≤
      firstIntegrationFastMajorant D (selectedPatchFourierCoord (-S.white i)-y) := by
  rw [firstIntegrationPatch_column_action S D.weights i
    (fun x => firstIntegrationFastKernel D (selectedPatchFourierCoord x-y)) hi]
  have hn (x : HexCoord) (r : Fin 3) :
      selectedPatchFourierCoord (honeycombNeighborCoord x r)-y =
        fatPatternSymbolNeighbor (selectedPatchFourierCoord x-y) r.rev := by
    fin_cases r <;> simp [selectedPatchFourierCoord,honeycombNeighborCoord,
      fatPatternSymbolNeighbor,Fin.rev] <;> ext <;> simp <;> omega
  have hb : ‖∑ r : Fin 3, if ∃ j : Fin n,
      S.dual.patch j = S.dual.patch i ∧
        S.dual.white j = honeycombNeighborCoord (S.dual.black i) r then
      (planeEdgeWeight D.weights (S.dual.black i)
        (honeycombNeighborCoord (S.dual.black i) r) : ℂ) *
        firstIntegrationFastKernel D (selectedPatchFourierCoord
          (honeycombNeighborCoord (S.dual.black i) r)-y) else 0‖ ≤
      ∑ r : Fin 3, ‖firstIntegrationFastKernel D
        (fatPatternSymbolNeighbor (selectedPatchFourierCoord (S.dual.black i)-y) r.rev)‖ := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro r _
    split_ifs
    · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (selectedPatch_edgeWeight_bounds D.weights _ r).1,hn]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (selectedPatch_edgeWeight_bounds D.weights _ r).2
    · simp
  apply hb.trans_eq
  unfold firstIntegrationFastMajorant
  norm_num [Fin.sum_univ_three,Fin.rev,SelectedPatchSupport.dual]
  ring

/-- An unchanged complement column is its ordinary fast contraction,
and is bounded by exactly the same positive kernel. -/
theorem firstIntegrationFastMajorant_complement_contraction {n t : ℕ}
    (S : SelectedPatchSupport n t) (D : FirstIntegrationCutoff)
    (i : Fin n) (hi : S.patch i = none) (y : ℤ × ℤ) :
    ‖∑ j, selectedPatchMatrix S D.weights j i *
      firstIntegrationFastKernel D (selectedPatchFourierCoord (S.black j)-y)‖ ≤
      firstIntegrationFastMajorant D (selectedPatchFourierCoord (S.black i)-y) := by
  rw [firstIntegrationPatch_column_complement S D.weights i
    (fun j => firstIntegrationFastKernel D (selectedPatchFourierCoord (S.black j)-y)) hi]
  exact firstIntegrationFastMajorant_ordinary_le D _

end TiltedIsing.Impl.RG
