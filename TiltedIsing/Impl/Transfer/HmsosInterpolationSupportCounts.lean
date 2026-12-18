-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeCentering
public import TiltedIsing.Impl.Transfer.HmsosScalarResidualStationarity

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic

/-! # Compact support cell counts for scalar interpolation

The near/far covariance split needs only an `O(k²)` support cover and the fact that each site
has at most `|D|` partners at a displacement in a fixed finite set `D`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Lozenge

/-- A fixed compact-box cover has quadratic cardinality at scale `n+1`. -/
theorem hmsosInterpolationSupportCover_card_bound (R n : ℕ) :
    ((coordinateChangeSupportCellCover R (n + 1)).card : ℝ) ≤
      (((2 * R + 3 : ℕ) : ℝ) ^ 2) * (n + 1 : ℝ) ^ 2 := by
  have hk : 1 ≤ n + 1 := by omega
  have h := coordinateChangeSupportCellCover_card_bound R (n + 1) hk
  have h' : ((coordinateChangeSupportCellCover R (n + 1)).card : ℝ) ≤
      (((2 * R + 3 : ℕ) : ℝ) * (n + 1 : ℝ)) ^ 2 := by
    exact_mod_cast h
  calc
    ((coordinateChangeSupportCellCover R (n + 1)).card : ℝ) ≤
        (((2 * R + 3 : ℕ) : ℝ) * (n + 1 : ℝ)) ^ 2 := h'
    _ = (((2 * R + 3 : ℕ) : ℝ) ^ 2) * (n + 1 : ℝ) ^ 2 := by ring

/-- Among pairs from a finite support cover, only `|D|` displacements per first site are
within a fixed finite displacement set `D`. -/
theorem hmsosInterpolationSupportCover_nearPairCount
    (R n : ℕ) (D : Finset HexCoord) :
    (((coordinateChangeSupportCellCover R (n + 1)).product
          (coordinateChangeSupportCellCover R (n + 1))).filter
        (fun p => p.2 - p.1 ∈ D)).card ≤
      (D.card : ℝ) * (((2 * R + 3 : ℕ) : ℝ) ^ 2) * (n + 1 : ℝ) ^ 2 := by
  classical
  let S := coordinateChangeSupportCellCover R (n + 1)
  let P := (S.product S).filter (fun p => p.2 - p.1 ∈ D)
  let encode : HexCoord × HexCoord → HexCoord × HexCoord := fun p => (p.1, p.2 - p.1)
  have hsubset : P.image encode ⊆ S.product D := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hp, hD⟩
    exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp hp).1, hD⟩
  have hinj : Set.InjOn encode P := by
    intro p hp q hq heq
    change (p.1, p.2 - p.1) = (q.1, q.2 - q.1) at heq
    rcases Prod.mk.inj heq with ⟨hfirst, hdiff⟩
    apply Prod.ext
    · exact hfirst
    · rw [hfirst] at hdiff
      simpa using congrArg (fun v : HexCoord => v + p.1) hdiff
  have hcardP : (P.card : ℝ) ≤ (S.card : ℝ) * (D.card : ℝ) := by
    have hcardImage : (P.image encode).card = P.card :=
      Finset.card_image_of_injOn hinj
    have hle := Finset.card_le_card hsubset
    have hcardP' : P.card ≤ S.card * D.card := by
      calc
        P.card = (P.image encode).card := hcardImage.symm
        _ ≤ (S.product D).card := hle
        _ = S.card * D.card := Finset.card_product S D
    exact_mod_cast hcardP'
  have hS := hmsosInterpolationSupportCover_card_bound R n
  change (P.card : ℝ) ≤
    (D.card : ℝ) * (((2 * R + 3 : ℕ) : ℝ) ^ 2) * (n + 1 : ℝ) ^ 2
  calc
    (P.card : ℝ) ≤ (S.card : ℝ) * (D.card : ℝ) := hcardP
    _ ≤ ((((2 * R + 3 : ℕ) : ℝ) ^ 2) * (n + 1 : ℝ) ^ 2) * (D.card : ℝ) :=
      mul_le_mul_of_nonneg_right hS (Nat.cast_nonneg _)
    _ = (D.card : ℝ) * (((2 * R + 3 : ℕ) : ℝ) ^ 2) * (n + 1 : ℝ) ^ 2 := by ring

/-- The actual centered cell residual, weighted by the sampled test values on a compact support
cover, has a scalar finite-sum average converging to zero in probability. This is the finite
scalar Chebyshev route for the interpolation bridge (the proof of Theorem 5.58 [`thm:dimer-height-gff`]). -/
theorem hmsosInterpolationActualResidualAverage_tendstoInMeasure
    (L : StationaryErgodicLozengeLaw) (hMix : HmsosMixingLozengeLaw L)
    (R : ℕ) (F : DiagonalPoint → ℝ) (W : ℝ) (hW : 0 ≤ W)
    (hF : ∀ t, |F t| ≤ W) :
    TendstoInMeasure L.measure
      (fun n M => hmsosFiniteScalarResidualAverage
        (fun m => coordinateChangeSupportCellCover R (m + 1))
        (fun m x => F (coordinateChangeRescale ((m + 1 : ℕ) : ℝ)
          (diagonalPointOfHexCoord x)))
        (fun x M => hmsosScalarActualCellResidualCentered L M x) n M)
      Filter.atTop (fun _ => 0) := by
  let S : ℕ → Finset HexCoord := fun m => coordinateChangeSupportCellCover R (m + 1)
  let w : ℕ → HexCoord → ℝ := fun m x =>
    F (coordinateChangeRescale ((m + 1 : ℕ) : ℝ) (diagonalPointOfHexCoord x))
  have hweight : ∀ n x, x ∈ S n → |w n x| ≤ W := by
    intro n x hx
    exact hF _
  have hcard : ∀ n, ((S n).card : ℝ) ≤
      (((2 * R + 3 : ℕ) : ℝ) ^ 2) * (n + 1 : ℝ) ^ 2 := by
    intro n
    simpa [S] using hmsosInterpolationSupportCover_card_bound R n
  have hcard' : ∀ n, ((S n).card : ℝ) ≤
      (((2 * R + 3 : ℕ) : ℝ) ^ 2) * (n + 1 : ℝ) ^ 2 := by
    intro n
    exact hmsosInterpolationSupportCover_card_bound R n
  have hnear'' : ∀ D : Finset HexCoord, ∃ CD : ℝ, 0 ≤ CD ∧
      ∀ n, (((S n).product (S n)).filter (fun p => p.2 - p.1 ∈ D)).card ≤
        CD * (n + 1 : ℝ) ^ 2 := by
    intro D
    let CD := (D.card : ℝ) * (((2 * R + 3 : ℕ) : ℝ) ^ 2)
    refine ⟨CD, by dsimp [CD]; positivity, ?_⟩
    intro n
    simpa [S, CD, mul_assoc] using hmsosInterpolationSupportCover_nearPairCount R n D
  have hmain := hmsosScalarActualCellResidualAverage_tendstoInMeasure
    L hMix S w W (((2 * R + 3 : ℕ) : ℝ) ^ 2) hW (by positivity)
    hweight hcard' hnear''
  simpa [S, w] using hmain

end TiltedIsing.Impl.Transfer

end
