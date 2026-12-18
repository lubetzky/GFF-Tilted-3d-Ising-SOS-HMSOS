-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.EntropyTorusGrid
public import TiltedIsing.Impl.Dimers.EntropyTorusGibbs
public import TiltedIsing.External.Defs.LiquidHoneycombWeights
import Mathlib.Tactic

/-!
# Entropy bounds from the finite square-grid cover

The `(n+3) × (n+3)` quotient grid is covered by full `L × L` squares and a boundary
remainder of size at most `2(n+3)L` (the proof of Lemma 5.3 [`lem:entropy-patch`]). These lemmas convert that cover into
a finite-volume entropy estimate.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.RG

/-- The entropy of each translated tile agrees with that of the origin rectangle. -/
theorem squareTorusGridBlockEntropy_eq_rect (n L : ℕ) (hL : 0 < L)
    (w : LiquidHoneycombWeights) (i j : Fin ((n + 3) / L)) :
    squareTorusRecordEntropy n w (squareTorusGridBlock n L hL i j) =
      squareTorusRecordEntropy n w (squareTorusRectBlock n L) := by
  rw [squareTorusGridBlock_eq_translateRect]
  exact squareTorusRecordEntropy_translate n w (squareTorusRectBlock n L)
    (-squareTorusGridOffset n L i j)

/-- Finite-grid upper bound, retaining the boundary strip error explicitly. -/
theorem squareTorusEntropyPerCell_le_gridBlock (n L : ℕ) (hL : 0 < L)
    (w : LiquidHoneycombWeights) :
    squareTorusEntropyPerCell n w ≤
      squareTorusRecordEntropy n w (squareTorusRectBlock n L) / (L : ℝ)^2 +
        (2 * (L : ℝ) / (n + 3 : ℝ)) * Real.log 3 := by
  classical
  let q := (n + 3) / L
  let I : Finset (Fin q × Fin q) := Finset.univ
  let B : Fin q × Fin q → Finset (HexCoord ⧸ squareHoneycombPeriod n) :=
    fun ij => squareTorusGridBlock n L hL ij.1 ij.2
  let R := squareTorusGridRemainder n L hL
  have hcover : I.biUnion B ∪ R = Finset.univ := by
    simpa [I, B, R, q, squareTorusGridBlockUnion] using
      squareTorusGrid_cover n L hL
  have htrans : ∀ ij ∈ I,
      squareTorusRecordEntropy n w (B ij) =
        squareTorusRecordEntropy n w (squareTorusRectBlock n L) := by
    intro ij hij
    exact squareTorusGridBlockEntropy_eq_rect n L hL w ij.1 ij.2
  have hcoverEntropy := squareTorusMatchingEntropy_le_repeatedBlockCover n w
    I B R hcover (squareTorusRecordEntropy n w (squareTorusRectBlock n L)) htrans
  have hrem := squareTorusGridRemainder_card_le n L hL
  have hcard := squareTorusCoordinate_card n
  have hqL : q * L ≤ n + 3 := by
    dsimp [q]
    exact Nat.div_mul_le_self _ _
  have hqLreal : (q : ℝ) * L ≤ (n + 3 : ℝ) := by
    exact_mod_cast hqL
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hmpos : (0 : ℝ) < n + 3 := by positivity
  have hlognonneg : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hrectnonneg : 0 ≤ squareTorusRecordEntropy n w (squareTorusRectBlock n L) := by
    unfold squareTorusRecordEntropy
    exact shannonEntropy_nonneg ((squareTorusMatchingRealMass_probability n w).push _)
  have hqcoef : (q : ℝ)^2 / (n + 3 : ℝ)^2 ≤ 1 / (L : ℝ)^2 := by
    have hsq : ((q : ℝ) * L)^2 ≤ (n + 3 : ℝ)^2 := by
      exact (sq_le_sq₀ (by positivity) (by positivity)).2 hqLreal
    rw [div_le_div_iff₀ (sq_pos_of_pos hmpos) (sq_pos_of_pos hLpos)]
    nlinarith [hsq]
  have hremreal : (R.card : ℝ) ≤ 2 * (n + 3 : ℝ) * L := by
    exact_mod_cast hrem
  have hnum :
      (q : ℝ)^2 * squareTorusRecordEntropy n w (squareTorusRectBlock n L) +
          (R.card : ℝ) * Real.log 3 ≤
        (n + 3 : ℝ)^2 *
          (squareTorusRecordEntropy n w (squareTorusRectBlock n L) / (L : ℝ)^2 +
            (2 * (L : ℝ) / (n + 3 : ℝ)) * Real.log 3) := by
    have hfirst := mul_le_mul_of_nonneg_right hqcoef hrectnonneg
    have hsecond : (R.card : ℝ) * Real.log 3 ≤
        (n + 3 : ℝ)^2 * ((2 * (L : ℝ) / (n + 3 : ℝ)) * Real.log 3) := by
      calc
        (R.card : ℝ) * Real.log 3 ≤
            (2 * (n + 3 : ℝ) * L) * Real.log 3 :=
          mul_le_mul_of_nonneg_right hremreal hlognonneg
        _ = (n + 3 : ℝ)^2 *
            ((2 * (L : ℝ) / (n + 3 : ℝ)) * Real.log 3) := by
          field_simp [ne_of_gt hmpos]
    have hfirst' : (q : ℝ)^2 * squareTorusRecordEntropy n w
        (squareTorusRectBlock n L) ≤
        (n + 3 : ℝ)^2 * (squareTorusRecordEntropy n w
          (squareTorusRectBlock n L) / (L : ℝ)^2) := by
      have hcoef' : (q : ℝ)^2 * (L : ℝ)^2 ≤ (n + 3 : ℝ)^2 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hmpos) (sq_pos_of_pos hLpos)] at hqcoef
        nlinarith [hqcoef]
      have hnonneg : 0 ≤ squareTorusRecordEntropy n w
          (squareTorusRectBlock n L) / (L : ℝ)^2 :=
        div_nonneg hrectnonneg (sq_nonneg _)
      calc
        (q : ℝ)^2 * squareTorusRecordEntropy n w (squareTorusRectBlock n L) =
            ((q : ℝ)^2 * (L : ℝ)^2) *
              (squareTorusRecordEntropy n w (squareTorusRectBlock n L) / (L : ℝ)^2) := by
                field_simp [ne_of_gt hLpos]
        _ ≤ (n + 3 : ℝ)^2 *
            (squareTorusRecordEntropy n w (squareTorusRectBlock n L) / (L : ℝ)^2) :=
          mul_le_mul_of_nonneg_right hcoef' hnonneg
    nlinarith [hfirst', hsecond]
  have hentropy := hcoverEntropy
  unfold squareTorusEntropyPerCell
  rw [hcard]
  simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
  have hqcard : (I.card : ℝ) = (q : ℝ)^2 := by
    simp [I, Fintype.card_prod, pow_two]
  rw [hqcard] at hentropy
  apply (div_le_iff₀ (sq_pos_of_pos hmpos)).2
  simpa [B, R, mul_comm, mul_left_comm, mul_assoc] using hentropy.trans hnum

end TiltedIsing.Impl.Dimers

end
