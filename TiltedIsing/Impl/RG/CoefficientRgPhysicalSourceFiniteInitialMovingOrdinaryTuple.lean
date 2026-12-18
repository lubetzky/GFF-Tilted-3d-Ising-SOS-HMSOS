-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingReservedSeries
public import TiltedIsing.Impl.RG.TorusFirstTreesMarkedSummation

/-! # A specified ordinary input in the physical moving derivative majorant -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge
open scoped ENNReal

/-- If the tuple contains an ordinary interaction input, increasing all
ordinary activities by a factor at least one pays that factor once in
the tuple weight. The geometry and free-source factors are the same.
This allows the rooted sum of the ordinary part of the derivative to
use the small thin/fat rate (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem torusFirstTrees_movingTupleWeight_mul_le_of_ordinary
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {r : ℕ}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (A : RGTorusEdgeOrbit T → ℂ)
    (a : RGTorusPattern T → ℝ≥0∞) (K scale : ℝ≥0∞) (hscale : 1 ≤ scale)
    (k : QuotientHexVertex (rgPeriodLattice T.basis) →
      QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (p : Fin (r+1) → TorusFirstTreesInput T F)
    (j : Fin (r+1)) (P : RGTorusPattern T) (hj : p j = Sum.inl P) :
    scale * firstTreePatternTupleWeight torusFirstTreesInputSupport
      (torusFirstTreesCombinedActivity w y A a K) k p ≤
      firstTreePatternTupleWeight torusFirstTreesInputSupport
        (torusFirstTreesCombinedActivity w y A (fun Q => scale * a Q) K) k p := by
  let old := torusFirstTreesCombinedActivity (F := F) w y A a K
  let scaled := torusFirstTreesCombinedActivity (F := F) w y A (fun Q => scale * a Q) K
  have hle (x : TorusFirstTreesInput T F) : old x ≤ scaled x := by
    cases x with
    | inl Q => exact (one_mul (a Q)).symm.le.trans (mul_le_mul_of_nonneg_right hscale bot_le)
    | inr e => exact le_rfl
  have hj' : scale * old (p j) = scaled (p j) := by
    rw [hj]
    rfl
  have hprod : scale * (∏ i, old (p i)) ≤ ∏ i, scaled (p i) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => old (p i)) (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun i => scaled (p i)) (Finset.mem_univ j),
      ← mul_assoc, hj']
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod' fun i _ => hle (p i)) bot_le
  change scale * firstTreePatternTupleWeight torusFirstTreesInputSupport old k p ≤
    firstTreePatternTupleWeight torusFirstTreesInputSupport scaled k p
  unfold firstTreePatternTupleWeight
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro R _
  unfold firstTreePatternUnrootedTerm
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hprod bot_le

/-- The amplified ordinary activity controls the entire rooted sum of
terms containing at least one interaction input. The pin profile and
logarithmic factorial are unchanged (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem torusFirstTrees_movingOrdinaryMarkedSeries_mul_le_of_scaledRooted
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (A : RGTorusEdgeOrbit T → ℂ)
    (a : RGTorusPattern T → ℝ≥0∞) (K scale : ℝ≥0∞) (hscale : 1 ≤ scale)
    (k : QuotientHexVertex (rgPeriodLattice T.basis) →
      QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (hk : ∀ x y, k x y = k y x)
    (leg : QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (B H : ℝ≥0∞) (hB : B ≠ ⊤) (hH : H ≠ ⊤) (hleg : (∑' z, leg z) ≤ H)
    (mass : FirstTreeInputTupleIndex (TorusFirstTreesInput T F) → ℝ≥0∞) :
    let support := torusFirstTreesInputSupport (T := T) (F := F)
    let activity := torusFirstTreesCombinedActivity (F := F) w y A a K
    let scaled := torusFirstTreesCombinedActivity (F := F) w y A (fun Q => scale * a Q) K
    (∀ z, firstTreePatternSeries support scaled k z ≤ B) →
    (∀ (r : ℕ) (p : Fin (r+1) → TorusFirstTreesInput T F),
      mass ⟨r, p⟩ ≤ firstTreePatternTupleWeight support activity k p *
        ∑ j, ∑ x ∈ support (p j), leg x) →
    scale * (∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F),
      if ∃ j P, i.2 j = Sum.inl P then mass i / ((i.1+1).factorial : ℝ≥0∞) else 0) ≤ B * H := by
  intro support activity scaled hroot htuple
  let I := FirstTreeInputTupleIndex (TorusFirstTreesInput T F)
  let ordinary (i : I) := ∃ j P, i.2 j = Sum.inl P
  let f (i : I) := if ordinary i then scale * mass i else 0
  have hf (r : ℕ) (p : Fin (r+1) → TorusFirstTreesInput T F) :
      f ⟨r,p⟩ ≤ firstTreePatternTupleWeight support scaled k p * ∑ j, ∑ x ∈ support (p j), leg x := by
    dsimp only [f, ordinary]
    split_ifs with h
    · obtain ⟨j, P, hj⟩ := h
      have hs := torusFirstTrees_movingTupleWeight_mul_le_of_ordinary w y A a K scale hscale k p j P hj
      calc
        _ ≤ scale * (firstTreePatternTupleWeight support activity k p *
          ∑ j, ∑ x ∈ support (p j), leg x) := mul_le_mul_of_nonneg_left (htuple r p) bot_le
        _ = (scale * firstTreePatternTupleWeight support activity k p) *
          ∑ j, ∑ x ∈ support (p j), leg x := (mul_assoc _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hs bot_le
    · exact bot_le
  refine le_trans ?_ (torusFirstTrees_absoluteMarkedMassSeries_le_of_tupleBound
    scaled k hk leg B H hB hH hleg hroot f hf).1
  rw [← ENNReal.tsum_mul_left]
  apply le_of_eq
  apply tsum_congr
  intro i
  dsimp only [f, ordinary]
  split_ifs <;> simp [div_eq_mul_inv, mul_assoc]

end TiltedIsing.Impl.RG
