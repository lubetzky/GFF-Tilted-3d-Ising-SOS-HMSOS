-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.TorusPressureGridCounting
public import TiltedIsing.Impl.Dimers.TorusPressureLogRegularity
import Mathlib.Tactic

/-! # Reciprocal-symbol control from the two simple zeros

§5.1 [`sec:fat-determinant`]. The compact-uniform simple-zero
bounds are applied to a singleton weight family. They give the quantitative
pointwise reciprocal envelope used in the separated-grid logarithmic sums.
-/

public section

open Classical

namespace TiltedIsing.Impl.Dimers

open RG

/-- The existing physical weights in the Euclidean compact-family carrier. -/
@[expose] def pressureWeightCoordinates (w : LiquidHoneycombWeights) : NormalizedLiquidWeight :=
  ⟨(w.a, w.b, w.c), w.a_pos, w.b_pos, w.c_pos, w.a_lt, w.b_lt, w.c_lt, w.max_eq_one⟩

private theorem pressureWeight_symbol (w : LiquidHoneycombWeights) (k : ℝ × ℝ) :
    normalizedLiquidSymbol (pressureWeightCoordinates w) k = kasteleynSymbol w k := rfl

private theorem pressureWeight_root_plus (w : LiquidHoneycombWeights) :
    normalizedLiquidRoot (pressureWeightCoordinates w) true = liquidRootPlus w := rfl

private theorem pressureWeight_root_minus (w : LiquidHoneycombWeights) :
    normalizedLiquidRoot (pressureWeightCoordinates w) false = liquidRootMinus w := rfl

/-- A global reciprocal envelope on the actual source momentum square.
All constants are proved from the fixed liquid weights; no simple-zero or
integrability premise is added. The two positive-distance assumptions only
exclude the two points where the reciprocal envelope is singular. -/
theorem kasteleynReciprocal_le_two_root_envelope (w : LiquidHoneycombWeights) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ k ∈ momentumSquare,
      0 < momentumNorm (k - liquidRootPlus w) →
      0 < momentumNorm (k - liquidRootMinus w) →
      kasteleynSymbol w k ≠ 0 ∧
      ‖(kasteleynSymbol w k)⁻¹‖ ≤ A + B *
        ((momentumNorm (k - liquidRootPlus w))⁻¹ +
          (momentumNorm (k - liquidRootMinus w))⁻¹) := by
  obtain ⟨cSep, cJac, r, cLocal, cAway, _, _, hr, hcLocal, hcAway,
    _, _, hlocal, haway⟩ := fatPattern_uniformSimpleZeroBounds
      {pressureWeightCoordinates w} isCompact_singleton
  refine ⟨cAway⁻¹, cLocal⁻¹, inv_pos.mpr hcAway, inv_pos.mpr hcLocal, ?_⟩
  intro k hk hp hm
  have hloc (s : Bool) (hd : momentumNorm (k - normalizedLiquidRoot (pressureWeightCoordinates w) s) < r) :
      cLocal * momentumNorm (k - normalizedLiquidRoot (pressureWeightCoordinates w) s) ≤
        ‖kasteleynSymbol w k‖ := by
    have h := hlocal (pressureWeightCoordinates w) (Set.mem_singleton _)
      s (k - normalizedLiquidRoot (pressureWeightCoordinates w) s) hd
    simpa only [add_sub_cancel, pressureWeight_symbol] using h
  have hfar (hd : r ≤ min (momentumNorm (k - liquidRootPlus w))
      (momentumNorm (k - liquidRootMinus w))) : cAway ≤ ‖kasteleynSymbol w k‖ := by
    apply haway (pressureWeightCoordinates w) (Set.mem_singleton _) k hk
    simpa only [normalizedLiquidRootDistance, pressureWeight_root_plus,
      pressureWeight_root_minus] using hd
  have hposEnvelope : 0 ≤ (momentumNorm (k - liquidRootPlus w))⁻¹ +
      (momentumNorm (k - liquidRootMinus w))⁻¹ := by positivity
  by_cases hd : r ≤ min (momentumNorm (k - liquidRootPlus w))
      (momentumNorm (k - liquidRootMinus w))
  · have hnorm := hcAway.trans_le (hfar hd)
    refine ⟨norm_pos_iff.mp hnorm, ?_⟩
    rw [norm_inv]
    simpa only [one_div] using (one_div_le_one_div_of_le hcAway (hfar hd)).trans
      (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hcLocal.le) hposEnvelope))
  · have hnear : min (momentumNorm (k - liquidRootPlus w))
        (momentumNorm (k - liquidRootMinus w)) < r := lt_of_not_ge hd
    have hbound : cLocal * min (momentumNorm (k - liquidRootPlus w))
        (momentumNorm (k - liquidRootMinus w)) ≤ ‖kasteleynSymbol w k‖ := by
      rcases le_total (momentumNorm (k - liquidRootPlus w))
          (momentumNorm (k - liquidRootMinus w)) with h | h
      · rw [min_eq_left h] at hnear ⊢
        simpa only [pressureWeight_root_plus] using hloc true (by simpa only [pressureWeight_root_plus] using hnear)
      · rw [min_eq_right h] at hnear ⊢
        simpa only [pressureWeight_root_minus] using hloc false (by simpa only [pressureWeight_root_minus] using hnear)
    have hnorm := (mul_pos hcLocal (lt_min hp hm)).trans_le hbound
    refine ⟨norm_pos_iff.mp hnorm, ?_⟩
    rw [norm_inv]
    have hi := one_div_le_one_div_of_le (mul_pos hcLocal (lt_min hp hm)) hbound
    have hmin : (min (momentumNorm (k - liquidRootPlus w))
        (momentumNorm (k - liquidRootMinus w)))⁻¹ ≤
        (momentumNorm (k - liquidRootPlus w))⁻¹ +
          (momentumNorm (k - liquidRootMinus w))⁻¹ := by
      rcases le_total (momentumNorm (k - liquidRootPlus w))
          (momentumNorm (k - liquidRootMinus w)) with h | h
      · rw [min_eq_left h]
        exact le_add_of_nonneg_right (inv_nonneg.mpr hm.le)
      · rw [min_eq_right h]
        exact le_add_of_nonneg_left (inv_nonneg.mpr hp.le)
    calc
      ‖kasteleynSymbol w k‖⁻¹ ≤ cLocal⁻¹ *
          (min (momentumNorm (k - liquidRootPlus w)) (momentumNorm (k - liquidRootMinus w)))⁻¹ := by
        simpa only [one_div, mul_inv] using hi
      _ ≤ cLocal⁻¹ * ((momentumNorm (k - liquidRootPlus w))⁻¹ +
          (momentumNorm (k - liquidRootMinus w))⁻¹) :=
        mul_le_mul_of_nonneg_left hmin (inv_nonneg.mpr hcLocal.le)
      _ ≤ _ := le_add_of_nonneg_left (inv_nonneg.mpr hcAway.le)

end TiltedIsing.Impl.Dimers
