-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardSpatialDecay
public import TiltedIsing.Impl.Reference.ReceivingContractions
import TiltedIsing.Impl.Reference.GMT17PureLocalDerivativeExponent
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 TwoBlock

/-- The signed receiving split on a position word, with the uncontracted
term written as its homogeneous field factor. -/
theorem receivingPointWord_transfer_split (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (j : ℕ) {f m : ℕ} (β : Fin f → Bool × Bool) (y : Slots f m)
    (hW : nativeReceivingVacuum D g L j ≠ 0) :
    nativeReceivingTransfer D g L j (pointWord D L β y) =
      ((nativeDivisor D g j)⁻¹)^(f/2) • pointWord D L β y +
        (nativeSelfContraction D g L j (pointWord D L β y) +
          nativeInteractionInsertion D g L j (pointWord D L β y)) := by
  rw [nativeReceivingTransfer_eq_carry_add_contractions D g L j _ hW]
  rw [rescaleEven_of_mem_exteriorPower]
  unfold pointWord
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree]
  exact Submodule.subset_span (Set.mem_range_self _)

/-- The degree factor from field division and the change of engineering
scale. At positive even degree, a quarter-disc bound on the divisor
leaves a strict margin below the Ward decay ratio. -/
theorem receivingCarry_degreeFactor_le (d : ℂ) (hd : ‖d - 1‖ ≤ 1/4)
    {f : ℕ} (hf : 2 ≤ f) :
    (‖d⁻¹‖ / 2)^ (f/2) ≤ 2/3 ∧ (2/3 : ℝ) < q := by
  have hnorm : (3/4 : ℝ) ≤ ‖d‖ := by
    have h := norm_sub_le d (d - 1)
    rw [show d - (d - 1) = 1 by ring, norm_one] at h
    linarith
  have hbase : ‖d⁻¹‖ / 2 ≤ (2/3 : ℝ) := by
    have hinv : ‖d‖⁻¹ ≤ (4/3 : ℝ) := by
      rw [inv_le_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 4/3)]
      norm_num
      exact hnorm
    rw [norm_inv]
    linarith
  constructor
  · calc
      _ ≤ (2/3 : ℝ)^(f/2) := pow_le_pow_left₀ (by positivity) hbase _
      _ ≤ (2/3 : ℝ)^1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = _ := pow_one _
  · have hq : q = (Real.sqrt 2)⁻¹ := by
      rw [q, Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), Real.sqrt_eq_rpow]
    rw [hq, lt_inv_comm₀ (by norm_num : (0 : ℝ) < 2/3) (by positivity)]
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hp := Real.sqrt_nonneg 2
    norm_num
    nlinarith

end TiltedIsing.Impl.RG.Weak51.WardMerger
