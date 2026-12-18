-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksEndpointCoefficient
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesFlavorCounting
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSupportCounting

/-! # Recovering support sums from ordered field tuples -/

public section

namespace TiltedIsing.Impl.RG.P188

open Packet3
open scoped ENNReal BigOperators

/-- The field ordering factorial cancels after lifting a spatial
support to ordered, reflected Fermi-labelled field positions.
Only the two Fermi choices per original occurrence cost degree reserve. -/
theorem orderedSupport_tsum_le (n : ℕ) (c : Pos)
    (B : Finset FieldOccurrence → ℝ≥0∞) :
    (∑' (l : Fin n → Fin 4) (x : Fin n → Pt),
      let v := initialEndpoint_originalTuple l (fun i => -x i)
      if Function.Injective v then
        ENNReal.ofReal ((c.val / 2) ^ n / (n.factorial : ℝ)) *
          B (Finset.univ.image v) else 0) ≤
    ∑' S : Finset FieldOccurrence, if S.card = n then ENNReal.ofReal (c.val ^ n) * B S else 0 := by
  classical
  let b (v : Fin n → FieldOccurrence) := if Function.Injective v then
    ENNReal.ofReal ((c.val / 2) ^ n / (n.factorial : ℝ)) * B (Finset.univ.image v) else 0
  have hpos : (0 : ℝ) ≤ c.val / 2 := by positivity [c.property]
  calc
    _ = ∑' (l : Fin n → Fin 4) (x : Fin n → Pt), b (initialEndpoint_originalTuple l x) := by
      apply tsum_congr
      intro l
      let E : (Fin n → Pt) ≃ (Fin n → Pt) :=
        ⟨fun x i => -x i, fun x i => -x i, fun x => funext fun i => neg_neg _, fun x => funext fun i => neg_neg _⟩
      exact E.tsum_eq (fun x => b (initialEndpoint_originalTuple l x))
    _ ≤ (2 : ℝ≥0∞)^n * ∑' v : Fin n → FieldOccurrence, b v :=
      initialEndpoint_flavor_tsum_le n b
    _ = (2 : ℝ≥0∞)^n * ((n.factorial : ℝ≥0∞) *
          ∑' S : Finset FieldOccurrence, if S.card = n then
            ENNReal.ofReal ((c.val / 2) ^ n / (n.factorial : ℝ)) * B S else 0) := by
      congr 1
      convert initialEndpoint_injectiveTuple_tsum n
        (fun S => ENNReal.ofReal ((c.val / 2) ^ n / (n.factorial : ℝ)) * B S) using 1
      apply tsum_congr
      intro v
      by_cases hv : Function.Injective v
      · simp only [b, hv, ite_true]
        congr 2
        ext x
        simp only [Finset.mem_image]
      · simp [b, hv]
    _ = _ := by
      simp only [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro S
      split_ifs
      · rw [← mul_assoc, ← mul_assoc]
        congr 1
        have ht : ENNReal.ofReal 2 = 2 := by norm_num
        rw [← ENNReal.ofReal_natCast n.factorial, ← ht,
          ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [div_pow]
        field_simp
      · simp

end TiltedIsing.Impl.RG.P188
