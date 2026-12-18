-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.OverlapGasPairLaw

/-! # Enhanced envelopes for specified full-type collections
the proof of Proposition 6.18 [`prop:sos-conditional-locality`]. The finite products retain each full type and each color.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos.Overlap.TypeGas
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
variable {G : GasTypeCarrier}

/-- The physical activity envelope of a prescribed colored pair. -/
def specifiedPairWeight (z : G.Carrier → NNReal) (p : Family G × Family G) : ℝ :=
  (∏ d ∈ p.1.1,(z d : ℝ)) * ∏ d ∈ p.2.1,(z d : ℝ)

/-- A full-type finite product has exactly the displayed real envelope. -/
theorem ofReal_specifiedPairWeight (z : G.Carrier → NNReal) (p : Family G × Family G) :
    ENNReal.ofReal (specifiedPairWeight z p) =
      (∏ d ∈ p.1.1,(z d : ENNReal)) * ∏ d ∈ p.2.1,(z d : ENNReal) := by
  unfold specifiedPairWeight
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg (fun _ _ => NNReal.coe_nonneg _)),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => NNReal.coe_nonneg _),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => NNReal.coe_nonneg _)]
  simp only [ENNReal.ofReal_coe_nnreal]

/-- Enhancement of a full finite collection factors through its complete
thin cost, without replacing internal histories by a scalar coefficient. -/
theorem enhancedCollectionWeight (z : G.Carrier → NNReal) (q : G.Carrier → ℝ)
    (a : ℝ) (F : Finset G.Carrier) :
    (∏ d ∈ F, (z d : ENNReal) * ENNReal.ofReal (Real.exp (a*q d))) =
      ENNReal.ofReal (Real.exp (a*∑ d ∈ F,q d)) * ∏ d ∈ F,(z d : ENNReal) := by
  rw [Finset.prod_mul_distrib]
  have he : (∏ d ∈ F,ENNReal.ofReal (Real.exp (a*q d))) =
      ENNReal.ofReal (Real.exp (a*∑ d ∈ F,q d)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun d _ => Real.exp_nonneg (a*q d))]
    congr 1
    rw [Finset.mul_sum,Real.exp_sum]
  rw [he,mul_comm]

/-- The two-color enhancement uses the sum of the actual two thin costs. -/
theorem enhancedPairWeight (z : G.Carrier → NNReal) (q : G.Carrier → ℝ)
    (a : ℝ) (p : Family G × Family G) :
    (∏ d ∈ p.1.1, (z d : ENNReal) * ENNReal.ofReal (Real.exp (a*q d))) *
      (∏ d ∈ p.2.1, (z d : ENNReal) * ENNReal.ofReal (Real.exp (a*q d))) =
      ENNReal.ofReal (Real.exp (a*((∑ d ∈ p.1.1,q d)+∑ d ∈ p.2.1,q d))) *
        ENNReal.ofReal (specifiedPairWeight z p) := by
  rw [enhancedCollectionWeight,enhancedCollectionWeight,ofReal_specifiedPairWeight]
  rw [mul_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
  ac_rfl

end
end TiltedIsing.Impl.Sos.Overlap.TypeGas
end
