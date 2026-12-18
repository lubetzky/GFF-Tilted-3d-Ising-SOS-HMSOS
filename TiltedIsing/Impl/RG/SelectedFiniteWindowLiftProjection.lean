-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowLiftProofs
import TiltedIsing.Impl.RG.ReferenceUVTorusFamilyReanchor
import TiltedIsing.Impl.RG.ReferenceUVTorusLabeledTracePinning
import TiltedIsing.Impl.RG.ReferenceUVTorusProductReanchor

/-! # Signed projection of the averaged finite-window lift -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

private theorem wrapped_averagedTreeLift (w : Window) (r : ℕ) {f q : ℕ}
    (η : Fin q → Bool) (β : Fin f → Bool × Bool) (j : Slots f q)
    (hL : 1 ≤ w.L) (hf : Even f) [Fact (0 < w.L)]
    (hpin : ∀ k, referenceUV_wrappedCoefficientReanchor w.L j (ordered w r η β k) =
      referenceUV_wrappedCoefficientReanchor w.L j (ordered w r η β j)) :
    referenceUV_wrappedCoefficientReanchor w.L j
      (((f+q : ℕ) : ℂ)⁻¹ • ∑ k : Slots f q,
        (treeLift w.L k (referenceUV_wrappedCoefficientReanchor w.L k
          (ordered w r η β k))).map (referenceUV_reanchor j)) =
      referenceUV_wrappedCoefficientReanchor w.L j (ordered w r η β j) := by
  classical
  let T (k : Slots f q) := referenceUV_wrappedCoefficientReanchor w.L k (ordered w r η β k)
  have hterm (k : Slots f q) :
      referenceUV_wrappedCoefficientReanchor w.L j
        ((treeLift w.L k (T k)).map (referenceUV_reanchor j)) = T j := by
    rw [referenceUV_wrappedCoefficientReanchor_map_reanchor w.L j j,
      ← referenceUV_wrappedCoefficientReanchor_comp_of_even w.L hf k j]
    haveI : IsFiniteMeasure (T k).variation := by
      letI := ordered_finiteVariation w r η β k hL
      constructor
      exact (referenceUV_wrappedCoefficientReanchor_variation_le w.L k (ordered w r η β k)
        Set.univ).trans_lt (measure_lt_top _ _)
    rw [treeLift_wrappedProjection_of_finiteVariation w.L hf k (T k)]
    dsimp only [T]
    rw [
      referenceUV_wrappedCoefficientReanchor_comp_of_even w.L hf k k,
      referenceUV_wrappedCoefficientReanchor_comp_of_even w.L hf k j]
    exact hpin k
  have hcard : (f+q : ℕ) ≠ 0 := by
    letI : Nonempty (Slots f q) := ⟨j⟩
    simpa only [ne_eq, Fintype.card_sum, Fintype.card_fin] using
      (Fintype.card_pos.ne' : Fintype.card (Slots f q) ≠ 0)
  have hc : ((f+q : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
  change referenceUV_wrappedCoefficientReanchor w.L j
    (((f+q : ℕ) : ℂ)⁻¹ • ∑ k, (treeLift w.L k (T k)).map (referenceUV_reanchor j)) = T j
  simp only [referenceUV_wrappedCoefficientReanchor_smul, map_sum, hterm,
    Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← mul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Signed wrapping recovers the finite-window coefficient after both the average over
tree pins and the fermion and source permutation averages. -/
theorem finiteWindow_lift_wrappedProjection_of_ordered_pin (w : Window) (r : ℕ) {f q : ℕ}
    (η : Fin q → Bool) (β : Fin f → Bool × Bool) (o : Slots f q)
    (hL : 1 ≤ w.L) (hf : Even f) [Fact (0 < w.L)]
    (hpin : ∀ (η : Fin q → Bool) (β : Fin f → Bool × Bool) (j k : Slots f q), referenceUV_wrappedCoefficientReanchor w.L j (ordered w r η β k) =
      referenceUV_wrappedCoefficientReanchor w.L j (ordered w r η β j)) :
    referenceUV_wrappedCoefficientReanchor w.L o (lift w r η β o).plane =
      (lift w r η β o).torus := by
  classical
  simp only [lift, referenceUV_symmetrizeCoefficient,
    referenceUV_wrappedCoefficientReanchor_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
  rw [referenceUV_wrappedMeasure_map_permutations w.L o p t, wrapped_averagedTreeLift w r _ _ _ hL hf (hpin _ _ _)]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
