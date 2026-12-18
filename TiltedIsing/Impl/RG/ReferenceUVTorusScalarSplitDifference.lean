-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarProductDifferenceMass
import TiltedIsing.Impl.RG.ReferenceUVTorusProjectionNorm
import Mathlib.Tactic

/-! # Cutoff subtraction in the actual smoothed two-source product -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The weighted difference between the two actual smoothed scalar
families, retaining the cancellation between the two cutoffs. -/
@[expose] noncomputable def referenceUV_torusSmoothedScalarDifferenceOrderMass
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ)
    (n p : ℕ) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (κ : ℝ) : ℝ≥0∞ :=
  ∑ χ : Fin 2 → Bool, ∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z
    ∂(referenceUV_torusSmoothedScalarCoefficient r L hL M h n v hv χ (.inr 1) -
      referenceUV_torusSmoothedScalarCoefficient r L hL M h p v hv χ (.inr 1)).variation

private theorem differenceTerm_le_orderMass
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ)
    (n p : ℕ) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (κ : ℝ)
    (χ : Fin 2 → Bool) :
    (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z
      ∂(referenceUV_torusSmoothedScalarCoefficient r L hL M h n v hv χ (.inr 1) -
        referenceUV_torusSmoothedScalarCoefficient r L hL M h p v hv χ (.inr 1)).variation) ≤
      referenceUV_torusSmoothedScalarDifferenceOrderMass r L hL M h n p v hv κ := by
  let F (c : Fin 2 → Bool) := ∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z
    ∂(referenceUV_torusSmoothedScalarCoefficient r L hL M h n v hv c (.inr 1) -
      referenceUV_torusSmoothedScalarCoefficient r L hL M h p v hv c (.inr 1)).variation
  change F χ ≤ ∑ c, F c
  exact Finset.single_le_sum (f := F) (fun _ _ => zero_le) (Finset.mem_univ χ)

private theorem scalarSplitTerm_finite
    (r k : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ)
    (n : ℕ) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin 2 → Bool) (α : Fin 0 → Bool × Bool) (j : Fin 0 ⊕ Fin 2) :
    IsFiniteMeasure (referenceUV_torusPinnedSourceSplitTerm (f₁ := 0) (f₂ := 0) (q₁ := 1)
      (q₂ := 1) r k L hL M h n v χ α j).variation := by
  unfold referenceUV_torusPinnedSourceSplitTerm
  have := referenceUV_torusCoefficient_finiteVariation (r := k) L hL v
    (referenceUV_appendMarkedColor (χ ∘ (Fin.castAdd 1 : Fin 1 → Fin 2)) true)
    (α ∘ (Fin.castAdd 0 : Fin 0 → Fin 0)) M h n (.inr (Fin.last 1))
  have := referenceUV_torusCoefficient_finiteVariation (r := r-k) L hL v
    (referenceUV_appendMarkedColor (χ ∘ (Fin.natAdd 1 : Fin 1 → Fin 2)) false)
    (α ∘ (Fin.natAdd 0 : Fin 0 → Fin 0)) M h n (.inr (Fin.last 1))
  exact referenceUV_torusScalarProduct_finiteVariation L v hv j _ _

set_option backward.isDefEq.respectTransparency false in
/-- Subtracting the two signed projected scalar products gives one
difference at a time in the order convolution. -/
theorem referenceUV_torusScalarSplitProduct_smoothedDifference_le
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n p : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (χ : Fin 2 → Bool) (α : Fin 0 → Bool × Bool) (j : Fin 0 ⊕ Fin 2) :
    letI := referenceUV_torusContinuousDensity_finiteVariation L v hv
    let S := referenceUV_torusScalarSmoothDisplacement L (volume.withDensityᵥ v)
    let w := referenceUV_torusScalarEdgeWeight L κ
    let y (n k : ℕ) := referenceUV_torusSmoothedScalarOrderMass k L hL M h n v hv κ
    let d (k : ℕ) := referenceUV_torusSmoothedScalarDifferenceOrderMass k L hL M h n p v hv κ
    let P (n : ℕ) := referenceUV_torusPinnedSourceSplitProduct (f₁ := 0) (f₂ := 0)
      (q₁ := 1) (q₂ := 1) r L hL M h n v χ α j
    (∫⁻ z, w z ∂(S (P n-P p)).variation) ≤
      ∑ k ∈ Finset.range (r+1), (d k * y n (r-k) + y p k * d (r-k)) := by
  classical
  intro S w y d P
  let K := Finset.range (r+1)
  let R (n k : ℕ) := referenceUV_torusPinnedSourceSplitTerm (f₁ := 0) (f₂ := 0)
    (q₁ := 1) (q₂ := 1) r k L hL M h n v
  let W c b a := ∑ k ∈ K, (R n k c b a-R p k c b a)
  let E := ∑ k ∈ K, (d k*y n (r-k)+y p k*d (r-k))
  have hf c b a : IsFiniteMeasure (W c b a).variation := by
    let U k := R n k c b a-R p k c b a
    have hu k : IsFiniteMeasure (U k).variation := by
      have := scalarSplitTerm_finite r k L hL M h n v hv c b a
      have := scalarSplitTerm_finite r k L hL M h p v hv c b a
      exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
    have : IsFiniteMeasure (∑ k ∈ K, (U k).variation) := by
      constructor
      rw [Measure.finsetSum_apply]
      exact ENNReal.sum_lt_top.mpr fun k _ => (hu k).measure_univ_lt_top
    exact isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le K U)
  have he : referenceUV_symmetrizeCoefficient W χ α j = P n-P p := by
    unfold W P referenceUV_torusPinnedSourceSplitProduct
    simp_rw [Finset.sum_sub_distrib]
    exact referenceUV_symmetrizeCoefficient_sub _ _ χ α j
  have hW c b a : (∫⁻ z, w z ∂(S (W c b a)).variation) ≤ E := by
    unfold W
    rw [map_sum]
    apply (lintegral_mono' (VectorMeasure.variation_finsetSum_le _ _) le_rfl).trans
    rw [lintegral_finsetSum_measure]
    apply Finset.sum_le_sum
    intro k _
    let χ₁ := referenceUV_appendMarkedColor (c ∘ (Fin.castAdd 1 : Fin 1 → Fin 2)) true
    let χ₂ := referenceUV_appendMarkedColor (c ∘ (Fin.natAdd 1 : Fin 1 → Fin 2)) false
    let β : Fin 0 → Bool × Bool := Fin.elim0
    let U (n : ℕ) := referenceUV_torusCoefficient (r := k) L hL v χ₁ β M h n (.inr 1)
    let V (n : ℕ) := referenceUV_torusCoefficient (r := r-k) L hL v χ₂ β M h n (.inr 1)
    let B := referenceUV_torusSourceProductPinned (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1) L v a
    have hR (i : ℕ) : R i k c b a = B (U i) (V i) := by
      unfold R B U V referenceUV_torusPinnedSourceSplitTerm
      rw [show b ∘ (Fin.castAdd 0 : Fin 0 → Fin 0) = β from Subsingleton.elim _ _,
        show b ∘ (Fin.natAdd 0 : Fin 0 → Fin 0) = β from Subsingleton.elim _ _]
      rfl
    rw [hR, hR]
    have hu i : IsFiniteMeasure (U i).variation :=
      referenceUV_torusCoefficient_finiteVariation (r := k) L hL v χ₁ β M h i _
    have hv' i : IsFiniteMeasure (V i).variation :=
      referenceUV_torusCoefficient_finiteVariation (r := r-k) L hL v χ₂ β M h i _
    have hU i : ∀ᵐ x ∂(U i).variation, x (.inr 1) = 0 :=
      referenceUV_torusCoefficient_anchor_eq_zero_ae (r := k) L hL v hv χ₁ β M h i _
    have hV i : ∀ᵐ x ∂(V i).variation, x (.inr 1) = 0 :=
      referenceUV_torusCoefficient_anchor_eq_zero_ae (r := r-k) L hL v hv χ₂ β M h i _
    have hh := referenceUV_torusSmoothedScalarSourceProduct_difference_le L κ hκ v hv hev a
      (U n) (U p) (V n) (V p) (hU n) (hU p) (hV n) (hV p)
    dsimp only at hh
    refine hh.trans (add_le_add (mul_le_mul' ?_ ?_) (mul_le_mul' ?_ ?_))
    · rw [map_sub]
      exact differenceTerm_le_orderMass k L hL M h n p v hv κ χ₁
    · exact referenceUV_torusSmoothedScalarCoefficient_variation_le_orderMass
        (r-k) L hL M h n v hv κ χ₂ (.inr 1)
    · exact referenceUV_torusSmoothedScalarCoefficient_variation_le_orderMass
        k L hL M h p v hv κ χ₁ (.inr 1)
    · rw [map_sub]
      exact differenceTerm_le_orderMass (r-k) L hL M h n p v hv κ χ₂
  haveI := referenceUV_torusContinuousDensity_finiteVariation L v hv
  rw [← he]
  refine (referenceUV_torusScalarSmoothDisplacement_project_le L κ v hv hev W hf χ α j).trans ?_
  calc
    _ ≤ ‖((2 : ℂ)⁻¹)‖ₑ * ∑ _ : Equiv.Perm (Fin 0), ∑ _ : Equiv.Perm (Fin 2), E :=
      mul_le_mul' le_rfl (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hW _ _ _)
    _ = E := by
      have hc : ‖(2 : ℂ)‖ₑ = 2 := by rw [← ofReal_norm, Complex.norm_two]; norm_num
      rw [enorm_inv (by norm_num), hc]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        Nat.factorial_zero, one_nsmul, Nat.factorial_two, nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_one, one_mul, mul_one]
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

end TiltedIsing.Impl.RG
