-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarTestProduct
public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarSplitDifference
import TiltedIsing.Impl.RG.ReferenceUVTorusProjectionNorm
import TiltedIsing.Impl.RG.ReferenceUVTorusActualScalarProduct
import TiltedIsing.Impl.RG.ReferenceUVTorusProjectedPairing
import Mathlib.Tactic

/-! # The tested scalar product at each actual coupling order -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- Signed displacement coefficient of the two-source scalar. -/
@[expose] noncomputable def referenceUV_torusScalarDisplacementCoefficient
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin 2 → Bool) (j : Fin 0 ⊕ Fin 2) :
    VectorMeasure (ReferenceUVSquareTorus L) ℂ :=
  (referenceUV_torusCoefficient (r := r) L hL v χ (Fin.elim0 : Fin 0 → Bool × Bool) M h n j).map
    (referenceUV_torusScalarDisplacement L)

/-- Sum the translated-test norms at the four chirality choices. -/
@[expose] noncomputable def referenceUV_torusTestedScalarOrderMass
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v F : ReferenceUVSquareTorus L → ℂ) : ℝ≥0∞ :=
  ∑ χ : Fin 2 → Bool, referenceUV_torusScalarTestNorm L F
    (referenceUV_torusScalarDisplacementCoefficient r L hL M h n v χ (.inr 1))

/-- The same order norm after subtracting two actual cutoffs. -/
@[expose] noncomputable def referenceUV_torusTestedScalarDifferenceOrderMass
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n p : ℕ)
    (v F : ReferenceUVSquareTorus L → ℂ) : ℝ≥0∞ :=
  ∑ χ : Fin 2 → Bool, referenceUV_torusScalarTestNorm L F
    (referenceUV_torusScalarDisplacementCoefficient r L hL M h n v χ (.inr 1) -
      referenceUV_torusScalarDisplacementCoefficient r L hL M h p v χ (.inr 1))

theorem referenceUV_torusScalarEdgeWeight_one_le
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) (hκ : 0 ≤ κ) (x : ReferenceUVSquareTorus L) :
    1 ≤ referenceUV_torusScalarEdgeWeight L κ x := by
  unfold referenceUV_torusScalarEdgeWeight referenceUV_edgeWeight
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  exact one_le_mul_of_one_le_of_one_le (by nlinarith [norm_nonneg x, sq_nonneg ‖x‖])
    (Real.one_le_exp (by positivity))

private theorem scalarSplit_finite
    (r k : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin 2 → Bool) (α : Fin 0 → Bool × Bool) (j : Fin 0 ⊕ Fin 2) :
    IsFiniteMeasure (referenceUV_torusPinnedSourceSplitTerm (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1)
      r k L hL M h n v χ α j).variation := by
  unfold referenceUV_torusPinnedSourceSplitTerm
  have := referenceUV_torusCoefficient_finiteVariation (r := k) L hL v
    (referenceUV_appendMarkedColor (χ ∘ (Fin.castAdd 1 : Fin 1 → Fin 2)) true)
    (α ∘ (Fin.castAdd 0 : Fin 0 → Fin 0)) M h n (.inr (Fin.last 1))
  have := referenceUV_torusCoefficient_finiteVariation (r := r-k) L hL v
    (referenceUV_appendMarkedColor (χ ∘ (Fin.natAdd 1 : Fin 1 → Fin 2)) false)
    (α ∘ (Fin.natAdd 0 : Fin 0 → Fin 0)) M h n (.inr (Fin.last 1))
  exact referenceUV_torusScalarProduct_finiteVariation L v hv j _ _

/-- The actual scalar product preserves finiteness under the
finite coupling-order sum and signed projection. -/
theorem referenceUV_torusScalarSplitProduct_finiteVariation
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin 2 → Bool) (α : Fin 0 → Bool × Bool) (j : Fin 0 ⊕ Fin 2) :
    IsFiniteMeasure (referenceUV_torusPinnedSourceSplitProduct (f₁ := 0) (f₂ := 0)
      (q₁ := 1) (q₂ := 1) r L hL M h n v χ α j).variation := by
  unfold referenceUV_torusPinnedSourceSplitProduct
  apply referenceUV_symmetrizeCoefficient_finiteVariation
  intro c b a
  let P k := referenceUV_torusPinnedSourceSplitTerm (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1)
    r k L hL M h n v c b a
  have H : IsFiniteMeasure (∑ k ∈ Finset.range (r+1), (P k).variation) := by
    constructor
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr fun k _ => (scalarSplit_finite r k L hL M h n v hv c b a).measure_univ_lt_top
  exact isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le _ P)

set_option backward.isDefEq.respectTransparency false in
/-- Testing the actual projected cutoff product leaves a shifted
test on the first input and a smoothed mass on the second. -/
theorem referenceUV_torusTestedScalarSplitDifference_le
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n p : ℕ)
    (v F : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hF : Continuous F)
    (hev : ∀ z, v (-z) = v z) (κ : ℝ) (hκ : 0 ≤ κ)
    (χ : Fin 2 → Bool) (α : Fin 0 → Bool × Bool) (j : Fin 0 ⊕ Fin 2) :
    let D := referenceUV_torusScalarDisplacement L
    let x (i k : ℕ) := referenceUV_torusTestedScalarOrderMass k L hL M h i v F
    let d (k : ℕ) := referenceUV_torusTestedScalarDifferenceOrderMass k L hL M h n p v F
    let y (k : ℕ) := referenceUV_torusSmoothedScalarOrderMass k L hL M h n v hv κ
    let e (k : ℕ) := referenceUV_torusSmoothedScalarDifferenceOrderMass k L hL M h n p v hv κ
    let P (i : ℕ) := referenceUV_torusPinnedSourceSplitProduct (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1)
      r L hL M h i v χ α j
    referenceUV_torusScalarTestNorm L F ((P n-P p).map D) ≤
      ∑ k ∈ Finset.range (r+1), (d k*y (r-k)+x p k*e (r-k)) := by
  classical
  intro D x d y e P
  have := referenceUV_torusContinuousDensity_finiteVariation L v hv
  let S := referenceUV_torusScalarSmoothDisplacement L (volume.withDensityᵥ v)
  let I := Finset.range (r+1)
  let R (i k : ℕ) := referenceUV_torusPinnedSourceSplitTerm (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1)
    r k L hL M h i v
  let A c b a := ∑ k ∈ I, (R n k c b a-R p k c b a)
  let E := ∑ k ∈ I, (d k*y (r-k)+x p k*e (r-k))
  have hf (c : Fin 2 → Bool) (b : Fin 0 → Bool × Bool) (a : Fin 0 ⊕ Fin 2) (k : ℕ) :
      IsFiniteMeasure (R n k c b a-R p k c b a).variation := by
    have := scalarSplit_finite r k L hL M h n v hv c b a
    have := scalarSplit_finite r k L hL M h p v hv c b a
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hA (c : Fin 2 → Bool) (b : Fin 0 → Bool × Bool) (a : Fin 0 ⊕ Fin 2) :
      IsFiniteMeasure (A c b a).variation := by
    let U k := R n k c b a-R p k c b a
    have : IsFiniteMeasure (∑ k ∈ I, (U k).variation) := by
      constructor
      rw [Measure.finsetSum_apply]
      exact ENNReal.sum_lt_top.mpr fun k _ => (hf c b a k).measure_univ_lt_top
    exact isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le I U)
  have hEq : referenceUV_symmetrizeCoefficient A χ α j = P n-P p := by
    unfold A P referenceUV_torusPinnedSourceSplitProduct
    simp_rw [Finset.sum_sub_distrib]
    exact referenceUV_symmetrizeCoefficient_sub _ _ χ α j
  rw [← hEq]
  apply referenceUV_torusScalarTestNorm_project_le L F hF A E hA _ χ α j
  intro c b a
  change referenceUV_torusScalarTestNorm L F ((VectorMeasure.mapGm D) (∑ k ∈ I, (R n k c b a-R p k c b a))) ≤ E
  rw [map_sum]
  refine (referenceUV_torusScalarTestNorm_finsetSum_le L F hF I _ (fun k _ => by
    have := hf c b a k
    change IsFiniteMeasure ((R n k c b a-R p k c b a).map D).variation
    infer_instance)).trans ?_
  apply Finset.sum_le_sum
  intro k _
  let c₁ := referenceUV_appendMarkedColor (c ∘ (Fin.castAdd 1 : Fin 1 → Fin 2)) true
  let c₂ := referenceUV_appendMarkedColor (c ∘ (Fin.natAdd 1 : Fin 1 → Fin 2)) false
  let β : Fin 0 → Bool × Bool := Fin.elim0
  let U (i : ℕ) := referenceUV_torusCoefficient (r := k) L hL v c₁ β M h i (.inr 1)
  let V (i : ℕ) := referenceUV_torusCoefficient (r := r-k) L hL v c₂ β M h i (.inr 1)
  let Q := referenceUV_torusSourceProductPinned (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1) L v a
  have hR (i : ℕ) : R i k c b a = Q (U i) (V i) := by
    unfold R Q U V referenceUV_torusPinnedSourceSplitTerm
    rw [show b ∘ (Fin.castAdd 0 : Fin 0 → Fin 0) = β from Subsingleton.elim _ _,
      show b ∘ (Fin.natAdd 0 : Fin 0 → Fin 0) = β from Subsingleton.elim _ _]
    rfl
  have hu (i : ℕ) : IsFiniteMeasure (U i).variation :=
    referenceUV_torusCoefficient_finiteVariation (r := k) L hL v c₁ β M h i (.inr 1)
  have hv' (i : ℕ) : IsFiniteMeasure (V i).variation :=
    referenceUV_torusCoefficient_finiteVariation (r := r-k) L hL v c₂ β M h i (.inr 1)
  have hU (i : ℕ) : ∀ᵐ z ∂(U i).variation, z (.inr 1) = 0 :=
    referenceUV_torusCoefficient_anchor_eq_zero_ae (r := k) L hL v hv c₁ β M h i (.inr 1)
  have hV (i : ℕ) : ∀ᵐ z ∂(V i).variation, z (.inr 1) = 0 :=
    referenceUV_torusCoefficient_anchor_eq_zero_ae (r := r-k) L hL v hv c₂ β M h i (.inr 1)
  have H := referenceUV_torusScalarSourceProduct_testDifference_le L F hF v hv hev a
    (U n) (U p) (V n) (V p) (hU n) (hU p) (hV n) (hV p)
  dsimp only at H
  change referenceUV_torusScalarTestNorm L F ((R n k c b a-R p k c b a).map D) ≤ _
  rw [hR, hR]
  refine H.trans (add_le_add (mul_le_mul' ?_ ?_) (mul_le_mul' ?_ ?_))
  · rw [show (U n-U p).map D = (U n).map D-(U p).map D from
      map_sub (VectorMeasure.mapGm D) (U n) (U p)]
    exact Finset.single_le_sum (f := fun c => referenceUV_torusScalarTestNorm L F
      (referenceUV_torusScalarDisplacementCoefficient k L hL M h n v c (.inr 1) -
        referenceUV_torusScalarDisplacementCoefficient k L hL M h p v c (.inr 1)))
      (fun _ _ => zero_le) (Finset.mem_univ c₁)
  · have H := referenceUV_torusSmoothedScalarCoefficient_variation_le_orderMass
      (r-k) L hL M h n v hv κ c₂ (.inr 1)
    apply le_trans _ H
    rw [← lintegral_one]
    exact lintegral_mono (referenceUV_torusScalarEdgeWeight_one_le L κ hκ)
  · exact Finset.single_le_sum (f := fun c => referenceUV_torusScalarTestNorm L F
      (referenceUV_torusScalarDisplacementCoefficient k L hL M h p v c (.inr 1)))
      (fun _ _ => zero_le) (Finset.mem_univ c₁)
  · let Y (c : Fin 2 → Bool) (i : ℕ) := referenceUV_torusSmoothedScalarCoefficient
      (r-k) L hL M h i v hv c (.inr 1)
    let C (c : Fin 2 → Bool) := ∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(Y c n-Y c p).variation
    have H : C c₂ ≤ e (r-k) := Finset.single_le_sum (f := C) (fun _ _ => zero_le) (Finset.mem_univ c₂)
    apply le_trans _ H
    change (S (V n-V p)).variation Set.univ ≤ _
    rw [map_sub, ← lintegral_one]
    exact lintegral_mono (referenceUV_torusScalarEdgeWeight_one_le L κ hκ)

end TiltedIsing.Impl.RG
