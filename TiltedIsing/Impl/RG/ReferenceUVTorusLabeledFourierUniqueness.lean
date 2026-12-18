-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusLiftFourierUniqueness
public import TiltedIsing.Impl.RG.ReferenceUVTorusProjectedFourier
import Mathlib.Tactic

/-! # Uniqueness for labeled fermion and source Fourier pairings

The periodic frequencies of the normalized quotient are reindexed
as antiperiodic fermion momenta with the sign of each labeled slot.
The source probes remain periodic.
-/

public section

open MeasureTheory UnitAddTorus
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- A periodic product character on the two coordinates of one source slot. -/
@[expose] noncomputable def referenceUV_sourceFourierTest (L : ℝ) (p : ℤ × ℤ)
    (x : ℝ × ℝ) : ℂ :=
  fourier p.1 (((x.1 / L : ℝ)) : UnitAddCircle) *
    fourier p.2 (((x.2 / L : ℝ)) : UnitAddCircle)

theorem referenceUV_sourceFourierTest_continuous (L : ℝ) (p : ℤ × ℤ) :
    Continuous (referenceUV_sourceFourierTest L p) :=
  ((fourier p.1).continuous.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp
    (continuous_fst.div_const L))).mul
    ((fourier p.2).continuous.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp
      (continuous_snd.div_const L)))

theorem referenceUV_sourceFourierTest_norm (L : ℝ) (p : ℤ × ℤ) (x : ℝ × ℝ) :
    ‖referenceUV_sourceFourierTest L p x‖ = 1 := by
  unfold referenceUV_sourceFourierTest
  simp only [fourier_coe_apply, Complex.ofReal_one, norm_mul, Complex.norm_exp]
  have h (k : ℤ) (y : ℝ) :
      (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((y / L : ℝ) : ℂ) / 1).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [h, h]
  simp

private theorem sourceFourierTest_withTwist (L : ℝ) (p : ℤ × ℤ) (b : Bool) (y : ℝ × ℝ) :
    referenceUV_sourceFourierTest L p y *
      Complex.exp (Complex.I * ((Real.pi / L * (y.1 + y.2) : ℝ) : ℂ)) =
    Complex.exp (referenceDensityTorusRawFourierPhase L
      (if b then (-p.1-1, -p.2-1) else p) (if b then y else -y)) := by
  unfold referenceUV_sourceFourierTest
  simp only [fourier_coe_apply, ← Complex.exp_add, referenceDensityTorusRawFourierPhase,
    referenceDensityShellMomentum, referenceDensityPhysicalModeMomentum, referenceDensityModeCoordinate]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.smul_mk, Prod.fst_neg, Prod.snd_neg,
    smul_eq_mul]
  all_goals push_cast; ring_nf

/-- The full set of labeled shell Fourier pairings determines the
measure on the central chart, even on collision diagonals. -/
theorem referenceUV_torusLiftKernel_ext_of_labeledFourierTests
    {f q : ℕ} (L : ℝ) [Fact (0 < L)] (α : Fin f → Bool × Bool)
    {μ ν : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ}
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (hμ : ∀ᵐ x ∂μ.variation,
      ∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i)
    (hν : ∀ᵐ x ∂ν.variation,
      ∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i)
    (h : ∀ (p : Fin f → ℤ × ℤ) (k : Fin q → ℤ × ℤ),
      let T := fun y : (Fin f ⊕ Fin q) → ℝ × ℝ =>
        (∏ i, referenceUV_sourceFourierTest L (k i) (y (.inr i))) *
        ∏ i, Complex.exp (referenceDensityTorusRawFourierPhase L (p i)
          (if (α i).2 then y (.inl i) else -y (.inl i)))
      (∫ᵛ y, T y ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
        (∫ᵛ y, T y ∂[ContinuousLinearMap.mul ℝ ℂ; ν])) :
    μ = ν := by
  apply referenceUV_torusLiftKernel_ext_of_twistedFourierTests L hμ hν
  intro p
  let k (i : Fin q) := (p (.inr i, true), p (.inr i, false))
  let u (i : Fin f) := (p (.inl i, true), p (.inl i, false))
  let m (i : Fin f) := if (α i).2 then (-(u i).1-1, -(u i).2-1) else u i
  have hT (y : (Fin f ⊕ Fin q) → ℝ × ℝ) :
      mFourier p (referenceUV_unitTorusCoordinates L y) * referenceUV_liftFourierTwist L y =
        (∏ i, referenceUV_sourceFourierTest L (k i) (y (.inr i))) *
        ∏ i, Complex.exp (referenceDensityTorusRawFourierPhase L (m i)
          (if (α i).2 then y (.inl i) else -y (.inl i))) := by
    have ht : referenceUV_liftFourierTwist L y =
        ∏ i : Fin f, Complex.exp
          (Complex.I * ((Real.pi / L * ((y (.inl i)).1 + (y (.inl i)).2) : ℝ) : ℂ)) := by
      unfold referenceUV_liftFourierTwist
      rw [Finset.mul_sum, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    have hf : mFourier p (referenceUV_unitTorusCoordinates L y) =
        (∏ i : Fin f, referenceUV_sourceFourierTest L (u i) (y (.inl i))) *
        ∏ i : Fin q, referenceUV_sourceFourierTest L (k i) (y (.inr i)) := by
      change (∏ i, fourier (p i) (referenceUV_unitTorusCoordinates L y i)) = _
      rw [Fintype.prod_prod_type, Fintype.prod_sum_type]
      simp only [Fintype.prod_bool, referenceUV_unitTorusCoordinates, Bool.false_eq_true,
        ite_false, ite_true, referenceUV_sourceFourierTest, u, k]
    rw [hf, ht, mul_comm (∏ i : Fin f, referenceUV_sourceFourierTest L (u i) (y (.inl i))),
      mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ =>
      sourceFourierTest_withTwist L (u i) (α i).2 (y (.inl i))
  simp_rw [hT]
  exact h m k

/-- To determine two fixed cell measures, each finite list of tested
momenta may be read on a carrier large enough to contain that list.
The lower bound on the carrier can include all integrated scales. -/
theorem referenceUV_torusLiftKernel_ext_of_retainedFourierTests
    {f q : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M₀ : ℕ)
    (α : Fin f → Bool × Bool)
    {μ ν : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ}
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (hμ : ∀ᵐ x ∂μ.variation,
      ∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i)
    (hν : ∀ᵐ x ∂ν.variation,
      ∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i)
    (h : ∀ M ≥ M₀, ∀ (p : Fin f → ReferenceDensityRetainedMode L hL M) (k : Fin q → ℤ × ℤ),
      let T := fun y : (Fin f ⊕ Fin q) → ℝ × ℝ =>
        (∏ i, referenceUV_sourceFourierTest L (k i) (y (.inr i))) * ∏ i, Complex.exp
          (referenceDensityTorusRawFourierPhase L (p i).val (if (α i).2 then y (.inl i) else -y (.inl i)))
      (∫ᵛ y, T y ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
        (∫ᵛ y, T y ∂[ContinuousLinearMap.mul ℝ ℂ; ν])) :
    μ = ν := by
  apply referenceUV_torusLiftKernel_ext_of_labeledFourierTests L α hμ hν
  intro p k
  obtain ⟨M, hM, p', hp'⟩ := referenceUV_commonCarrier_contains_probes L hL M₀ p
  simpa only [hp'] using h M hM p' k

/-- The central lift chart is a measurable subset of the position space. -/
theorem referenceUV_centralLift_measurableSet {I : Type*} [Fintype I]
    (L : ℝ) [Fact (0 < L)] :
    MeasurableSet {x : I → ℝ × ℝ |
      ∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i} := by
  classical
  have h (i : I) : MeasurableSet {x : I → ℝ × ℝ |
      referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i} :=
    measurableSet_eq_fun ((referenceUV_squareCellLift_measurable L).comp
      ((referenceUV_toSquareTorus_measurable L).comp (measurable_pi_apply i))) (measurable_pi_apply i)
  simpa only [Set.ofPred_forall] using MeasurableSet.iInter h

private theorem sum_variation_null {Y A : Type*} [MeasurableSpace Y]
    (s : Finset A) (W : A → VectorMeasure Y ℂ) (E : Set Y)
    (h : ∀ a ∈ s, (W a).variation E = 0) :
    (∑ a ∈ s, W a).variation E = 0 := by
  have H := VectorMeasure.variation_finsetSum_le s W E
  rw [Measure.finsetSum_apply, Finset.sum_eq_zero h] at H
  exact le_antisymm H bot_le

private theorem map_variation_null {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (W : VectorMeasure X ℂ) (p : X → Y) (hp : Measurable p)
    (E : Set Y) (hE : MeasurableSet E) (h : W.variation (p ⁻¹' E) = 0) :
    (W.map p).variation E = 0 := by
  have H := VectorMeasure.variation_map_le (μ := W) (φ := p) E
  rw [Measure.map_apply hp hE, h] at H
  exact le_antisymm H bot_le

/-- The actual restored coefficients are supported on the central
representatives required by uniqueness. This property is preserved by
the alternating and symmetric projections. -/
theorem referenceUV_torusRestoredCoefficient_ae_central
    {r q f : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q) :
    ∀ᵐ x ∂(referenceUV_torusRestoredCoefficient (r := r) L hL v χ α M h n j).variation,
      ∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i := by
  classical
  let E := {x : (Fin f ⊕ Fin q) → ℝ × ℝ |
    ∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i}ᶜ
  have hE : MeasurableSet E := (referenceUV_centralLift_measurableSet L).compl
  have hOrdered (χ' : Fin q → Bool) (α' : Fin f → Bool × Bool) (j' : Fin f ⊕ Fin q) :
      (referenceUV_torusRestoredOrderedCoefficient (r := r) L hL v χ' α' M h n j').variation E =
        0 := by
    unfold referenceUV_torusRestoredOrderedCoefficient
    rw [VectorMeasure.variation_smul, Measure.smul_apply]
    apply smul_eq_zero_of_right
    refine sum_variation_null _ _ _ fun s _ => ?_
    refine sum_variation_null _ _ _ fun S _ => ?_
    refine sum_variation_null _ _ _ fun H _ => ?_
    unfold referenceUV_restoredMarkedMeasure
    refine map_variation_null _ (fun p => referenceUV_restoreLift L p ∘ referenceUV_bareOutputSites s)
      (Measurable.of_eval fun i => (measurable_pi_apply (referenceUV_bareOutputSites s i)).comp
        (referenceUV_restoreLift_measurable L)) E hE ?_
    have hpre : (fun p => referenceUV_restoreLift L p ∘ referenceUV_bareOutputSites s) ⁻¹' E =
        ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      apply hp
      intro i
      exact congrArg (referenceUV_squareCellLift L) (referenceUV_squareCellLift_quotient L _)
    rw [hpre, measure_empty]
  rw [ae_iff]
  change (referenceUV_torusRestoredCoefficient (r := r) L hL v χ α M h n j).variation E = 0
  unfold referenceUV_torusRestoredCoefficient referenceUV_symmetrizeCoefficient
  rw [VectorMeasure.variation_smul, Measure.smul_apply]
  apply smul_eq_zero_of_right
  refine sum_variation_null _ _ _ fun p _ => ?_
  refine sum_variation_null _ _ _ fun t _ => ?_
  dsimp only
  rw [VectorMeasure.variation_smul, Measure.smul_apply]
  apply smul_eq_zero_of_right
  let e := p.sumCongr t
  refine map_variation_null _ (fun x => x ∘ e) (Measurable.of_eval fun i =>
    measurable_pi_apply (e i)) E hE ?_
  have hpre : (fun (x : (Fin f ⊕ Fin q) → ℝ × ℝ) => x ∘ e) ⁻¹' E = E := by
    ext x
    apply not_congr
    change (∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x (e i))) =
      x (e i)) ↔ ∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i
    constructor
    · intro hx i
      obtain ⟨k, rfl⟩ := e.surjective i
      exact hx k
    · intro hx i
      exact hx (e i)
  rw [hpre, hOrdered]

end TiltedIsing.Impl.RG
