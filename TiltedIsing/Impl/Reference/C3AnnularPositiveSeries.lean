-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopPositiveLimit
public import TiltedIsing.Impl.Reference.C3AnnularMarginalVariation
public import TiltedIsing.Impl.Reference.C3AnnularRetainedProbe
public import TiltedIsing.Impl.Reference.C3AnnularSpatialCumulant
public import TiltedIsing.Impl.Reference.C3AnnularWordPin
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import TiltedIsing.Impl.RG.ReferenceUVTorusBoundedTests
import Mathlib.Tactic

/-! # Signed ultraviolet comparison of the retained two-mark density -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

private theorem retainedPositionProbe_continuous (c L T : ℝ) (a : ℂ) (β : Bool × Bool) :
    Continuous (packet7C3RetainedPositionProbe c L T a β) := by
  unfold packet7C3RetainedPositionProbe
  apply continuous_finsetSum
  intro j _
  by_cases h : decide (j.2 = 1) = β.1
  · simp only [ite_eq_left h]
    have hp : Continuous (fun x : ℝ × ℝ =>
        ((T : ℂ)^2)⁻¹ * Complex.exp
          (referenceDensityTorusRawFourierPhase T j.1.val (if β.2 then x else -x))) := by
      unfold referenceDensityTorusRawFourierPhase
      by_cases hb : β.2 = true <;> simp only [hb, ite_true, ite_false] <;> fun_prop
    exact hp.smul continuous_const
  · simp only [ite_eq_right h, zero_smul]
    exact continuous_const

private theorem retainedPositionProbe_norm_le (c L T : ℝ) (a : ℂ) (β : Bool × Bool) :
    ∃ K : ℝ, ∀ x, ‖packet7C3RetainedPositionProbe c L T a β x‖ ≤ K := by
  let v (j : IRPair c L) : Gen (irDim c L) :=
    (if β.2 then -a⁻¹ else a⁻¹) • Pi.single (phiIdx (irEquiv c L j) (!β.2)) 1
  let b (x : ℝ × ℝ) (j : IRPair c L) : ℂ :=
    if decide (j.2 = 1) = β.1 then
      ((T : ℂ)^2)⁻¹ * Complex.exp
        (referenceDensityTorusRawFourierPhase T j.1.val (if β.2 then x else -x))
    else 0
  have hnorm (x : ℝ × ℝ) (j : IRPair c L) : ‖b x j‖ ≤ ‖((T : ℂ)^2)⁻¹‖ := by
    unfold b
    by_cases h : decide (j.2 = 1) = β.1
    · rw [ite_eq_left h, norm_mul, Complex.norm_exp]
      have hphase (y : ℝ × ℝ) : (referenceDensityTorusRawFourierPhase T j.1.val y).re = 0 := by
        simp [referenceDensityTorusRawFourierPhase, Complex.mul_re]
      rw [hphase, Real.exp_zero, mul_one]
    · rw [ite_eq_right h, norm_zero]
      exact norm_nonneg _
  refine ⟨∑ j, ‖((T : ℂ)^2)⁻¹‖ * ‖v j‖, fun x => ?_⟩
  change ‖∑ j, b x j • v j‖ ≤ _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hnorm x j) (norm_nonneg _)

private theorem wedgeTest_measurable_bounded {l d f q : ℕ} (he : 2*d = l)
    (u : Finset (Fin l)) (β : Fin f → Bool × Bool)
    (Q : (Bool × Bool) → (ℝ × ℝ) → Fin l → ℂ)
    (hQ : ∀ b, Continuous (Q b)) (hB : ∀ b, ∃ C : ℝ, ∀ x, ‖Q b x‖ ≤ C) :
    let D := fun (y : (Fin f ⊕ Fin q) → ℝ × ℝ) =>
      (Module.Basis.ExteriorAlgebra (Pi.basisFun ℂ (Fin l))).coord u
        (ExteriorAlgebra.ιMulti ℂ f (fun i => Q (β i) (y (.inl i))))
    Measurable D ∧ ∃ B : ℝ, ∀ y, ‖D y‖ ≤ B := by
  subst l
  have H := referenceUV_exteriorCoefficientTest_measurable_bounded u β Q hQ hB
    (fun _ : Fin q => fun _ => (1 : ℂ)) (fun _ => measurable_const) (fun _ _ => by simp)
  have htest : referenceUV_exteriorCoefficientTest u β Q (fun _ : Fin q => fun _ => (1 : ℂ)) =
      (fun (y : (Fin f ⊕ Fin q) → ℝ × ℝ) =>
        (Module.Basis.ExteriorAlgebra (Pi.basisFun ℂ (Fin (2*d)))).coord u
          (ExteriorAlgebra.ιMulti ℂ f (fun i => Q (β i) (y (.inl i))))) := by
    funext y
    simp only [referenceUV_exteriorCoefficientTest, Finset.prod_const_one, one_mul, monomialBasis]
  rwa [htest] at H

/-- The retained exterior coordinate is a bounded measurable test on the
same relative-position space for all upper cutoffs and coupling orders. -/
theorem packet7C3RetainedPositionProbe_test_measurable_bounded
    (c L T : ℝ) (a : ℂ) {q : ℕ} (u : Finset (Fin (4*irDim c L)))
    (β : Fin u.card → Bool × Bool) :
    let D := fun (y : (Fin u.card ⊕ Fin q) → ℝ × ℝ) =>
      (basis _).coord u (ExteriorAlgebra.ιMulti ℂ u.card
        (fun i => packet7C3RetainedPositionProbe c L T a (β i) (y (.inl i))))
    Measurable D ∧ ∃ B : ℝ, ∀ y, ‖D y‖ ≤ B :=
  wedgeTest_measurable_bounded (d := 2*irDim c L) (by omega) u β
    (packet7C3RetainedPositionProbe c L T a) (retainedPositionProbe_continuous c L T a)
    (retainedPositionProbe_norm_le c L T a)

/-- The full coupling-order variation of a projected fixed-period
two-source marginal has a geometric cutoff bound. This uses the signed
canonical difference before taking variation and holds for independently
chosen upper dilations. The output can be restricted to any measurable
set of relative positions. -/
theorem packet7C3_projectedTwoMark_cutoffSeries_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000*ε ≤ 1/64) :
    ∃ γ > 0, ∀ (width : ℝ) (hw : width ∈ K) (T : ℝ) [Fact (0 < T)] (hT : 0 < T), 1 ≤ T →
    ∀ (c L : ℝ) (a : ℂ) (u : Finset (Fin (4*irDim c L))), 2 ≤ u.card → Even u.card →
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
    ∀ (ω : Fin 2 → Bool) (top top' : NativeUVC3TopDilation) (M M' : ℕ), M ≤ M' →
    ∀ U : Set (ReferenceUVSquareTorus T), MeasurableSet U →
      let D := fun (β : Fin u.card → Bool × Bool) (y : (Fin u.card ⊕ Fin 2) → ℝ × ℝ) =>
        (basis _).coord u (ExteriorAlgebra.ιMulti ℂ u.card
          (fun i => packet7C3RetainedPositionProbe c L T a (β i) (y (.inl i))))
      let p := fun y : (Fin u.card ⊕ Fin 2) → ℝ × ℝ => referenceUV_toSquareTorus T (y (.inr 0))
      let F t m r := ∑ β, ((nativeUVC3TopCoefficient T width hT (hpos hw) t 0 m r ω β
        (.inr 1)).withDensity (D β) (ContinuousLinearMap.mul ℝ ℂ)).map p
      (∑' r, ENNReal.ofReal γ ^ r * (F top' M' r - F top M r).variation U) ≤ A*(3/4 : ℝ≥0∞)^M := by
  obtain ⟨κ,hκ,γ,hγ,H⟩ := nativeUVC3Top_positiveSeries_limit_on_compact K hK hpos ε hε hsmall
  refine ⟨γ,hγ,?_⟩
  intro width hw T _ hT hside c L a u hu heu
  obtain ⟨B,hB,HB⟩ := H 0 2 u.card hu heu
  obtain ⟨_,_,_,_,_,_,hp⟩ := nativeUVTorusPotential_uniformBounds_on_compact K hK hpos κ hκ.le
  have hv := (hp width hw T hT hside).continuous
  let Y := (Fin u.card ⊕ Fin 2) → ℝ × ℝ
  let D (β : Fin u.card → Bool × Bool) (y : Y) :=
    (basis _).coord u (ExteriorAlgebra.ιMulti ℂ u.card
      (fun i => packet7C3RetainedPositionProbe c L T a (β i) (y (.inl i))))
  have hD (β : Fin u.card → Bool × Bool) :=
    packet7C3RetainedPositionProbe_test_measurable_bounded c L T a (q := 2) u β
  choose C hC using fun β => (hD β).2
  let b := ∑ β, ENNReal.ofReal (C β)
  have hb : b ≠ ⊤ := ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top
  have hbD (β : Fin u.card → Bool × Bool) (y : Y) : ‖D β y‖ₑ ≤ b := by
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal (hC β y)).trans
      (Finset.single_le_sum (f := fun β => ENNReal.ofReal (C β)) (fun _ _ => zero_le) (Finset.mem_univ β))
  let n : ℝ≥0∞ := Fintype.card (Fin u.card → Bool × Bool)
  refine ⟨b*(n*(B+B)), ENNReal.mul_ne_top hb
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.add_ne_top.mpr ⟨hB,hB⟩)),?_⟩
  intro ω top top' M M' hM U hU D' p F
  let j : Fin u.card ⊕ Fin 2 := .inr 1
  let W t m r (β : Fin u.card → Bool × Bool) :=
    nativeUVC3TopCoefficient T width hT (hpos hw) t 0 m r ω β j
  let w := referenceUV_torusSteinerWeight (I := Fin u.card ⊕ Fin 2) T κ
  let p' (y : Y) := referenceUV_toSquareTorus T (y (.inr 0))
  have hp' : Measurable p' := (referenceUV_toSquareTorus_measurable T).comp (measurable_pi_apply _)
  have hi t m r (β : Fin u.card → Bool × Bool) : (W t m r β).Integrable (D β) := by
    letI labelsNonempty : Nonempty (Fin (r+2)) := ⟨⟨0,by omega⟩⟩
    letI finiteVariation : IsFiniteMeasure (W t m r β).variation :=
      topCoefficient_finiteVariation T hT width (hpos hw) hv t 0 m ω β j
    exact Integrable.of_bound (hD β).1.aestronglyMeasurable (C β) (.of_forall (hC β))
  have hvar r :
      (F top' M' r - F top M r).variation U ≤
        b * ∑ β, ∫⁻ y, w y ∂(W top' M' r β - W top M r β).variation := by
    have hv' := packet7C3_marginalDifference_weightedVariation_le
      (W top' M' r) (W top M r) D (hi top' M' r) (hi top M r) p' hp'
      (U.indicator fun _ => 1) (measurable_const.indicator hU) w
      (referenceUV_torusSteinerWeight_measurable T κ)
      (fun y => (Set.indicator_le_self' (fun _ _ => zero_le) _).trans
        (referenceUV_torusSteinerWeight_one_le T κ hκ.le y)) b hbD
    simpa only [lintegral_indicator hU, lintegral_one, Measure.restrict_apply_univ] using hv'
  have horder (β : Fin u.card → Bool × Bool) :
      (∑' r, ENNReal.ofReal γ ^ r * ∫⁻ y, w y ∂(W top' M' r β - W top M r β).variation)
        ≤ (B+B)*(3/4 : ℝ≥0∞)^M := by
    obtain ⟨V,hV⟩ := HB width hw T hT hside ω β j
    have hnorm t m := hV t m (Nat.zero_le m)
    let mass (Z : VectorMeasure Y ℂ) := ∫⁻ y, w y ∂Z.variation
    have hs r : mass (W top' M' r β - W top M r β) ≤
        mass (V r - W top' M' r β) + mass (V r - W top M r β) := by
      rw [show W top' M' r β - W top M r β =
        -(V r - W top' M' r β) + (V r - W top M r β) by abel]
      unfold mass
      refine (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans ?_
      rw [lintegral_add_measure, VectorMeasure.variation_neg]
    change (∑' r, ENNReal.ofReal γ ^ r * mass (W top' M' r β - W top M r β)) ≤ _
    calc
      _ ≤ ∑' r, ENNReal.ofReal γ ^ r *
          (mass (V r - W top' M' r β) + mass (V r - W top M r β)) :=
        ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl (hs r)
      _ ≤ _ := by
        simp_rw [mul_add, ENNReal.tsum_add, add_mul]
        simp only [Nat.sub_zero] at hnorm
        refine add_le_add ((hnorm top' M').trans ?_) (hnorm top M)
        have hθ : (3/4 : ℝ≥0∞) ≤ 1 := by
          rw [ENNReal.div_le_iff_le_mul (by norm_num) (by norm_num), one_mul]
          norm_num
        exact mul_le_mul' le_rfl (pow_le_pow_right_of_le_one' hθ hM)
  calc
    _ ≤ ∑' r, ENNReal.ofReal γ ^ r *
        (b * ∑ β, ∫⁻ y, w y ∂(W top' M' r β - W top M r β).variation) :=
      ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl (hvar r)
    _ = b * ∑ β, ∑' r, ENNReal.ofReal γ ^ r *
        ∫⁻ y, w y ∂(W top' M' r β - W top M r β).variation := by
      let G (r : ℕ) (β : Fin u.card → Bool × Bool) := ENNReal.ofReal γ ^ r *
        ∫⁻ y, w y ∂(W top' M' r β - W top M r β).variation
      calc
        _ = ∑' r, b * ∑ β, G r β := tsum_congr fun r => by
          rw [mul_left_comm, Finset.mul_sum]
        _ = _ := by
          rw [ENNReal.tsum_mul_left]
          congr 1
          simpa only [tsum_fintype] using (ENNReal.tsum_comm (f := G))
    _ ≤ _ := by
      refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun β _ => horder β)).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n]
      ac_rfl

end TiltedIsing.Impl.Reference
