-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT20UVKineticPairing
public import TiltedIsing.Impl.RG.ReferenceUVTorusProductFourierPairing
public import TiltedIsing.Impl.RG.ReferencePlanarLocalReadoutCentralLift
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellTwist
import Mathlib.Tactic

/-! # Diagonal Fourier tests under signed periodization -/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG MeasureTheory Filter
open scoped ENNReal Topology

private theorem phase_shift (L : ℝ) (hL : 0 < L)
    (n a : ℤ × ℤ) (x : ℝ × ℝ) :
    twoPointFourierPhase (adaptedMode L n) (x + referenceUV_imageDisplacement L a) =
      referenceDensityTorusImageSign a * twoPointFourierPhase (adaptedMode L n) x := by
  have hm : referenceDensityShellMomentum L n = adaptedMode L n := rfl
  have hphase (u : ℝ × ℝ) : twoPointFourierPhase (adaptedMode L n) u =
      Complex.exp (referenceDensityTorusRawFourierPhase L n (-u)) := by
    unfold twoPointFourierPhase referenceDensityTorusRawFourierPhase dot
    rw [hm, Prod.fst_neg, Prod.snd_neg]
    push_cast
    ring_nf
  rw [hphase, hphase, neg_add]
  have hi : -(referenceUV_imageDisplacement L a) =
      (L * ((-a).1 : ℝ), L * ((-a).2 : ℝ)) := by
    simp [referenceUV_imageDisplacement, mul_neg]
  rw [hi, referenceTorus_rawPhase_add_image L hL]
  congr 1
  simp only [referenceDensityTorusImageSign, Prod.fst_neg, Prod.snd_neg, ← neg_add, even_neg]

private theorem imageSign_sub (a b : ℤ × ℤ) :
    referenceDensityTorusImageSign (a-b) =
      referenceDensityTorusImageSign a * referenceDensityTorusImageSign b := by
  have h (u : ℤ × ℤ) : referenceDensityTorusImageSign u = (-1 : ℂ) ^ (u.1+u.2) := by
    rw [neg_one_zpow_eq_ite, referenceDensityTorusImageSign]
  have hadd (u v : ℤ × ℤ) :
      referenceDensityTorusImageSign (u+v) =
        referenceDensityTorusImageSign u * referenceDensityTorusImageSign v := by
    simp only [h, Prod.fst_add, Prod.snd_add]
    rw [show u.1 + v.1 + (u.2+v.2) = (u.1+u.2)+(v.1+v.2) by ring,
      zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  have he := hadd (a-b) b
  rw [sub_add_cancel] at he
  rw [he, mul_assoc, ← pow_two, referenceUV_imageSign_sq, mul_one]

/-- Signed re-pinning preserves each diagonal two-point Fourier test at
an antiperiodic momentum. This applies to arbitrary finite planar coefficient
measures, including their ultraviolet limits. -/
theorem wrappedTwoPointFourier_eq_pinned
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (n : ℤ × ℤ) (j : Fin 2 ⊕ Fin 0)
    (μ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    let D := fun x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ => x (.inl 1) - x (.inl 0)
    twoPointFourier ((referenceUV_wrappedCoefficientReanchor L j μ).map D) (adaptedMode L n) =
      twoPointFourier (μ.map D) (adaptedMode L n) := by
  classical
  intro D
  let B := ContinuousLinearMap.mul ℝ ℂ
  let q := adaptedMode L n
  let F (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) := twoPointFourierPhase q (D x)
  let W := referenceUV_wrappedCoefficientReanchor L j μ
  have finiteWrapped : IsFiniteMeasure W.variation :=
    isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L j μ)
  have hD : Measurable D := (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hQ : Continuous (twoPointFourierPhase q) := by unfold twoPointFourierPhase dot; fun_prop
  have hF : Measurable F := hQ.measurable.comp hD
  have hN (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) : ‖F x‖ ≤ 1 := by
    simp [F, twoPointFourierPhase, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hi (ν : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure ν.variation] :
      ν.Integrable F :=
    Integrable.of_bound hF.aestronglyMeasurable 1 (Filter.Eventually.of_forall hN)
  change (∫ᵛ z, twoPointFourierPhase q z ∂[B; W.map D]) =
    ∫ᵛ z, twoPointFourierPhase q z ∂[B; μ.map D]
  rw [VectorMeasure.integral_map hD hQ.aestronglyMeasurable (hi W),
    VectorMeasure.integral_map hD hQ.aestronglyMeasurable (hi μ)]
  change (∫ᵛ x, F x ∂[B; referenceUV_wrappedCoefficientReanchor L j μ]) =
    ∫ᵛ x, F x ∂[B; μ]
  rw [referenceUV_wrappedCoefficientReanchor_complexPair L j μ F hF 1 hN]
  apply VectorMeasure.integral_congr_ae
  filter_upwards [] with x
  let A := referenceUV_wrapImages L j x
  let i₀ : Fin 2 ⊕ Fin 0 := .inl 0
  let i₁ : Fin 2 ⊕ Fin 0 := .inl 1
  have hdisp : D (referenceUV_wrapReanchor L j x) =
      D x + referenceUV_imageDisplacement L (A i₁ - A i₀) := by
    dsimp only [D]
    rw [referenceUV_wrapReanchor_apply_eq_add_image L j x i₁,
      referenceUV_wrapReanchor_apply_eq_add_image L j x i₀]
    ext <;> simp [referenceUV_imageDisplacement, A, referenceUV_wrapImages, i₁, i₀] <;> ring
  have hs : referenceDensityTorusImageSign (A i₁ - A i₀) = referenceUV_liftSign A := by
    rw [imageSign_sub, referenceUV_liftSign, Fin.prod_univ_two, mul_comm]
  have htw : F (referenceUV_wrapReanchor L j x) = referenceUV_liftSign A * F x := by
    dsimp only [F, q]
    rw [hdisp, phase_shift L hL, hs]
  rcases referenceUV_wrapSign_one_or_neg_one A with h | h
  · have hx : x ∈ referenceUV_positiveWrap L j := h
    simpa only [Set.piecewise_eq_of_mem _ _ _ hx, Function.comp_apply, htw, h, one_mul]
  · have hx : x ∉ referenceUV_positiveWrap L j := by
      intro hx
      change referenceUV_liftSign A = 1 at hx
      rw [h] at hx
      norm_num at hx
    simpa only [Set.piecewise_eq_of_notMem _ _ _ hx, Pi.neg_apply, Function.comp_apply,
      htw, h, neg_mul, one_mul, neg_neg]

private theorem displacement_square_le_planarWeight {I : Type*} [Fintype I]
    [Nonempty I] (a b : I) (κ : ℝ) (hκ : 0 ≤ κ) (x : I → ℝ × ℝ) :
    ENNReal.ofReal (‖x b - x a‖ ^ 2) ≤ referencePlanar_steinerWeight κ x := by
  classical
  let X := Finset.univ.image x
  have hX : X.Nonempty := Finset.univ_nonempty.image x
  have hbound : ‖x b - x a‖ ≤ Metric.diam (X : Set (ℝ × ℝ)) := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem X.finite_toSet.isBounded
      (Finset.mem_image_of_mem _ (Finset.mem_univ b))
      (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  rw [referencePlanar_steinerWeight]
  apply ENNReal.ofReal_le_ofReal
  change ‖x b - x a‖ ^ 2 ≤ referenceUV_steinerWeight κ X
  unfold referenceUV_steinerWeight
  exact (pow_le_pow_left₀ (norm_nonneg _) (hbound.trans (by linarith)) 2).trans
    (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (by positivity [referenceUV_steinerLength_nonneg X hX])))

/-- The second absolute displacement moment of a central torus coefficient
is controlled by the weighted variation of that coefficient. The central
lift condition is on its variation measure, so it also applies to UV limits. -/
theorem displacement_secondMoment_le_torusSteiner
    {I : Type*} [Fintype I] (L : ℝ) [Fact (0 < L)] (κ : ℝ) (hκ : 0 ≤ κ)
    (j a b : I) (μ : VectorMeasure (I → ℝ × ℝ) ℂ)
    (hCentral : ∀ᵐ x ∂μ.variation, x j = 0 ∧ ∀ i, ‖x i‖ ≤ L/2) :
    (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂(μ.map (fun x => x b - x a)).variation) ≤
      4 * ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂μ.variation := by
  let pinNonempty : Nonempty I := ⟨j⟩
  let D : (I → ℝ × ℝ) → ℝ × ℝ := fun x => x b - x a
  have hD : Measurable D := (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hf : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (‖z‖^2)) :=
    (ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)).measurable
  refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans ?_
  rw [lintegral_map hf hD, ← lintegral_const_mul _ (referenceUV_torusSteinerWeight_measurable L κ)]
  exact lintegral_mono_ae (hCentral.mono fun x hx =>
    (displacement_square_le_planarWeight a b _ (by positivity) x).trans
      (referencePlanar_centralSteinerWeight_le_torus j L κ hκ x hx.1 hx.2))

/-- The signed scale-zero mesh applied to a two-point Fourier transform. -/
@[expose] noncomputable def twoPointFourierMeshTwo (L : ℝ) (μ : VectorMeasure (ℝ × ℝ) ℂ) : ℂ :=
  (L / (4 * Real.pi)) •
    (twoPointFourier μ (adaptedMode L (0, 0)) - twoPointFourier μ (adaptedMode L (0, -1)) +
      twoPointFourier μ (adaptedMode L (-1, 0)) - twoPointFourier μ (adaptedMode L (-1, -1)))

/-- On a fixed planar measure, the signed mesh converges to the second
first moment using the quadratic Taylor remainder. -/
theorem twoPointFourierMeshTwo_tendsto_firstMoment
    (μ : VectorMeasure (ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hMoment : Integrable (fun x : ℝ × ℝ => ‖x‖ ^ 2) μ.variation) :
    Tendsto (fun L => twoPointFourierMeshTwo L μ) atTop
      (𝓝 (twoPointFourierFirstMomentTwo μ)) := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  let phase (L : ℝ) (n : ℤ × ℤ) := twoPointFourierPhase (adaptedMode L n)
  let D (x : ℝ × ℝ) := Complex.I * (x.2 : ℂ)
  let mesh (L : ℝ) := (L / (4 * Real.pi)) •
    (phase L (0, 0) - phase L (0, -1) + phase L (-1, 0) - phase L (-1, -1))
  have hD : Continuous D := by unfold D; fun_prop
  have hp (L : ℝ) (n : ℤ × ℤ) : μ.Integrable (phase L n) := by
    have hc : Continuous (phase L n) := by unfold phase twoPointFourierPhase dot; fun_prop
    exact Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      simp [phase, twoPointFourierPhase, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
  have hmesh (L : ℝ) : (∫ᵛ x, mesh L x ∂[B; μ]) = twoPointFourierMeshTwo L μ := by
    dsimp only [mesh]
    rw [VectorMeasure.integral_smul, VectorMeasure.integral_sub
      (((hp L (0, 0)).sub (hp L (0, -1))).add (hp L (-1, 0))) (hp L (-1, -1)),
      VectorMeasure.integral_add ((hp L (0, 0)).sub (hp L (0, -1))) (hp L (-1, 0)),
      VectorMeasure.integral_sub (hp L (0, 0)) (hp L (0, -1))]
    rfl
  have hM : (∫⁻ x : ℝ × ℝ, ENNReal.ofReal (‖x‖^2) ∂μ.variation) ≠ ⊤ := by
    have h : (∫⁻ x : ℝ × ℝ, ‖‖x‖^2‖ₑ ∂μ.variation) ≠ ⊤ := hMoment.2.ne
    simpa only [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)] using h
  have ht : Tendsto (fun L : ℝ => ENNReal.ofReal (6 * Real.pi / L) *
      ∫⁻ x : ℝ × ℝ, ENNReal.ofReal (‖x‖^2) ∂μ.variation) atTop (𝓝 0) := by
    have hu : Tendsto (fun L : ℝ => 6 * Real.pi / L) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0)).const_mul (6 * Real.pi)
    have hv : Tendsto (fun L : ℝ => ENNReal.ofReal (6 * Real.pi / L)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hu
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hv (Or.inr hM)
  refine (VectorMeasure.tendsto_integral_of_L1 (B := B) (μ := μ) D
    hD.aestronglyMeasurable (Eventually.of_forall fun L =>
      (((hp L (0, 0)).sub (hp L (0, -1))).add (hp L (-1, 0))).sub (hp L (-1, -1))
        |>.smul (L / (4 * Real.pi))) ?_).congr hmesh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  have hm : Measurable (fun x : ℝ × ℝ => ENNReal.ofReal (‖x‖^2)) :=
    (ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)).measurable
  rw [← lintegral_const_mul _ hm]
  apply lintegral_mono
  intro x
  change ‖mesh L x - D x‖ₑ ≤ ENNReal.ofReal (6 * Real.pi / L) * ENNReal.ofReal (‖x‖^2)
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (norm_fourModeTwo_sub_linear_le hL x)

/-- Total variation controls the error at each antiperiodic mode after
testing the signed periodization of the planar coefficient. -/
theorem norm_twoPointFourier_sub_planar_le_wrappedVariation
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (j : Fin 2 ⊕ Fin 0) (n : ℤ × ℤ)
    (T P : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure T.variation] [IsFiniteMeasure P.variation] :
    let D := fun x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ => x (.inl 1) - x (.inl 0)
    ‖twoPointFourier (T.map D) (adaptedMode L n) - twoPointFourier (P.map D) (adaptedMode L n)‖ ≤
      (T - referenceUV_wrappedCoefficientReanchor L j P).variation.real Set.univ := by
  intro D
  let B := ContinuousLinearMap.mul ℝ ℂ
  let q := adaptedMode L n
  let W := referenceUV_wrappedCoefficientReanchor L j P
  let F (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) := twoPointFourierPhase q (D x)
  have finiteWrapped : IsFiniteMeasure W.variation :=
    isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L j P)
  have finiteDifference : IsFiniteMeasure (T-W).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hD : Measurable D := (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hQ : Continuous (twoPointFourierPhase q) := by unfold twoPointFourierPhase dot; fun_prop
  have hF : Measurable F := hQ.measurable.comp hD
  have hN : ∀ x, ‖F x‖ = 1 := fun x => by
    simp [F, twoPointFourierPhase, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hi (ν : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure ν.variation] :
      ν.Integrable F :=
    Integrable.of_bound hF.aestronglyMeasurable 1 (ae_of_all _ fun x => (hN x).le)
  have htest := wrappedTwoPointFourier_eq_pinned L hL n j P
  change twoPointFourier (W.map D) q = twoPointFourier (P.map D) q at htest
  rw [← htest]
  change ‖(∫ᵛ z, twoPointFourierPhase q z ∂[B; T.map D]) -
    (∫ᵛ z, twoPointFourierPhase q z ∂[B; W.map D])‖ ≤ _
  rw [VectorMeasure.integral_map hD hQ.aestronglyMeasurable (hi T),
    VectorMeasure.integral_map hD hQ.aestronglyMeasurable (hi W)]
  change ‖(∫ᵛ x, F x ∂[B; T]) - (∫ᵛ x, F x ∂[B; W])‖ ≤ (T-W).variation.real Set.univ
  rw [← VectorMeasure.integral_sub_vectorMeasure (hi T) (hi W)]
  have hB : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp [B]
  refine (VectorMeasure.norm_integral_le_integral_norm (μ := T-W) (B := B)).trans ?_
  simp only [hN, integral_const, smul_eq_mul, mul_one]
  exact mul_le_of_le_one_left (by positivity) hB

/-- The four-mode comparison costs one power of the period. A stretched
exponentially small wrapped variation therefore pays the Fourier mesh error. -/
theorem norm_twoPointFourierMeshTwo_sub_planar_le_wrappedVariation
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (j : Fin 2 ⊕ Fin 0)
    (T P : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure T.variation] [IsFiniteMeasure P.variation] :
    let D := fun x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ => x (.inl 1) - x (.inl 0)
    ‖twoPointFourierMeshTwo L (T.map D) - twoPointFourierMeshTwo L (P.map D)‖ ≤
      (L / Real.pi) * (T - referenceUV_wrappedCoefficientReanchor L j P).variation.real Set.univ := by
  intro D
  let E (n : ℤ × ℤ) := twoPointFourier (T.map D) (adaptedMode L n) -
      twoPointFourier (P.map D) (adaptedMode L n)
  have hE (n : ℤ × ℤ) := norm_twoPointFourier_sub_planar_le_wrappedVariation L hL j n T P
  have he : twoPointFourierMeshTwo L (T.map D) - twoPointFourierMeshTwo L (P.map D) =
      (L / (4 * Real.pi)) • (E (0,0) - E (0,-1) + E (-1,0) - E (-1,-1)) := by
    unfold twoPointFourierMeshTwo
    simp only [← smul_sub]
    congr 1
    unfold E
    abel
  rw [he, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (L / (4 * Real.pi)) * (‖E (0,0)‖ + ‖E (0,-1)‖ + ‖E (-1,0)‖ + ‖E (-1,-1)‖) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        ‖E (0,0) - E (0,-1) + E (-1,0) - E (-1,-1)‖ ≤
            ‖E (0,0) - E (0,-1) + E (-1,0)‖ + ‖E (-1,-1)‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add ((norm_add_le (E (0,0) - E (0,-1)) (E (-1,0))).trans
          (add_le_add (norm_sub_le (E (0,0)) (E (0,-1))) le_rfl)) le_rfl
    _ ≤ (L / (4 * Real.pi)) * (4 * (T - referenceUV_wrappedCoefficientReanchor L j P).variation.real Set.univ) :=
      mul_le_mul_of_nonneg_left (by linarith [hE (0,0), hE (0,-1), hE (-1,0), hE (-1,-1)]) (by positivity)
    _ = _ := by ring

end TiltedIsing.Impl.Reference.GMT20Parameters

