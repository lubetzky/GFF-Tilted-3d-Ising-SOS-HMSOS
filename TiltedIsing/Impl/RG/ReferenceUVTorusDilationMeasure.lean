-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusDilationKernel
public import TiltedIsing.Impl.RG.ReferenceUVTorusDilationLog
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientFamily
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! # Dilation covariance of the reference coefficient measures (O2, route (b))

Let `λ = 2^s`, `L' = λ L`, `M' + s = M`, and let `v'(z) = λ^{-2} v(λ^{-1} z)` be the dilated
potential on the torus of side `L'` (`referenceUV_dilatedPotential`). Under `x ↦ λ x` the
pinned product measure of the bare action is mapped to a constant multiple of the pinned
product measure on `L'` (each free site contributes the Jacobian `λ^{-2}`, each potential
factor `λ^{2}`), the occurrence covariance satisfies `C_L(x) = λ C_{L'}(λ x)`
(`referenceUV_torusOccurrenceCovariance_dilate`) and the selected logarithm is homogeneous of
degree `k` (the number of contracted pairs, `= (4r + 2q - f)/2` for every bare selection) in the
covariance (`ReferenceUVSelectedCoefficient.logCoord_covariance_smul`). Hence

`μ_{L, M, h, n} = F · (μ_{L', M', h - s, n}) ∘ (y ↦ λ y)^{-1}`

for the actual coefficient family, with the explicit real factor
`F = λ^{(4r+2q-f)/2} λ^{2r} (λ^{-2})^{2r+q-1}` (`referenceUV_torusCoefficient_dilate`).

## Statement
* `referenceUV_torusCoefficient_dilate`: helper (no source line). It is the change of variables
 `x ↦ 2^s x` in the definition of the coefficient measures together with the
 dilation of the shell kernels. Quantifiers: all `r q f`, `L > 0`, `s`,
 all `M, M'` with `M' + s = M`, all `h, n, χ, α, j`. Premises: `v` continuous and bounded
 (`‖v z‖ ≤ B`); both are discharged in the consumer by `ReferenceUVTorusPotentialBounds`.
 The factor `referenceUV_dilationFactor r q f s` is explicit and does not depend on
 `L, M, h, n, χ, α, j, v`.
-/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal Pointwise

namespace TiltedIsing.Impl.RG

theorem referenceUV_two_zpow_pos (s : ℤ) : (0 : ℝ) < (2 : ℝ)^s := zpow_pos (by norm_num) s

/-- The rescaling `T_{2^s L} → T_L`, `z ↦ 2^{-s} z`. -/
@[expose] noncomputable def referenceUV_torusDilationBack (L : ℝ) (hL : 0 < L) (s : ℤ) :
    ReferenceUVSquareTorus ((2 : ℝ)^s * L) → ReferenceUVSquareTorus L :=
  Prod.map
    (AddCircle.equivAddCircle ((2 : ℝ)^s * L) L (mul_pos (referenceUV_two_zpow_pos s) hL).ne'
      hL.ne')
    (AddCircle.equivAddCircle ((2 : ℝ)^s * L) L (mul_pos (referenceUV_two_zpow_pos s) hL).ne'
      hL.ne')

theorem referenceUV_torusDilationBack_continuous (L : ℝ) (hL : 0 < L) (s : ℤ) :
    Continuous (referenceUV_torusDilationBack L hL s) :=
  (AddCircle.continuous_equivAddCircle _ _ _ _).prodMap
    (AddCircle.continuous_equivAddCircle _ _ _ _)

theorem referenceUV_torusDilationBack_toSquareTorus (L : ℝ) (hL : 0 < L) (s : ℤ)
    (y : ℝ × ℝ) :
    referenceUV_torusDilationBack L hL s
        (referenceUV_toSquareTorus ((2 : ℝ)^s * L) ((2 : ℝ)^s • y)) =
      referenceUV_toSquareTorus L y := by
  have h2 := (referenceUV_two_zpow_pos s).ne'
  have hL0 := hL.ne'
  simp only [referenceUV_torusDilationBack, referenceUV_toSquareTorus, Prod.map_apply,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, AddCircle.equivAddCircle_apply_mk]
  refine Prod.ext (congrArg _ ?_) (congrArg _ ?_) <;> field_simp

/-- The dilated potential `v'(z) = 2^{-2s} v(2^{-s} z)` on the torus of side `2^s L`. -/
@[expose] noncomputable def referenceUV_dilatedPotential (L : ℝ) (hL : 0 < L) (s : ℤ)
    (v : ReferenceUVSquareTorus L → ℂ) : ReferenceUVSquareTorus ((2 : ℝ)^s * L) → ℂ :=
  fun z => ((((2 : ℝ)^s)^2)⁻¹ : ℝ) * v (referenceUV_torusDilationBack L hL s z)

theorem referenceUV_dilatedPotential_toSquareTorus (L : ℝ) (hL : 0 < L) (s : ℤ)
    (v : ReferenceUVSquareTorus L → ℂ) (y : ℝ × ℝ) :
    referenceUV_dilatedPotential L hL s v
        (referenceUV_toSquareTorus ((2 : ℝ)^s * L) ((2 : ℝ)^s • y)) =
      ((((2 : ℝ)^s)^2)⁻¹ : ℝ) * v (referenceUV_toSquareTorus L y) := by
  rw [referenceUV_dilatedPotential, referenceUV_torusDilationBack_toSquareTorus]

/-- The explicit factor of the dilation identity. -/
@[expose] noncomputable def referenceUV_dilationFactor (r q f : ℕ) (s : ℤ) : ℝ :=
  ((2 : ℝ)^s)^((4*r+2*q-f)/2) * (((((2 : ℝ)^s)⁻¹)^2)^(2*r+q-1) * (((2 : ℝ)^s)^2)^r)

/-! ### Vector-measure bookkeeping -/

private theorem vmap_map {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : VectorMeasure X ℂ) {f : X → Y} {g : Y → Z} (hf : Measurable f)
    (hg : Measurable g) : (μ.map f).map g = μ.map (g ∘ f) := by
  ext A hA
  rw [VectorMeasure.map_apply _ hg hA, VectorMeasure.map_apply _ hf (hg hA),
    VectorMeasure.map_apply _ (hg.comp hf) hA]
  rfl

private theorem vmap_sum {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (s : Finset ι) (μ : ι → VectorMeasure X ℂ) (f : X → Y) :
    (∑ i ∈ s, μ i).map f = ∑ i ∈ s, (μ i).map f :=
  map_sum (VectorMeasure.mapGm f) μ s

private theorem vreal_smul_eq {X : Type*} [MeasurableSpace X] (c : ℝ) (μ : VectorMeasure X ℂ) :
    c • μ = (c : ℂ) • μ := by
  ext A hA
  simp [Complex.real_smul]

private theorem withDensity_smul_density {X : Type*} [MeasurableSpace X]
    (μ : VectorMeasure X ℂ) (F : X → ℂ) (c : ℝ) :
    μ.withDensity (fun x => c • F x) (ContinuousLinearMap.mul ℝ ℂ) =
      c • μ.withDensity F (ContinuousLinearMap.mul ℝ ℂ) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_smul]
    exact VectorMeasure.withDensity_fun_zero
  by_cases hF : μ.Integrable F
  · have hcF : μ.Integrable (fun x => c • F x) := hF.smul c
    ext A hA
    rw [VectorMeasure.withDensity_apply hcF, FunLike.coe_smul, Pi.smul_apply,
      VectorMeasure.withDensity_apply hF]
    exact VectorMeasure.integral_fun_smul _ _ c F
  · have hcF : ¬ μ.Integrable (fun x => c • F x) := by
      intro h
      apply hF
      have h' := h.smul c⁻¹
      have he : (c⁻¹ • fun x => c • F x) = F := by
        funext x
        simp only [Pi.smul_apply, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rwa [he] at h'
    simp only [VectorMeasure.withDensity, dite_eq_right hF, dite_eq_right hcF, smul_zero]

private theorem withDensity_smul_measure {X : Type*} [MeasurableSpace X]
    (μ : VectorMeasure X ℂ) (F : X → ℂ) (c : ℝ) :
    (c • μ).withDensity F (ContinuousLinearMap.mul ℝ ℂ) =
      c • μ.withDensity F (ContinuousLinearMap.mul ℝ ℂ) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  by_cases hF : μ.Integrable F
  · have hcF := hF.smul_vectorMeasure c
    ext A hA
    rw [VectorMeasure.withDensity_apply hcF, FunLike.coe_smul, Pi.smul_apply,
      VectorMeasure.withDensity_apply hF, VectorMeasure.restrict_smul,
      VectorMeasure.integral_smul_vectorMeasure]
  · have hcF : ¬ (c • μ).Integrable F := by
      intro h
      apply hF
      have := h.smul_vectorMeasure c⁻¹
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
    simp only [VectorMeasure.withDensity, dite_eq_right hF, dite_eq_right hcF, smul_zero]

private theorem map_withDensity_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : VectorMeasure X ℂ) (e : X ≃ᵐ Y) (F : Y → ℂ) :
    ((μ.map e).withDensity F (ContinuousLinearMap.mul ℝ ℂ)) =
      (μ.withDensity (fun x => F (e x)) (ContinuousLinearMap.mul ℝ ℂ)).map e := by
  have hiff : (μ.map e).Integrable F ↔ μ.Integrable (fun x => F (e x)) :=
    e.measurableEmbedding.integrable_map_vectorMeasure (μ := μ) (f := F)
  by_cases hF : μ.Integrable (fun x => F (e x))
  · have hi := hiff.mpr hF
    apply VectorMeasure.ext
    intro A hA
    rw [VectorMeasure.map_apply _ e.measurable hA, VectorMeasure.withDensity_apply hi,
      VectorMeasure.withDensity_apply hF, VectorMeasure.setIntegral_map_equiv hA]
  · have hi : ¬ (μ.map e).Integrable F := fun h => hF (hiff.mp h)
    simp only [VectorMeasure.withDensity, dite_eq_right hF, dite_eq_right hi,
      VectorMeasure.map_zero]

/-! ### The pinned product measure -/

private theorem prod_ite_anchor {N : ℕ} (a : Fin N) (c : ℝ≥0∞) :
    ∏ i : Fin N, (if i = a then (1 : ℝ≥0∞) else c) = c ^ (N - 1) := by
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
    Fintype.card_fin]

private theorem site_preimage (L : ℝ) (s : ℤ) (S : Set (ℝ × ℝ))
    (hS : MeasurableSet S) :
    (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L / 2)))
        ((fun y : ℝ × ℝ => (2 : ℝ)^s • y) ⁻¹' S) =
      ENNReal.ofReal ((((2 : ℝ)^s)⁻¹)^2) *
        (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) ((2 : ℝ)^s * L / 2))) S := by
  have hl2 := referenceUV_two_zpow_pos s
  have hpre : MeasurableSet ((fun y : ℝ × ℝ => (2 : ℝ)^s • y) ⁻¹' S) :=
    hS.preimage (measurable_const_smul _)
  rw [Measure.restrict_apply hpre, Measure.restrict_apply hS]
  have hset : (fun y : ℝ × ℝ => (2 : ℝ)^s • y) ⁻¹' S ∩ Metric.closedBall 0 (L / 2) =
      ((2 : ℝ)^s)⁻¹ • (S ∩ Metric.closedBall 0 ((2 : ℝ)^s * L / 2)) := by
    ext y
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hl2.ne'), inv_inv]
    simp only [mem_inter_iff, mem_preimage, Metric.mem_closedBall, dist_zero_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos hl2]
    constructor
    · rintro ⟨h₁, h₂⟩
      refine ⟨h₁, ?_⟩
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h₂ hl2.le
    · rintro ⟨h₁, h₂⟩
      refine ⟨h₁, ?_⟩
      rw [mul_div_assoc] at h₂
      exact le_of_mul_le_mul_left h₂ hl2
  rw [hset, Measure.addHaar_smul]
  congr 2
  simp

/-- Lebesgue measure on the central square under the dilation `y ↦ 2^s y`. -/
theorem referenceUV_closedBall_map_dilate (L : ℝ) (s : ℤ) :
    (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L / 2))).map (fun y => (2 : ℝ)^s • y) =
      ENNReal.ofReal ((((2 : ℝ)^s)⁻¹)^2) •
        volume.restrict (Metric.closedBall (0 : ℝ × ℝ) ((2 : ℝ)^s * L / 2)) := by
  ext S hS
  rw [Measure.map_apply (measurable_const_smul _) hS, Measure.smul_apply, smul_eq_mul]
  exact site_preimage L s S hS

private theorem site_measure_preimage (L : ℝ) (s : ℤ) {N : ℕ} (a i : Fin N)
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    (if i = a then Measure.dirac (0 : ℝ × ℝ)
        else volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L / 2)))
        ((fun y : ℝ × ℝ => (2 : ℝ)^s • y) ⁻¹' S) =
      (if i = a then (1 : ℝ≥0∞) else ENNReal.ofReal ((((2 : ℝ)^s)⁻¹)^2)) *
        (if i = a then Measure.dirac (0 : ℝ × ℝ)
          else volume.restrict (Metric.closedBall (0 : ℝ × ℝ) ((2 : ℝ)^s * L / 2))) S := by
  split_ifs
  · rw [one_mul, Measure.dirac_apply, Measure.dirac_apply]
    by_cases h0 : (0 : ℝ × ℝ) ∈ S <;> simp [Set.indicator, h0]
  · exact site_preimage L s S hS

private theorem site_isFinite (R : ℝ) {N : ℕ} (a i : Fin N) :
    IsFiniteMeasure (if i = a then Measure.dirac (0 : ℝ × ℝ)
      else volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)) := by
  split_ifs
  · infer_instance
  · exact isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne

/-- The product of the pinned site measures on the dilated torus. -/
private theorem pinnedProduct_dilate (L : ℝ) (s : ℤ) {N : ℕ} (a : Fin N) :
    (Measure.pi (fun i : Fin N => if i = a then Measure.dirac (0 : ℝ × ℝ)
        else volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L / 2)))).map
          (MeasurableEquiv.smul₀ ((2 : ℝ)^s) (referenceUV_two_zpow_pos s).ne') =
      ENNReal.ofReal ((((2 : ℝ)^s)⁻¹)^2) ^ (N - 1) •
        Measure.pi (fun i : Fin N => if i = a then Measure.dirac (0 : ℝ × ℝ)
          else volume.restrict (Metric.closedBall (0 : ℝ × ℝ) ((2 : ℝ)^s * L / 2))) := by
  set c := ENNReal.ofReal ((((2 : ℝ)^s)⁻¹)^2) ^ (N - 1)
  have hc0 : c ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hct : c ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have := fun i => site_isFinite ((2 : ℝ)^s * L / 2) a i
  have hpi : Measure.pi (fun i : Fin N => if i = a then Measure.dirac (0 : ℝ × ℝ)
        else volume.restrict (Metric.closedBall (0 : ℝ × ℝ) ((2 : ℝ)^s * L / 2))) =
      c⁻¹ • (Measure.pi (fun i : Fin N => if i = a then Measure.dirac (0 : ℝ × ℝ)
        else volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L / 2)))).map
          (MeasurableEquiv.smul₀ ((2 : ℝ)^s) (referenceUV_two_zpow_pos s).ne') := by
    refine Measure.pi_eq (fun S hS => ?_)
    have := fun i => site_isFinite (L / 2) a i
    rw [Measure.smul_apply, Measure.map_apply (MeasurableEquiv.measurable _)
      (MeasurableSet.univ_pi hS)]
    have hpre : (MeasurableEquiv.smul₀ ((2 : ℝ)^s) (referenceUV_two_zpow_pos s).ne' :
          (Fin N → ℝ × ℝ) ≃ᵐ (Fin N → ℝ × ℝ)) ⁻¹' Set.univ.pi S =
        Set.univ.pi (fun i => (fun y : ℝ × ℝ => (2 : ℝ)^s • y) ⁻¹' S i) := by
      ext x
      simp
    rw [hpre, Measure.pi_pi]
    simp only [site_measure_preimage L s a _ _ (hS _), Finset.prod_mul_distrib,
      prod_ite_anchor a, smul_eq_mul]
    rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]
  rw [hpi, smul_smul, ENNReal.mul_inv_cancel hc0 hct, one_smul]

private theorem toSquareTorus_continuous (L : ℝ) : Continuous (referenceUV_toSquareTorus L) :=
  ((AddCircle.continuous_mk' L).comp continuous_fst).prodMk
    ((AddCircle.continuous_mk' L).comp continuous_snd)

private theorem barePotentialProduct_integrable {r q : ℕ} (L : ℝ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (B : ℝ) (hB : ∀ z, ‖v z‖ ≤ B)
    (ν : Fin (2*r+q) → Measure (ℝ × ℝ)) [∀ i, IsFiniteMeasure (ν i)] :
    Integrable (fun x : ReferenceUVBarePositions r q => ∏ i : Fin r,
      v (referenceUV_toSquareTorus L (x (referenceUV_barePair i 0) -
        x (referenceUV_barePair i 1)))) (Measure.pi ν) := by
  have hc : Continuous (fun x : ReferenceUVBarePositions r q => ∏ i : Fin r,
      v (referenceUV_toSquareTorus L (x (referenceUV_barePair i 0) -
        x (referenceUV_barePair i 1)))) :=
    continuous_finsetProd _ (fun i _ => hv.comp ((toSquareTorus_continuous L).comp
      ((continuous_apply _).sub (continuous_apply _))))
  refine Integrable.of_bound hc.aestronglyMeasurable (B ^ r) (Filter.Eventually.of_forall
    (fun x => ?_))
  rw [norm_prod]
  calc ∏ i : Fin r, ‖v (referenceUV_toSquareTorus L _)‖ ≤ ∏ _i : Fin r, B :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hB _)
    _ = B ^ r := by simp

/-- **The pinned bare measure under dilation.** -/
theorem referenceUV_barePinnedMeasure_dilate {r q : ℕ} (L : ℝ) (hL : 0 < L) (s : ℤ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (B : ℝ) (hB : ∀ z, ‖v z‖ ≤ B)
    (a : Fin (2*r+q)) :
    (referenceUV_barePinnedMeasure L v a).map
        (MeasurableEquiv.smul₀ ((2 : ℝ)^s) (referenceUV_two_zpow_pos s).ne') =
      (((((2 : ℝ)^s)⁻¹)^2)^(2*r+q-1) * (((2 : ℝ)^s)^2)^r) •
        referenceUV_barePinnedMeasure ((2 : ℝ)^s * L)
          (referenceUV_dilatedPotential L hL s v) a := by
  set Φ := (MeasurableEquiv.smul₀ ((2 : ℝ)^s) (referenceUV_two_zpow_pos s).ne' :
    ReferenceUVBarePositions r q ≃ᵐ ReferenceUVBarePositions r q)
  have hl2 := referenceUV_two_zpow_pos s
  set ν := fun i : Fin (2*r+q) => if i = a then Measure.dirac (0 : ℝ × ℝ)
    else volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L / 2))
  set ν' := fun i : Fin (2*r+q) => if i = a then Measure.dirac (0 : ℝ × ℝ)
    else volume.restrict (Metric.closedBall (0 : ℝ × ℝ) ((2 : ℝ)^s * L / 2))
  have : ∀ i, IsFiniteMeasure (ν i) := fun i => site_isFinite (L / 2) a i
  have : ∀ i, IsFiniteMeasure (ν' i) := fun i => site_isFinite ((2 : ℝ)^s * L / 2) a i
  set v' := referenceUV_dilatedPotential L hL s v
  set F := fun x : ReferenceUVBarePositions r q => ∏ i : Fin r,
    v (referenceUV_toSquareTorus L (x (referenceUV_barePair i 0) - x (referenceUV_barePair i 1)))
  set F' := fun x : ReferenceUVBarePositions r q => ∏ i : Fin r,
    v' (referenceUV_toSquareTorus ((2 : ℝ)^s * L)
      (x (referenceUV_barePair i 0) - x (referenceUV_barePair i 1)))
  have hv' : Continuous v' := continuous_const.mul
    (hv.comp (referenceUV_torusDilationBack_continuous L hL s))
  have hB' : ∀ z, ‖v' z‖ ≤ (((2 : ℝ)^s)^2)⁻¹ * B := by
    intro z
    simp only [v', referenceUV_dilatedPotential, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (hB _) (by positivity)
  have hFi : Integrable F (Measure.pi ν) := barePotentialProduct_integrable L v hv B hB ν
  have hF'i : Integrable F' (Measure.pi ν') :=
    barePotentialProduct_integrable _ v' hv' _ hB' ν'
  have hFΦ : ∀ x, F' (Φ x) = ((((2 : ℝ)^s)^2)⁻¹ ^ r : ℝ) * F x := by
    intro x
    simp only [F, F', Φ, MeasurableEquiv.coe_smul₀, Pi.smul_apply, ← smul_sub]
    rw [Finset.prod_congr rfl (fun i _ => referenceUV_dilatedPotential_toSquareTorus L hL s v _),
      Finset.prod_mul_distrib]
    simp
  have hmap := pinnedProduct_dilate L s a (N := 2*r+q)
  have hc : (ENNReal.ofReal ((((2 : ℝ)^s)⁻¹)^2) ^ (2*r+q - 1)).toReal =
      ((((2 : ℝ)^s)⁻¹)^2)^(2*r+q-1) := by
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
  ext A hA
  rw [VectorMeasure.map_apply _ Φ.measurable hA, FunLike.coe_smul, Pi.smul_apply]
  simp only [referenceUV_barePinnedMeasure]
  rw [withDensityᵥ_apply hFi (Φ.measurable hA), withDensityᵥ_apply hF'i hA]
  have hpi' : Measure.pi ν' = (ENNReal.ofReal ((((2 : ℝ)^s)⁻¹)^2) ^ (2*r+q - 1))⁻¹ •
      (Measure.pi ν).map Φ := by
    rw [hmap, smul_smul, ENNReal.inv_mul_cancel (pow_ne_zero _
      (ENNReal.ofReal_pos.mpr (by positivity)).ne') (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
      one_smul]
  change ∫ x in Φ ⁻¹' A, F x ∂Measure.pi ν = _ • ∫ x in A, F' x ∂Measure.pi ν'
  rw [hpi', Measure.restrict_smul, integral_smul_measure, setIntegral_map_equiv]
  simp only [hFΦ]
  rw [integral_const_mul, ENNReal.toReal_inv, hc]
  have hk' : (((((2 : ℝ)^s)⁻¹)^2)^(2*r+q-1) * (((2 : ℝ)^s)^2)^r) *
      (((((2 : ℝ)^s)⁻¹)^2)^(2*r+q-1))⁻¹ * ((((2 : ℝ)^s)^2)⁻¹)^r = 1 := by
    have : (2 : ℝ)^s ≠ 0 := hl2.ne'
    field_simp
    rw [← mul_pow, mul_one_div_cancel (pow_ne_zero 2 this), one_pow]
  rw [smul_smul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, hk', Complex.ofReal_one,
    one_mul]

/-! ### The bare selected coefficients -/

/-- Every bare selection with `f` retained slots has `(4r + 2q - f)/2` contracted pairs. -/
theorem referenceUV_bareSelected_contractedPairs {r q f : ℕ} (L : ℝ)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) :
    (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs = (4*r+2*q-f)/2 := by
  have hs := (Finset.mem_filter.mp s.property).2
  have hcard := Fintype.card_congr (firstTreeBalancedRoleEnum (referenceUV_bareRole s.val) hs.1)
  rw [Fintype.card_fin, Fintype.card_fin, hs.2] at hcard
  have hN : Fintype.card (JetKernelOneStepInputSlots (referenceUV_bareDegree r q)) =
      4*r + 2*q := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_add]
    have h₁ : ∀ i : Fin r, referenceUV_bareDegree r q (Fin.castAdd q i) = 4 := fun i => by
      simp [referenceUV_bareDegree, i.isLt]
    have h₂ : ∀ i : Fin q, referenceUV_bareDegree r q (Fin.natAdd r i) = 2 := fun i => by
      simp [referenceUV_bareDegree]
    simp only [h₁, h₂, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  change firstTreeRoleCount (referenceUV_bareRole s.val) .fastBlack = _
  omega

/-- The bare selected logarithm under dilation. -/
theorem referenceUV_bareSelected_logDensity_dilate {r q f : ℕ} (L : ℝ) (hL : 0 < L) (s : ℤ)
    (hL' : 0 < (2 : ℝ)^s * L) (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (sel : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (M M' : ℕ) (hM : (M' : ℤ) + s = M) (h : ℤ) (n : ℕ) (x : ReferenceUVBarePositions r q) :
    (referenceUV_bareSelectedCoefficient L v χ sel j).logDensity L hL M h n x =
      (((2 : ℝ)^s)^((4*r+2*q-f)/2) : ℝ) •
        (referenceUV_bareSelectedCoefficient ((2 : ℝ)^s * L)
          (referenceUV_dilatedPotential L hL s v) χ sel j).logDensity
            ((2 : ℝ)^s * L) hL' M' (h - s) n ((2 : ℝ)^s • x) := by
  rw [ReferenceUVSelectedCoefficient.logDensity_eq_coord,
    ReferenceUVSelectedCoefficient.logDensity_eq_coord,
    referenceUV_torusOccurrenceCovariance_dilate L hL s hL' M M' hM h n,
    ReferenceUVSelectedCoefficient.logCoord_covariance_smul, Complex.real_smul]
  push_cast
  congr 1
  rw [referenceUV_bareSelected_contractedPairs]

/-- The dilation of the output coordinates. -/
@[expose] noncomputable def referenceUV_outputContraction {I : Type*} (s : ℤ) :
    (I → ℝ × ℝ) → (I → ℝ × ℝ) :=
  fun y => ((2 : ℝ)^s)⁻¹ • y

theorem referenceUV_outputContraction_measurable {I : Type*} [Finite I] (s : ℤ) :
    Measurable (referenceUV_outputContraction (I := I) s) :=
  measurable_const_smul _

/-- **One bare selection under dilation.** -/
theorem referenceUV_bareSelected_anchoredLog_dilate {r q f : ℕ} (L : ℝ) (hL : 0 < L) (s : ℤ)
    (hL' : 0 < (2 : ℝ)^s * L) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (B : ℝ)
    (hB : ∀ z, ‖v z‖ ≤ B) (χ : Fin q → Bool) (sel : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (M M' : ℕ) (hM : (M' : ℤ) + s = M) (h : ℤ) (n : ℕ) :
    (referenceUV_bareSelectedCoefficient L v χ sel j).anchoredLog L hL M h n j =
      referenceUV_dilationFactor r q f s •
        ((referenceUV_bareSelectedCoefficient ((2 : ℝ)^s * L)
          (referenceUV_dilatedPotential L hL s v) χ sel j).anchoredLog
            ((2 : ℝ)^s * L) hL' M' (h - s) n j).map (referenceUV_outputContraction s) := by
  set a := referenceUV_bareSelectedCoefficient L v χ sel j
  set a' := referenceUV_bareSelectedCoefficient ((2 : ℝ)^s * L)
    (referenceUV_dilatedPotential L hL s v) χ sel j
  set Φ := (MeasurableEquiv.smul₀ ((2 : ℝ)^s) (referenceUV_two_zpow_pos s).ne' :
    ReferenceUVBarePositions r q ≃ᵐ ReferenceUVBarePositions r q)
  set P : ReferenceUVBarePositions r q → (Fin f ⊕ Fin q) → ℝ × ℝ :=
    referenceUV_reanchor j ∘ a.positions
  set ψ := referenceUV_outputContraction (I := Fin f ⊕ Fin q) s
  have hPm : Measurable P := (referenceUV_reanchor_measurable j).comp
    (Measurable.of_eval (fun i => measurable_pi_apply _))
  have hψm : Measurable ψ := referenceUV_outputContraction_measurable s
  have hpos : ∀ x, a.positions (Φ x) = (2 : ℝ)^s • a.positions x := fun x => rfl
  have hP : P = ψ ∘ (P ∘ Φ) := by
    funext x
    change P x = ((2 : ℝ)^s)⁻¹ • referenceUV_reanchor j (a.positions (Φ x))
    rw [hpos x]
    have hr : referenceUV_reanchor j ((2 : ℝ)^s • a.positions x) =
        (2 : ℝ)^s • referenceUV_reanchor j (a.positions x) := by
      funext i
      simp [referenceUV_reanchor, smul_sub]
    rw [hr, inv_smul_smul₀ (referenceUV_two_zpow_pos s).ne']
    rfl
  have hμ : a.measure.map Φ =
      (((((2 : ℝ)^s)⁻¹)^2)^(2*r+q-1) * (((2 : ℝ)^s)^2)^r) • a'.measure :=
    referenceUV_barePinnedMeasure_dilate L hL s v hv B hB _
  set G := a'.logDensity ((2 : ℝ)^s * L) hL' M' (h - s) n
  have hld : a.logDensity L hL M h n =
      fun x => (((2 : ℝ)^s)^((4*r+2*q-f)/2) : ℝ) • G (Φ x) := by
    funext x
    exact referenceUV_bareSelected_logDensity_dilate L hL s hL' v χ sel j M M' hM h n x
  unfold ReferenceUVSelectedCoefficient.anchoredLog
  change (a.measure.withDensity (a.logDensity L hL M h n)
    (ContinuousLinearMap.mul ℝ ℂ)).map P = _
  rw [hld, withDensity_smul_density, hP, ← vmap_map _ (hPm.comp Φ.measurable) hψm,
    ← vmap_map _ Φ.measurable hPm, VectorMeasure.map_smul, ← map_withDensity_equiv, hμ,
    withDensity_smul_measure, VectorMeasure.map_smul, VectorMeasure.map_smul,
    VectorMeasure.map_smul, VectorMeasure.map_smul, smul_smul]
  rfl

/-- **The ordered coefficients under dilation.** -/
theorem referenceUV_torusOrderedCoefficient_dilate {r q f : ℕ} (L : ℝ) (hL : 0 < L) (s : ℤ)
    (hL' : 0 < (2 : ℝ)^s * L) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (B : ℝ)
    (hB : ∀ z, ‖v z‖ ≤ B) (M M' : ℕ) (hM : (M' : ℤ) + s = M) (h : ℤ) (n : ℕ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    referenceUV_torusOrderedCoefficient (r := r) L hL v χ α M h n j =
      (referenceUV_dilationFactor r q f s : ℂ) •
        (referenceUV_torusOrderedCoefficient (r := r) ((2 : ℝ)^s * L) hL'
          (referenceUV_dilatedPotential L hL s v) χ α M' (h - s) n j).map
            (referenceUV_outputContraction s) := by
  unfold referenceUV_torusOrderedCoefficient referenceUV_anchoredCoefficient
  rw [VectorMeasure.map_smul (M := ℂ) (R := ℂ), vmap_sum]
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro sel _
  rw [referenceUV_bareSelected_anchoredLog_dilate L hL s hL' v hv B hB χ sel j M M' hM h n,
    vreal_smul_eq, smul_comm]

private theorem symmetrize_dilate {f q : ℕ} (s : ℤ) (F : ℂ)
    (W W' : (Fin q → Bool) → (Fin f → Bool × Bool) → (Fin f ⊕ Fin q) →
      VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (hW : ∀ χ α j, W χ α j = F • (W' χ α j).map (referenceUV_outputContraction s))
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    referenceUV_symmetrizeCoefficient W χ α j =
      F • (referenceUV_symmetrizeCoefficient W' χ α j).map (referenceUV_outputContraction s) := by
  have hperm : ∀ e : (Fin f ⊕ Fin q) ≃ (Fin f ⊕ Fin q),
      Measurable (fun x : (Fin f ⊕ Fin q) → ℝ × ℝ => x ∘ e) :=
    fun e => Measurable.of_eval (fun i => measurable_pi_apply _)
  have hψm := referenceUV_outputContraction_measurable (I := Fin f ⊕ Fin q) s
  unfold referenceUV_symmetrizeCoefficient
  simp only [hW]
  rw [VectorMeasure.map_smul (M := ℂ) (R := ℂ), vmap_sum]
  simp only [vmap_sum, VectorMeasure.map_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro t _
  rw [vmap_map _ hψm (hperm _), vmap_map _ (hperm _) hψm]
  simp only [smul_smul]
  congr 1
  ring

/-- **Dilation covariance of the actual reference coefficient family.** For `L' = 2^s L` and
`M' + s = M`, the coefficient measure on the torus of side `L` at scale `h` is the explicit
multiple `referenceUV_dilationFactor r q f s` of the pushforward under `y ↦ 2^{-s} y` of the
coefficient measure on the torus of side `L'` at scale `h - s`, with the dilated potential. -/
theorem referenceUV_torusCoefficient_dilate {r q f : ℕ} (L : ℝ) (hL : 0 < L) (s : ℤ)
    (hL' : 0 < (2 : ℝ)^s * L) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (B : ℝ)
    (hB : ∀ z, ‖v z‖ ≤ B) (M M' : ℕ) (hM : (M' : ℤ) + s = M) (h : ℤ) (n : ℕ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    referenceUV_torusCoefficient (r := r) L hL v χ α M h n j =
      (referenceUV_dilationFactor r q f s : ℂ) •
        (referenceUV_torusCoefficient (r := r) ((2 : ℝ)^s * L) hL'
          (referenceUV_dilatedPotential L hL s v) χ α M' (h - s) n j).map
            (referenceUV_outputContraction s) := by
  unfold referenceUV_torusCoefficient
  exact symmetrize_dilate s _ _ _
    (fun χ' α' j' => referenceUV_torusOrderedCoefficient_dilate L hL s hL' v hv B hB M M' hM h n
      χ' α' j') χ α j

end TiltedIsing.Impl.RG
