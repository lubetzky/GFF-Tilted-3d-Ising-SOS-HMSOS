-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ergodic.Correction
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Dynamics.Ergodic.Function
public import Mathlib.CategoryTheory.Types.Basic

import Mathlib.Tactic

/-!
# Ergodic correction for a stationary field

The Koopman realization of the stationary-field argument in
§6.2 [`sec:transfer-criteria`].
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl

/-- A measure-preserving, ergodic action of `ℤ × ℤ`, in the set formulation of ergodicity.
The use of measurable equivalences records that a stationary field indexed by `ℤ²` has shifts
for every positive and negative index. See §6.2 [`sec:transfer-criteria`]. -/
structure ErgodicCorrectionFieldAction (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) where
  shift : ℤ × ℤ → Ω ≃ᵐ Ω
  shift_zero : shift (0, 0) = MeasurableEquiv.refl Ω
  shift_add (x y : ℤ × ℤ) : shift (x + y) = (shift y).trans (shift x)
  measurePreserving (x : ℤ × ℤ) : MeasurePreserving (shift x) μ μ
  ergodic (s : Set Ω) (hs : MeasurableSet s)
    (hi₁ : (shift (1, 0) ⁻¹' s) =ᵐ[μ] s)
    (hi₂ : (shift (0, 1) ⁻¹' s) =ᵐ[μ] s) : μ s = 0 ∨ μ sᶜ = 0

namespace ErgodicCorrectionFieldAction

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The linear isometry given by composition with a measure-preserving shift. -/
noncomputable def koopmanLinear (A : ErgodicCorrectionFieldAction Ω μ) (x : ℤ × ℤ) :
    Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (p := (2 : ℝ≥0∞)) (A.shift x)
    (A.measurePreserving x)

omit [IsProbabilityMeasure μ] in
theorem koopmanLinear_surjective (A : ErgodicCorrectionFieldAction Ω μ)
    (x : ℤ × ℤ) : Function.Surjective (A.koopmanLinear x) := by
  intro g
  refine ⟨Lp.compMeasurePreserving (A.shift (-x)) (A.measurePreserving (-x)) g, ?_⟩
  have hcomp := Lp.compMeasurePreserving_comp_apply g
    (A.measurePreserving (-x)) (A.measurePreserving x)
  have hidx : A.shift (-x) ∘ A.shift x = id := by
    funext ω
    have h := congrArg (fun e : Ω ≃ᵐ Ω => e ω) (A.shift_add (-x) x)
    have hzero : (-x) + x = (0, 0) := by ext <;> simp
    rw [hzero, A.shift_zero] at h
    simpa [MeasurableEquiv.trans_apply] using h.symm
  change Lp.compMeasurePreserving (A.shift x) (A.measurePreserving x)
      (Lp.compMeasurePreserving (A.shift (-x)) (A.measurePreserving (-x)) g) = g
  simpa [hidx] using hcomp.symm

/-- The Koopman operator associated to an element of the action. -/
noncomputable def koopman (A : ErgodicCorrectionFieldAction Ω μ) (x : ℤ × ℤ) :
    Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ :=
  LinearIsometryEquiv.ofSurjective (A.koopmanLinear x) (A.koopmanLinear_surjective x)

@[simp]
theorem koopman_apply (A : ErgodicCorrectionFieldAction Ω μ) (x : ℤ × ℤ)
    (g : Lp ℝ 2 μ) :
    A.koopman x g = Lp.compMeasurePreserving (A.shift x) (A.measurePreserving x) g := by
  rw [koopman]
  exact congrFun
    (LinearIsometryEquiv.coe_ofSurjective (A.koopmanLinear x) (A.koopmanLinear_surjective x)) g

/-- The action on `L²(μ)`; it is the Koopman representation of the given shifts. -/
noncomputable def koopmanSystem (A : ErgodicCorrectionFieldAction Ω μ) :
    ErgodicShiftSystem (Lp ℝ 2 μ) where
  shift := A.koopman
  shift_zero := by
    apply LinearIsometryEquiv.ext
    intro g
    rw [koopman_apply]
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving g (A.measurePreserving (0, 0))]
      with ω hω
    simpa [A.shift_zero] using hω
  shift_add x y := by
    apply LinearIsometryEquiv.ext
    intro g
    rw [LinearIsometryEquiv.trans_apply]
    change A.koopman (x + y) g = A.koopman y (A.koopman x g)
    rw [koopman_apply, koopman_apply, koopman_apply]
    have hcomp := Lp.compMeasurePreserving_comp_apply g
      (A.measurePreserving x) (A.measurePreserving y)
    have hfun : (A.shift (x + y) : Ω → Ω) = A.shift x ∘ A.shift y := by
      funext ω
      have h := congrArg (fun e : Ω ≃ᵐ Ω => e ω) (A.shift_add x y)
      simpa [MeasurableEquiv.trans_apply] using h
    have hleft : Lp.compMeasurePreserving (A.shift (x + y))
        (A.measurePreserving (x + y)) g =
        Lp.compMeasurePreserving (A.shift x ∘ A.shift y)
          ((A.measurePreserving x).comp (A.measurePreserving y)) g := by
      apply Lp.ext
      have h₁ := Lp.coeFn_compMeasurePreserving g (A.measurePreserving (x + y))
      have h₂ := Lp.coeFn_compMeasurePreserving g
        ((A.measurePreserving x).comp (A.measurePreserving y))
      filter_upwards [h₁, h₂] with ω h₁ h₂
      calc
        _ = g (A.shift (x + y) ω) := h₁
        _ = g ((A.shift x ∘ A.shift y) ω) := congrArg g (congrFun hfun ω)
        _ = _ := h₂.symm
    exact hleft.trans hcomp
  one := Lp.const (p := (2 : ℝ≥0∞)) μ (1 : ℝ)
  one_norm := by
    simpa using (Lp.norm_const' (p := (2 : ℝ≥0∞)) (μ := μ) (c := (1 : ℝ))
      (by norm_num) (by norm_num))
  shift_one x := by
    rw [koopman_apply]
    apply Lp.ext
    change Lp.compMeasurePreserving (A.shift x) (A.measurePreserving x)
      (Lp.const (p := (2 : ℝ≥0∞)) μ (1 : ℝ)) =ᵐ[μ]
      Lp.const (p := (2 : ℝ≥0∞)) μ (1 : ℝ)
    filter_upwards [Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := μ) (c := (1 : ℝ))]
      with ω hconst
    simpa [hconst]
  ergodic := by
    intro g hg₁ hg₂
    have hcomp₁ : g ∘ A.shift (1, 0) =ᵐ[μ] g := by
      have hq := Lp.coeFn_compMeasurePreserving g (A.measurePreserving (1, 0))
      have hq' : Lp.compMeasurePreserving (A.shift (1, 0))
          (A.measurePreserving (1, 0)) g = g := by simpa using hg₁
      have hq'' := Lp.ext_iff.mp hq'
      filter_upwards [hq, hq''] with ω hω hω'
      exact hω.symm.trans hω'
    have hcomp₂ : g ∘ A.shift (0, 1) =ᵐ[μ] g := by
      have hq := Lp.coeFn_compMeasurePreserving g (A.measurePreserving (0, 1))
      have hq' : Lp.compMeasurePreserving (A.shift (0, 1))
          (A.measurePreserving (0, 1)) g = g := by simpa using hg₂
      have hq'' := Lp.ext_iff.mp hq'
      filter_upwards [hq, hq''] with ω hω hω'
      exact hω.symm.trans hω'
    have hlevels (U : Set ℝ) (hU : MeasurableSet U) :
        (∀ᵐ ω ∂μ, g ω ∈ U) ∨ (∀ᵐ ω ∂μ, g ω ∉ U) := by
      let s := g ⁻¹' U
      obtain ⟨g', hg'meas, hgeq⟩ := g.1.aemeasurable
      let t := g' ⁻¹' U
      have hset : s =ᵐ[μ] t := by
        filter_upwards [hgeq] with ω hω
        simp [s, t, hω]
      have hrep₁ : g' ∘ A.shift (1, 0) =ᵐ[μ] g' := by
        have hpre := (A.measurePreserving (1, 0)).quasiMeasurePreserving.ae_eq_comp hgeq
        exact hpre.symm.trans (hcomp₁.trans hgeq)
      have hrep₂ : g' ∘ A.shift (0, 1) =ᵐ[μ] g' := by
        have hpre := (A.measurePreserving (0, 1)).quasiMeasurePreserving.ae_eq_comp hgeq
        exact hpre.symm.trans (hcomp₂.trans hgeq)
      have hinvT₁ : (A.shift (1, 0) ⁻¹' t) =ᵐ[μ] t := by
        filter_upwards [hrep₁] with ω hω
        change (g' (A.shift (1, 0) ω) ∈ U) = (g' ω ∈ U)
        exact congrArg (fun z : ℝ => z ∈ U) hω
      have hinvT₂ : (A.shift (0, 1) ⁻¹' t) =ᵐ[μ] t := by
        filter_upwards [hrep₂] with ω hω
        change (g' (A.shift (0, 1) ω) ∈ U) = (g' ω ∈ U)
        exact congrArg (fun z : ℝ => z ∈ U) hω
      rcases A.ergodic t (hg'meas hU) hinvT₁ hinvT₂ with hzero | hconull
      · have ht := measure_eq_zero_iff_ae_notMem.mp hzero
        have hsnot : ∀ᵐ ω ∂μ, ω ∉ s := by
          filter_upwards [ht, hset] with ω ht hs
          exact fun hsMem => ht ((Iff.of_eq hs).mp hsMem)
        exact Or.inr hsnot
      · have ht : ∀ᵐ ω ∂μ, ω ∈ t := by
          filter_upwards [measure_eq_zero_iff_ae_notMem.mp hconull] with ω hω
          simpa using hω
        have hsmem : ∀ᵐ ω ∂μ, ω ∈ s := by
          filter_upwards [ht, hset] with ω ht hs
          exact (Iff.of_eq hs).mpr ht
        exact Or.inl hsmem
    obtain ⟨c, hc⟩ := exists_eventuallyEq_const_of_forall_separating
      (l := ae μ) MeasurableSet hlevels
    have heq : g = Lp.const (p := (2 : ℝ≥0∞)) μ c := by
      apply Lp.ext
      exact hc.trans (Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := μ) (c := c)).symm
    have hmean : (inner ℝ (Lp.const (p := (2 : ℝ≥0∞)) μ (1 : ℝ)) g) = c := by
      rw [heq, L2.inner_def]
      have hprod : (fun ω : Ω => inner ℝ
          ((Lp.const (p := (2 : ℝ≥0∞)) μ (1 : ℝ)) ω)
          ((Lp.const (p := (2 : ℝ≥0∞)) μ c) ω)) =ᵐ[μ]
          fun _ => c := by
        filter_upwards [Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := μ) (c := (1 : ℝ)),
          Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := μ) (c := c)] with ω h1 hc'
        simp
      rw [integral_congr_ae hprod]
      simp
    have hmean' : inner ℝ (Lp.const (p := (2 : ℝ≥0∞)) μ (1 : ℝ))
        (Lp.const (p := (2 : ℝ≥0∞)) μ c) = c := by
      simpa [heq] using hmean
    rw [heq, hmean']
    apply Lp.ext
    filter_upwards [Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := μ) (c := c),
      Lp.coeFn_smul c (Lp.const (p := (2 : ℝ≥0∞)) μ (1 : ℝ)),
      Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := μ) (c := (1 : ℝ))] with ω hc' hsm h1
    calc
      (Lp.const (p := (2 : ℝ≥0∞)) μ c) ω = Function.const Ω c ω := hc'
      _ = c := rfl
      _ = c • (Lp.const (p := (2 : ℝ≥0∞)) μ (1 : ℝ)) ω := by
        rw [h1]
        simp
      _ = (c • (Lp.const (p := (2 : ℝ≥0∞)) μ (1 : ℝ))) ω := hsm.symm

@[simp]
theorem koopmanSystem_one (A : ErgodicCorrectionFieldAction Ω μ) :
    A.koopmanSystem.one = Lp.const (p := (2 : ℝ≥0∞)) μ (1 : ℝ) := rfl

end ErgodicCorrectionFieldAction

/-- The expectation of an `L²` random variable under the probability measure, represented by its
inner product with the constant-one vector. See §6.2 [`sec:transfer-criteria`]. -/
noncomputable def ergodicCorrectionFieldMean {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (R₀ : Lp ℝ 2 μ) : ℝ :=
  inner ℝ (Lp.const (p := (2 : ℝ≥0∞)) μ (1 : ℝ)) R₀

/-- The centered `L²` field at the origin. -/
noncomputable def ergodicCorrectionFieldCenter {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (R₀ : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  R₀ - ergodicCorrectionFieldMean R₀ • Lp.const (p := (2 : ℝ≥0∞)) μ (1 : ℝ)

private theorem ergodicCorrectionFieldCenter_mean_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (A : ErgodicCorrectionFieldAction Ω μ)
    (R₀ : Lp ℝ 2 μ) :
    A.koopmanSystem.mean (ergodicCorrectionFieldCenter R₀) = 0 := by
  have hone : inner ℝ (Lp.const (p := (2 : ℝ≥0∞)) μ (1 : ℝ))
      (Lp.const (p := (2 : ℝ≥0∞)) μ (1 : ℝ)) = 1 := by
    rw [L2.inner_def]
    have hprod : (fun ω : Ω => inner ℝ
        ((Lp.const (p := (2 : ℝ≥0∞)) μ (1 : ℝ)) ω)
        ((Lp.const (p := (2 : ℝ≥0∞)) μ (1 : ℝ)) ω)) =ᵐ[μ]
        fun _ => (1 : ℝ) := by
      filter_upwards [Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := μ) (c := (1 : ℝ))]
        with ω hω
      simp
    rw [integral_congr_ae hprod]
    simp
  have hcalc : inner ℝ (Lp.const (p := (2 : ℝ≥0∞)) μ (1 : ℝ))
      (ergodicCorrectionFieldCenter R₀) = 0 := by
    change inner ℝ (Lp.const (p := (2 : ℝ≥0∞)) μ (1 : ℝ))
      (R₀ - inner ℝ (Lp.const (p := (2 : ℝ≥0∞)) μ (1 : ℝ)) R₀ •
        Lp.const (p := (2 : ℝ≥0∞)) μ (1 : ℝ)) = 0
    rw [inner_sub_right, inner_smul_right, hone]
    ring
  simpa [ErgodicShiftSystem.mean, ErgodicShiftSystem.meanMap,
    ContinuousLinearMap.toLinearMap_innerSL_apply, ergodicCorrectionFieldCenter,
    ergodicCorrectionFieldMean] using hcalc

/-- Pairing of the centered stationary field with a test function. The action value at the cell
`⌊ku⌋` is the random variable `R₀ ∘ S^{⌊ku⌋}`, and the integral is Bochner-valued in `L²(μ)`.
This is the source pairing at §6.2 [`sec:transfer-criteria`]. -/
noncomputable def ergodicCorrectionFieldPairing {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (A : ErgodicCorrectionFieldAction Ω μ)
    (k : ℕ+) (f : ℝ × ℝ → ℝ) (R₀ : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  ergodicCorrectionPairing A.koopmanSystem k f (ergodicCorrectionFieldCenter R₀)

/-- For a stationary ergodic `ℤ²` field with finite second moment, the tested centered correction
converges to zero in `L²` for every smooth compactly supported test function. This is the
field-level statement at §6.2 [`sec:transfer-criteria`]. -/
theorem ergodicCorrectionField_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (A : ErgodicCorrectionFieldAction Ω μ)
    (R₀ : Lp ℝ 2 μ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hcompact : HasCompactSupport f) :
    Tendsto (fun k : ℕ+ => ergodicCorrectionFieldPairing A k f R₀) atTop (𝓝 0) := by
  have hcenter := ergodicCorrectionFieldCenter_mean_zero A R₀
  simpa [ergodicCorrectionFieldPairing] using
    ergodicCorrection_pairing_tendsto_zero A.koopmanSystem
      (ergodicCorrectionFieldCenter R₀) hcenter hf hcompact

/-- The same field pairing convergence for any integrable test function, by the uniform `L¹`
operator bound and density, as at §6.2 [`sec:transfer-criteria`]. -/
theorem ergodicCorrectionField_tendsto_zero_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (A : ErgodicCorrectionFieldAction Ω μ)
    (R₀ : Lp ℝ 2 μ) {f : ℝ × ℝ → ℝ}
    (hf : Integrable f ergodicCorrectionPlaneVolume) :
    Tendsto (fun k : ℕ+ => ergodicCorrectionFieldPairing A k f R₀) atTop (𝓝 0) := by
  have hcenter := ergodicCorrectionFieldCenter_mean_zero A R₀
  simpa [ergodicCorrectionFieldPairing] using
    ergodicCorrection_pairing_tendsto_zero_of_integrable A.koopmanSystem
      (ergodicCorrectionFieldCenter R₀) hcenter hf

end TiltedIsing.Impl

