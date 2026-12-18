-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityTorusGreenLimit
public import TiltedIsing.Impl.Height.FreeCurrentsIntegrability
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

/-!
# Cycle integrability for the reference Green kernel

The inverse-distance envelope of the continuum Green kernel is transferred to cycle products
using the proved local-integrability estimate for Cauchy cycles. This controls simultaneous and
partial collisions, and therefore justifies pairing the cycle with compactly supported smooth
sources.
-/

@[expose] public section

open MeasureTheory
open Filter
open scoped Topology
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Height

abbrev ReferenceDensityGreenPlane := EuclideanSpace ℝ (Fin 2)

/-- The standard complex coordinate map on the physical Euclidean plane. -/
noncomputable def referenceDensityGreenComplexCoord : ReferenceDensityGreenPlane ≃ₗ[ℝ] ℂ :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans <|
    (LinearEquiv.finTwoArrow ℝ ℝ).trans Complex.equivRealProdCLM.symm.toLinearEquiv

/-- The coordinate pair of a physical Euclidean vector. -/
noncomputable def referenceDensityGreenPair (x : ReferenceDensityGreenPlane) : ℝ × ℝ :=
  Complex.equivRealProdCLM (referenceDensityGreenComplexCoord x)

theorem referenceDensityGreenComplexCoord_pair (x : ReferenceDensityGreenPlane) :
    Complex.equivRealProdCLM (referenceDensityGreenComplexCoord x) =
      referenceDensityGreenPair x := rfl

@[simp] theorem referenceDensityGreenPair_zero :
    referenceDensityGreenPair (0 : ReferenceDensityGreenPlane) = (0, 0) := by
  simp [referenceDensityGreenPair]

/-- The ordered cycle product of continuum Green kernels on physical positions. -/
noncomputable def referenceDensityContinuumGreenCycleIntegrand {m : ℕ}
    (chirality : Bool) (σ : Equiv.Perm (Fin m))
    (x : Fin m → ReferenceDensityGreenPlane) : ℂ :=
  ∏ i : Fin m, referenceDensityContinuumGreenKernel chirality
    (referenceDensityGreenPair (x i - x (σ i)))

/-- The continuum shell kernel is continuous in its spatial argument. -/
theorem referenceDensityContinuumShellKernel_continuous (h : ℤ) (chirality : Bool) :
    Continuous (referenceDensityContinuumShellKernel h chirality) := by
  let F : (ℝ × ℝ) → (Fin 2 → ℝ) → ℂ := fun x z =>
    referenceDensityShellRiemannIntegrand h chirality x z
  have hF : Continuous F.uncurry := by
    change Continuous (fun p : (ℝ × ℝ) × (Fin 2 → ℝ) =>
      referenceDensityShellProfilePropagator h chirality (p.2 0, p.2 1) *
        Complex.exp (-Complex.I * (((p.2 0 * p.1.1 + p.2 1 * p.1.2 : ℝ) : ℂ))))
    have hprofile : Continuous (referenceDensityShellProfilePropagator h chirality) :=
      (referenceDensityShellProfilePropagator_contDiff h chirality).continuous
    have hcoords : Continuous (fun p : (ℝ × ℝ) × (Fin 2 → ℝ) => (p.2 0, p.2 1)) := by
      fun_prop
    have hphase : Continuous (fun p : (ℝ × ℝ) × (Fin 2 → ℝ) =>
        Complex.exp (-Complex.I * (((p.2 0 * p.1.1 + p.2 1 * p.1.2 : ℝ) : ℂ)))) := by
      fun_prop
    exact (hprofile.comp hcoords).mul hphase
  have hs : IsCompact (referenceDensityShellRiemannBox h) := by
    change IsCompact (referenceDensityBubbleUVBox ((2 : ℝ) ^ (h + 2)))
    apply Metric.isCompact_of_isClosed_isBounded
    · exact isClosed_Icc
    · exact Metric.isBounded_Icc _ _
  have hc := continuous_parametric_integral_of_continuous
    (μ := (volume : Measure (Fin 2 → ℝ))) (f := F) hF hs
  have hcont : Continuous (fun x : ℝ × ℝ =>
      ∫ z in referenceDensityShellRiemannBox h,
        referenceDensityShellRiemannIntegrand h chirality x z) := by
    simpa [F] using hc
  change Continuous (fun x : ℝ × ℝ =>
    (((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹) *
      ∫ z in referenceDensityShellRiemannBox h,
        referenceDensityShellRiemannIntegrand h chirality x z)
  exact continuous_const.mul hcont

/-- The scale-summed continuum Green kernel is measurable as the pointwise sum of its
continuous shell kernels. -/
theorem referenceDensityContinuumGreenKernel_measurable (chirality : Bool) :
    Measurable (referenceDensityContinuumGreenKernel chirality) := by
  apply Measurable.tsum
  intro h
  exact (referenceDensityContinuumShellKernel_continuous h chirality).measurable

/-- The continuum Green kernel vanishes at its collision point. Each finite torus shell does so
by quarter-turn antisymmetry, and the fixed-shell Riemann limit preserves that value. -/
theorem referenceDensityContinuumGreenKernel_zero (chirality : Bool) :
    referenceDensityContinuumGreenKernel chirality (0, 0) = 0 := by
  have hshell (h : ℤ) : referenceDensityContinuumShellKernel h chirality (0, 0) = 0 := by
    have hlim := referenceDensityTorusFullShellKernel_tendsto_continuum h chirality (0, 0)
    have hzero (n : ℕ) : referenceDensityTorusFullShellKernel
        (referenceDensityShellRiemannTorusSize n)
        (referenceDensityShellRiemannTorusSize_pos n) h chirality (0, 0) = 0 := by
      unfold referenceDensityTorusFullShellKernel
      have hquarter := referenceDensityTorusShellFourierSum_quarterTurn
        (referenceDensityShellRiemannTorusSize n)
        (referenceDensityShellRiemannTorusSize_pos n) h chirality (0, 0)
      have hsum : (-(if chirality then Complex.I else -Complex.I)) ≠ 1 := by
        cases chirality
        · have hI : Complex.I ≠ 1 := by
            intro heq
            have him := congrArg Complex.im heq
            norm_num at him
          simpa using hI
        · have hnegI : -Complex.I ≠ 1 := by
            intro heq
            have him := congrArg Complex.im heq
            norm_num at him
          simpa using hnegI
      let S : ℂ := ∑' k : ℤ × ℤ,
        referenceDensityShellPropagator
          (referenceDensityShellRiemannTorusSize n) h chirality k *
            Complex.exp (referenceDensityTorusRawFourierPhase
              (referenceDensityShellRiemannTorusSize n) k (0, 0))
      have heq : S = (-(if chirality then Complex.I else -Complex.I)) * S := by
        simpa [S] using hquarter
      have hzero' : (1 - (-(if chirality then Complex.I else -Complex.I))) * S = 0 := by
        calc
          (1 - (-(if chirality then Complex.I else -Complex.I))) * S = S -
              (-(if chirality then Complex.I else -Complex.I)) * S := by ring
          _ = 0 := sub_eq_zero.mpr heq
      have hfactor : 1 - (-(if chirality then Complex.I else -Complex.I)) ≠ 0 := by
        exact sub_ne_zero.mpr (Ne.symm hsum)
      have hval : (∑' k : ℤ × ℤ,
          referenceDensityShellPropagator
            (referenceDensityShellRiemannTorusSize n) h chirality k *
              Complex.exp (referenceDensityTorusRawFourierPhase
                (referenceDensityShellRiemannTorusSize n) k (0, 0))) = 0 := by
        simpa [S] using (mul_eq_zero.mp hzero').resolve_left hfactor
      simp [hval]
    have hconst : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0) := tendsto_const_nhds
    have hfinite0 : Tendsto (fun n : ℕ => referenceDensityTorusFullShellKernel
        (referenceDensityShellRiemannTorusSize n)
        (referenceDensityShellRiemannTorusSize_pos n) h chirality (0, 0))
        atTop (𝓝 0) := by
      simpa [hzero] using hconst
    exact (tendsto_nhds_unique hfinite0 hlim).symm
  simpa [referenceDensityContinuumGreenKernel, hshell]

/-- Every full cycle of continuum Green kernels is locally integrable, including all collision
diagonals. The proof uses the explicit inverse-distance envelope and the Cauchy-cycle estimate
for every order `m ≥ 3`. -/
theorem referenceDensityContinuumGreenCycleIntegrand_locallyIntegrable
    {m : ℕ} (hm : 3 ≤ m) (chirality : Bool)
    (σ : Equiv.Perm (Fin m)) (hσ : σ.IsCycle) (hfull : σ.support = Finset.univ) :
    LocallyIntegrable (referenceDensityContinuumGreenCycleIntegrand chirality σ) volume := by
  obtain ⟨K, hK, hbound⟩ :=
    referenceDensityContinuumGreenKernel_norm_le_invDistance chirality
  let L := referenceDensityGreenComplexCoord
  have hCauchy : LocallyIntegrable (fun x : Fin m → ReferenceDensityGreenPlane =>
      ∏ i : Fin m, (L (x i) - L (x (σ i)))⁻¹) volume :=
    freeDensityCycle_adapted_locallyIntegrable hm L σ hσ hfull
  have hscaled := hCauchy.smul (((K * Real.sqrt 2) ^ m : ℝ) : ℂ)
  have hpairCont : Continuous referenceDensityGreenPair := by
    exact Complex.equivRealProdCLM.continuous.comp
      (L.toContinuousLinearEquiv.continuous)
  have hmeas : Measurable (fun x : Fin m → ReferenceDensityGreenPlane =>
      ∏ i : Fin m, referenceDensityContinuumGreenKernel chirality
        (referenceDensityGreenPair (x i - x (σ i)))) :=
    Finset.measurable_fun_prod Finset.univ (fun i _ =>
      (referenceDensityContinuumGreenKernel_measurable chirality).comp
        (hpairCont.measurable.comp
          ((measurable_pi_apply i).sub (measurable_pi_apply (σ i)))))
  apply hscaled.mono
  · exact hmeas.aestronglyMeasurable
  · filter_upwards with x
    classical
    have hfactor (i : Fin m) :
        ‖referenceDensityContinuumGreenKernel chirality
            (referenceDensityGreenPair (x i - x (σ i)))‖ ≤
          (K * Real.sqrt 2) * ‖L (x i - x (σ i))‖⁻¹ := by
      let d := x i - x (σ i)
      let p := referenceDensityGreenPair d
      change ‖referenceDensityContinuumGreenKernel chirality
          (referenceDensityGreenPair d)‖ ≤ (K * Real.sqrt 2) * ‖L d‖⁻¹
      by_cases hd : d = 0
      · rw [hd]
        simp [referenceDensityContinuumGreenKernel_zero]
      · have hp : p ≠ (0, 0) := by
          intro hp
          have hcoord : Complex.equivRealProdCLM (L d) = (0, 0) := by
            rw [referenceDensityGreenComplexCoord_pair]
            exact hp
          have hLd : L d = 0 := Complex.equivRealProdCLM.injective hcoord
          exact hd (L.injective hLd)
        have hdist : 0 < referenceDensityTorusLinfDistance p := by
          unfold referenceDensityTorusLinfDistance
          by_cases hp₁ : p.1 = 0
          · have hp₂ : p.2 ≠ 0 := by
              intro hp₂
              exact hp (Prod.ext hp₁ hp₂)
            simp [hp₁, abs_pos.mpr hp₂]
          · exact lt_of_lt_of_le (abs_pos.mpr hp₁) (le_max_left _ _)
        have hg := hbound p hp
        have hcoord := Complex.norm_le_sqrt_two_mul_max (L d)
        have hcoord' : ‖L d‖ ≤ Real.sqrt 2 * referenceDensityTorusLinfDistance p := by
          simpa [referenceDensityGreenComplexCoord_pair, p, d,
            referenceDensityGreenPair, referenceDensityTorusLinfDistance] using hcoord
        have hLpos : 0 < ‖L d‖ := norm_pos_iff.mpr (L.injective.ne hd)
        have hrecip : (referenceDensityTorusLinfDistance p)⁻¹ ≤
            Real.sqrt 2 * ‖L d‖⁻¹ := by
          have hfrac : ‖L d‖ / referenceDensityTorusLinfDistance p ≤ Real.sqrt 2 :=
            (div_le_iff₀ hdist).2 hcoord'
          have hmul : (referenceDensityTorusLinfDistance p)⁻¹ * ‖L d‖ ≤
              Real.sqrt 2 := by
            simpa [div_eq_mul_inv, mul_comm] using hfrac
          apply (le_div_iff₀ hLpos).2
          simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hmul
        have hKnonneg : 0 ≤ K := hK.le
        calc
          _ ≤ K / referenceDensityTorusLinfDistance p := hg
          _ = K * (referenceDensityTorusLinfDistance p)⁻¹ := by rw [div_eq_mul_inv]
          _ ≤ K * (Real.sqrt 2 * ‖L d‖⁻¹) := mul_le_mul_of_nonneg_left hrecip hKnonneg
          _ = (K * Real.sqrt 2) * ‖L d‖⁻¹ := by ring
    have hnormProd :
        ‖referenceDensityContinuumGreenCycleIntegrand chirality σ x‖ ≤
          (K * Real.sqrt 2) ^ m *
            ‖∏ i : Fin m, (L (x i) - L (x (σ i)))⁻¹‖ := by
      rw [referenceDensityContinuumGreenCycleIntegrand, norm_prod, norm_prod]
      calc
        (∏ i : Fin m, ‖referenceDensityContinuumGreenKernel chirality
            (referenceDensityGreenPair (x i - x (σ i)))‖) ≤
          ∏ i : Fin m, ((K * Real.sqrt 2) *
            ‖L (x i - x (σ i))‖⁻¹) := by
              apply Finset.prod_le_prod₀
                (fun i _ => norm_nonneg _)
                (fun i _ => hfactor i)
        _ = (K * Real.sqrt 2) ^ m *
            ∏ i : Fin m, ‖(L (x i) - L (x (σ i)))⁻¹‖ := by
              rw [Finset.prod_mul_distrib]
              simp [map_sub, norm_inv]
        _ = _ := rfl
    change ‖referenceDensityContinuumGreenCycleIntegrand chirality σ x‖ ≤
      ‖(((K * Real.sqrt 2) ^ m : ℝ) : ℂ) *
        ∏ i : Fin m, (L (x i) - L (x (σ i)))⁻¹‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ (K * Real.sqrt 2) ^ m)]
    exact hnormProd

/-- A compactly supported continuous source can be paired with each continuum Green cycle as an
ordinary Bochner integral, with no prescription on collision diagonals. -/
theorem referenceDensityContinuumGreenCycleIntegrand_test_integrable
    {m : ℕ} (hm : 3 ≤ m) (chirality : Bool)
    (σ : Equiv.Perm (Fin m)) (hσ : σ.IsCycle) (hfull : σ.support = Finset.univ)
    (φ : (Fin m → ReferenceDensityGreenPlane) → ℂ)
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ) :
    Integrable (fun x => referenceDensityContinuumGreenCycleIntegrand chirality σ x * φ x)
      volume := by
  have h := (referenceDensityContinuumGreenCycleIntegrand_locallyIntegrable
    hm chirality σ hσ hfull).integrable_smul_right_of_hasCompactSupport hφ hcφ
  simpa only [smul_eq_mul] using h

/-! ### Compactly tested cycle integrability

```lean
theorem referenceDensityContinuumGreenCycleIntegrand_test_integrable
    {m : ℕ} (hm : 3 ≤ m) (chirality : Bool)
    (σ : Equiv.Perm (Fin m)) (hσ : σ.IsCycle) (hfull : σ.support = Finset.univ)
    (φ : (Fin m → ReferenceDensityGreenPlane) → ℂ)
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ) :
    Integrable (fun x => referenceDensityContinuumGreenCycleIntegrand chirality σ x * φ x)
      volume
```

- Cycle order and labels: `hm`, `σ`, `hσ`, and `hfull` specify a full cycle of order at least 3.
- Chirality: `chirality` selects the limiting Green kernel used on each edge.
- Test source: `φ` is continuous with compact support on the physical position space.
- Conclusion: the cycle pairing is a finite Bochner integral with collision diagonals included.
 -/

/-! ### Continuum Green cycle integrability

```lean
theorem referenceDensityContinuumGreenCycleIntegrand_locallyIntegrable
    {m : ℕ} (hm : 3 ≤ m) (chirality : Bool)
    (σ : Equiv.Perm (Fin m)) (hσ : σ.IsCycle) (hfull : σ.support = Finset.univ) :
    LocallyIntegrable (referenceDensityContinuumGreenCycleIntegrand chirality σ) volume
```

- Cycle order: `hm` requires `m ≥ 3`.
- Chirality: `chirality` selects one continuum Green kernel for every cycle edge.
- Full cycle: `σ` is a single cycle using every source label.
- Conclusion: the product is locally integrable on all physical positions, including simultaneous
  and partial collisions; the inverse-distance envelope is compared with the Cauchy-cycle estimate.
 -/

end TiltedIsing.Impl.RG
