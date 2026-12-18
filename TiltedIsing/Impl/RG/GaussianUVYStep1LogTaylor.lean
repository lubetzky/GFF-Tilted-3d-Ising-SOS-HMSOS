-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVYStep1LocalLogBridge
public import TiltedIsing.Impl.RG.GaussianUVYStep1Taylor
public import TiltedIsing.Impl.RG.GaussianUVYStep1LogBridge
public import TiltedIsing.Impl.RG.GaussianUVInputRevised
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock
open GMT20Parameters
open MvPowerSeries
open scoped BigOperators Topology

/-- Each finite-cutoff scalar readout is analytic as a finite polynomial in
the unmarked coupling. -/
theorem packet8UVMarkedMomentReadout_analyticAt
    (D : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ)
    (J : Fin 2 → ℤˣ → ℝ × ℝ → ℂ) (S : Finset (Fin 2)) :
    AnalyticAt ℂ (fun u => packet8UVMarkedMomentReadout D L N J S u) 0 := by
  let P := packet7C3Parameters D
  let c := packet7InitialRadius D
  let d := irDim (gmt20NativeUVRadius N) L
  let B := gmt20NativeUVBareColourMap d
  let V := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L N
  let H := fun i => gmt20NativeProfileInsertion P packet7C3UVProfile L N (J i)
  let C := Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
  let marked := ((S.sort (fun i j : Fin 2 => i ≤ j)).map (fun i => B (H i))).prod
  have hsum : AnalyticAt ℂ
      (∑ k ∈ Finset.range (4 * d + 1), fun u : ℂ =>
        (k.factorial : ℂ)⁻¹ * u ^ k * gaussianCovarianceFunctional C ((B V) ^ k * marked)) 0 := by
    apply Finset.analyticAt_sum (𝕜 := ℂ)
    intro k hk
    have h₁ : AnalyticAt ℂ (fun _ : ℂ => (k.factorial : ℂ)⁻¹) 0 := analyticAt_const
    have h₂ : AnalyticAt ℂ (fun u : ℂ => u ^ k) 0 := analyticAt_id.pow k
    have h₃ : AnalyticAt ℂ
        (fun _ : ℂ => gaussianCovarianceFunctional C ((B V) ^ k * marked)) 0 := analyticAt_const
    convert h₁.mul (h₂.mul h₃) using 1
    ext u
    simp only [Pi.mul_apply]
    ring
  have hfun : (fun u : ℂ => packet8UVMarkedMomentReadout D L N J S u) =
      ∑ k ∈ Finset.range (4 * d + 1), fun u : ℂ =>
        (k.factorial : ℂ)⁻¹ * u ^ k * gaussianCovarianceFunctional C ((B V) ^ k * marked) := by
    funext u
    simp [packet8UVMarkedMomentReadout, P, c, d, B, V, H, C, marked, Finset.sum_apply]
  rw [hfun]
  exact hsum

/-- The finite Gaussian partition is normalized at zero source. -/
theorem packet8UVFormalCenterPartition_constantCoeff
    (D : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ)
    (J : Fin 2 → ℤˣ → ℝ × ℝ → ℂ) :
    (packet8UVFormalCenterPartition D L N J).constantCoeff = 1 := by
  let m := irDim (gmt20NativeUVRadius N) L
  let P := packet7C3Parameters D
  let B := gmt20NativeUVBareColourMap m
  let V := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L N
  let H := fun i => gmt20NativeProfileInsertion P packet7C3UVProfile L N (J i)
  let Vc : Subalgebra.center ℂ (Alg m) :=
    ⟨V, packet8UV_even_mem_center_local (packet8UV_nativeVertex_even_local P 1 L N)⟩
  let Hc : Fin 2 → Subalgebra.center ℂ (Alg m) := fun i =>
    ⟨H i, packet8UV_even_mem_center_local (packet8UV_profileInsertion_even_local P L N (J i))⟩
  let X : Option (Fin 2) → Subalgebra.center ℂ (Alg m) := fun i =>
    match i with
    | none => Vc
    | some j => Hc j
  let C := Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile
    (packet7InitialRadius D) L N)
  let E : Subalgebra.center ℂ (Alg m) →ₗ[ℂ] ℂ :=
    ((gaussianCovarianceFunctional C).comp B.toLinearMap).comp
      (Subalgebra.val (Subalgebra.center ℂ (Alg m))).toLinearMap
  have hE : E 1 = 1 := by
    simp only [E, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    simp only [map_one]
    exact gaussianCovarianceFunctional_one' C
  change (referenceUV_exponentialPartition E X).constantCoeff = 1
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [referenceUV_exponentialPartition, coeff_apply, hE]

/-- The vacuum scalar is one at zero interaction. -/
theorem packet8UVP180VacuumReadout_at_zero
    (D : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ)
    (J : Fin 2 → ℤˣ → ℝ × ℝ → ℂ) :
    packet8UVMarkedMomentReadout D L N J ∅ 0 = 1 := by
  have h := packet8UVMarkedMomentReadout_iteratedDeriv D L N J ∅ 0
  simpa [packet8UVMarkedMomentReadout, gaussianCovarianceFunctional_one'] using h

/-- An analytic connected quotient remains analytic wherever its vacuum is
normalized to one. -/
theorem packet8UVAnalyticAt_of_localMixedRatio
    (f₀ f₁ f₂ f₀₁ q : ℂ → ℂ)
    (hf₀ : AnalyticAt ℂ f₀ 0) (hf₁ : AnalyticAt ℂ f₁ 0)
    (hf₂ : AnalyticAt ℂ f₂ 0) (hf₀₁ : AnalyticAt ℂ f₀₁ 0)
    (hvac : f₀ 0 = 1)
    (hqEq : q =ᶠ[𝓝 0] fun u => f₀₁ u / f₀ u - f₁ u * f₂ u / (f₀ u) ^ 2) :
    AnalyticAt ℂ q 0 := by
  have hden : f₀ 0 ≠ 0 := by rw [hvac]; exact one_ne_zero
  have hqRat : AnalyticAt ℂ (fun u => f₀₁ u / f₀ u - f₁ u * f₂ u / (f₀ u) ^ 2) 0 :=
    (hf₀₁.div hf₀ hden).sub
      ((hf₁.mul hf₂).div (hf₀.pow 2) (by simp [hvac]))
  exact hqRat.congr hqEq.symm

/-- The mixed scalar agrees locally with the quotient of the four
unlogged readouts. -/
theorem packet8UVP180MixedScalar_eq_localQuotient
    (D : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ)
    (J : Fin 2 → ℤˣ → ℝ × ℝ → ℂ) :
    let f₀ : ℂ → ℂ := fun u => packet8UVMarkedMomentReadout D L N J ∅ u
    let f₁ : ℂ → ℂ := fun u => packet8UVMarkedMomentReadout D L N J {0} u
    let f₂ : ℂ → ℂ := fun u => packet8UVMarkedMomentReadout D L N J {1} u
    let f₀₁ : ℂ → ℂ := fun u => packet8UVMarkedMomentReadout D L N J {0, 1} u
    let q : ℂ → ℂ := fun u => gmt20MixedDerivative (packet8UVScalarN D u J L N)
    q =ᶠ[𝓝 0] fun u => f₀₁ u / f₀ u - f₁ u * f₂ u / (f₀ u) ^ 2 := by
  let f₀ : ℂ → ℂ := fun u => packet8UVMarkedMomentReadout D L N J ∅ u
  have hf₀ : AnalyticAt ℂ f₀ 0 := by
    simpa [f₀] using packet8UVMarkedMomentReadout_analyticAt D L N J ∅
  have hvac : f₀ 0 = 1 := by
    simpa [f₀] using packet8UVP180VacuumReadout_at_zero D L N J
  have hden : f₀ 0 ≠ 0 := by rw [hvac]; exact one_ne_zero
  have hnear : ∀ᶠ u : ℂ in 𝓝 0, f₀ u ≠ 0 := hf₀.continuousAt.eventually_ne hden
  filter_upwards [hnear] with u hu
  have h := packet8UVTwoDensity_eq_readoutQuotient_of_nonzeroVacuum D L N J u hu
  simpa [f₀, packet8UVMarkedMomentReadout] using h

/-- The finite-cutoff mixed scalar is analytic at zero vacuum. -/
theorem packet8UVP180MixedScalar_analyticAt
    (D : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ)
    (J : Fin 2 → ℤˣ → ℝ × ℝ → ℂ) :
    AnalyticAt ℂ (fun u => gmt20MixedDerivative (packet8UVScalarN D u J L N)) 0 := by
  let f₀ : ℂ → ℂ := fun u => packet8UVMarkedMomentReadout D L N J ∅ u
  let f₁ : ℂ → ℂ := fun u => packet8UVMarkedMomentReadout D L N J {0} u
  let f₂ : ℂ → ℂ := fun u => packet8UVMarkedMomentReadout D L N J {1} u
  let f₀₁ : ℂ → ℂ := fun u => packet8UVMarkedMomentReadout D L N J {0, 1} u
  let q : ℂ → ℂ := fun u => gmt20MixedDerivative (packet8UVScalarN D u J L N)
  have hf₀ : AnalyticAt ℂ f₀ 0 := by
    simpa [f₀] using packet8UVMarkedMomentReadout_analyticAt D L N J ∅
  have hf₁ : AnalyticAt ℂ f₁ 0 := by
    simpa [f₁] using packet8UVMarkedMomentReadout_analyticAt D L N J {0}
  have hf₂ : AnalyticAt ℂ f₂ 0 := by
    simpa [f₂] using packet8UVMarkedMomentReadout_analyticAt D L N J {1}
  have hf₀₁ : AnalyticAt ℂ f₀₁ 0 := by
    simpa [f₀₁] using packet8UVMarkedMomentReadout_analyticAt D L N J {0, 1}
  have hvac : f₀ 0 = 1 := by
    simpa [f₀] using packet8UVP180VacuumReadout_at_zero D L N J
  have hqEq : q =ᶠ[𝓝 0] fun u => f₀₁ u / f₀ u - f₁ u * f₂ u / (f₀ u) ^ 2 := by
    simpa [f₀, f₁, f₂, f₀₁, q] using packet8UVP180MixedScalar_eq_localQuotient D L N J
  exact packet8UVAnalyticAt_of_localMixedRatio f₀ f₁ f₂ f₀₁ q
    hf₀ hf₁ hf₂ hf₀₁ hvac hqEq

/-- The connected readout product holds near zero vacuum. -/
theorem packet8UVP180ConnectedProduct_eventually
    (D : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ)
    (J : Fin 2 → ℤˣ → ℝ × ℝ → ℂ) :
    let f₀ : ℂ → ℂ := fun u => packet8UVMarkedMomentReadout D L N J ∅ u
    let f₁ : ℂ → ℂ := fun u => packet8UVMarkedMomentReadout D L N J {0} u
    let f₂ : ℂ → ℂ := fun u => packet8UVMarkedMomentReadout D L N J {1} u
    let f₀₁ : ℂ → ℂ := fun u => packet8UVMarkedMomentReadout D L N J {0, 1} u
    let q : ℂ → ℂ := fun u => gmt20MixedDerivative (packet8UVScalarN D u J L N)
    ∀ᶠ u : ℂ in 𝓝 0,
      f₀ u ^ 2 * q u = f₀ u * f₀₁ u - f₁ u * f₂ u := by
  let f₀ : ℂ → ℂ := fun u => packet8UVMarkedMomentReadout D L N J ∅ u
  let f₁ : ℂ → ℂ := fun u => packet8UVMarkedMomentReadout D L N J {0} u
  let f₂ : ℂ → ℂ := fun u => packet8UVMarkedMomentReadout D L N J {1} u
  let f₀₁ : ℂ → ℂ := fun u => packet8UVMarkedMomentReadout D L N J {0, 1} u
  let q : ℂ → ℂ := fun u => gmt20MixedDerivative (packet8UVScalarN D u J L N)
  have hf₀ : AnalyticAt ℂ f₀ 0 := by
    simpa [f₀] using packet8UVMarkedMomentReadout_analyticAt D L N J ∅
  have hvac : f₀ 0 = 1 := by
    simpa [f₀] using packet8UVP180VacuumReadout_at_zero D L N J
  have hden : f₀ 0 ≠ 0 := by rw [hvac]; exact one_ne_zero
  have hnear : ∀ᶠ u : ℂ in 𝓝 0, f₀ u ≠ 0 := hf₀.continuousAt.eventually_ne hden
  filter_upwards [hnear] with u hu
  have h := packet8UVTwoDensity_eq_readoutQuotient_of_nonzeroVacuum D L N J u hu
  have hq : q u = f₀₁ u / f₀ u - f₁ u * f₂ u / (f₀ u) ^ 2 := by
    simpa [q, f₀, f₁, f₂, f₀₁] using h
  change f₀ u ^ 2 * q u = f₀ u * f₀₁ u - f₁ u * f₂ u
  rw [hq]
  field_simp [hu]
  <;> ring

/-- The mixed analytic source derivative at a finite cutoff has the
formal two-mark logarithmic Taylor series of its Gaussian partition. -/
theorem packet8UVP180MixedScalarTaylor_eq_formalTwoMarkLog
    (D : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ)
    (J : Fin 2 → ℤˣ → ℝ × ℝ → ℂ) :
    packet8UVSectionTaylor
        (fun u => gmt20MixedDerivative (packet8UVScalarN D u J L N)) =
      referenceUV_couplingRestriction
        (pderiv (some 0) (pderiv (some 1)
          (referenceUV_formalSourceLog (packet8UVFormalCenterPartition D L N J)))) := by
  let f₀ : ℂ → ℂ := fun u => packet8UVMarkedMomentReadout D L N J ∅ u
  let f₁ : ℂ → ℂ := fun u => packet8UVMarkedMomentReadout D L N J {0} u
  let f₂ : ℂ → ℂ := fun u => packet8UVMarkedMomentReadout D L N J {1} u
  let f₀₁ : ℂ → ℂ := fun u => packet8UVMarkedMomentReadout D L N J {0, 1} u
  let q : ℂ → ℂ := fun u => gmt20MixedDerivative (packet8UVScalarN D u J L N)
  let Z := packet8UVFormalCenterPartition D L N J
  have hf₀ : AnalyticAt ℂ f₀ 0 := by
    simpa [f₀] using packet8UVMarkedMomentReadout_analyticAt D L N J ∅
  have hf₁ : AnalyticAt ℂ f₁ 0 := by
    simpa [f₁] using packet8UVMarkedMomentReadout_analyticAt D L N J {0}
  have hf₂ : AnalyticAt ℂ f₂ 0 := by
    simpa [f₂] using packet8UVMarkedMomentReadout_analyticAt D L N J {1}
  have hf₀₁ : AnalyticAt ℂ f₀₁ 0 := by
    simpa [f₀₁] using packet8UVMarkedMomentReadout_analyticAt D L N J {0, 1}
  have hq : AnalyticAt ℂ q 0 := by
    simpa [q] using packet8UVP180MixedScalar_analyticAt D L N J
  have hvac : f₀ 0 = 1 := by
    simpa [f₀] using packet8UVP180VacuumReadout_at_zero D L N J
  have hproduct : ∀ᶠ u : ℂ in 𝓝 0,
      f₀ u ^ 2 * q u = f₀ u * f₀₁ u - f₁ u * f₂ u := by
    simpa [f₀, f₁, f₂, f₀₁, q] using packet8UVP180ConnectedProduct_eventually D L N J
  have hZ : Z.constantCoeff = 1 := packet8UVFormalCenterPartition_constantCoeff D L N J
  rcases packet8UVFourReadoutTaylor_eq_formalPartition D L N J with
    ⟨h₀, h₁, h₂, h₀₁⟩
  have hformal := packet8UVFormalTwoMarkLogProduct Z hZ
  exact packet8UVSectionTaylor_mixedLog_eq_of_eventuallyReadoutSeries
    f₀ f₁ f₂ f₀₁ q
    (referenceUV_couplingRestriction Z)
    (referenceUV_couplingRestriction (pderiv (some 0) Z))
    (referenceUV_couplingRestriction (pderiv (some 1) Z))
    (referenceUV_couplingRestriction (pderiv (some 0) (pderiv (some 1) Z)))
    (referenceUV_couplingRestriction
      (pderiv (some 0) (pderiv (some 1) (referenceUV_formalSourceLog Z))))
    hf₀ hf₁ hf₂ hf₀₁ hq hproduct hformal hvac h₀ h₁ h₂ h₀₁

/-- Extracting any coupling coefficient identifies the mixed derivative
with the corresponding formal logarithm coefficient. -/
theorem packet8UVP180MixedScalar_iteratedDeriv_eq_formalLogCoeff
    (D : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ)
    (J : Fin 2 → ℤˣ → ℝ × ℝ → ℂ) (r : ℕ) :
    (r.factorial : ℂ)⁻¹ * iteratedDeriv r
        (fun u => gmt20MixedDerivative (packet8UVScalarN D u J L N)) 0 =
      PowerSeries.coeff r (referenceUV_couplingRestriction
        (pderiv (some 0) (pderiv (some 1)
          (referenceUV_formalSourceLog (packet8UVFormalCenterPartition D L N J))))) := by
  have h := congrArg (PowerSeries.coeff r)
    (packet8UVP180MixedScalarTaylor_eq_formalTwoMarkLog D L N J)
  simpa [packet8UVSectionTaylor] using h

/-- At the plane-wave sources, every two-density coupling derivative is
the formal two-mark logarithm coefficient with its area normalization. -/
theorem packet8UVTwoDensity_iteratedDeriv_eq_formalLogCoeff
    (D : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ)
    (a b : ℤˣ) (n : ℤ × ℤ) (r : ℕ) :
    (r.factorial : ℂ)⁻¹ * iteratedDeriv r
        (fun u => packet8UVTwoDensity D u L N a b n) 0 =
      ((L : ℂ) ^ 2)⁻¹ * PowerSeries.coeff r (referenceUV_couplingRestriction
        (pderiv (some 0) (pderiv (some 1)
          (referenceUV_formalSourceLog (packet8UVFormalCenterPartition D L N
            ![packet8UVPlaneWave L a (-(packet8UVTransfer D L n)),
              packet8UVPlaneWave L b (packet8UVTransfer D L n)]))))) := by
  let J : Fin 2 → ℤˣ → ℝ × ℝ → ℂ :=
    ![packet8UVPlaneWave L a (-(packet8UVTransfer D L n)),
      packet8UVPlaneWave L b (packet8UVTransfer D L n)]
  have hcoeff := packet8UVP180MixedScalar_iteratedDeriv_eq_formalLogCoeff D L N J r
  calc
    _ = ((L : ℂ) ^ 2)⁻¹ * ((r.factorial : ℂ)⁻¹ * iteratedDeriv r
        (fun u => gmt20MixedDerivative (packet8UVScalarN D u J L N)) 0) := by
      simp only [packet8UVTwoDensity, J, iteratedDeriv_const_mul_field]
      ring
    _ = _ := by rw [hcoeff]

/-- A homogeneous Gaussian moment expands into the coefficients of its
exponential partition with the exact coupling factorial. -/
theorem packet8UV_homogeneousPartitionMoment
    {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R] [Algebra ℂ R]
    (E : R →ₗ[ℂ] ℂ) (X : V → R) (z : V → ℂ) (k : ℕ) :
    (k.factorial : ℂ)⁻¹ * E ((∑ i, z i • X i) ^ k) =
      ∑ a ∈ Finset.univ.piAntidiag k, (∏ i, z i ^ a i) *
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm a)
          (referenceUV_exponentialPartition E X) := by
  classical
  rw [Finset.sum_pow_eq_sum_piAntidiag, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hs := (Finset.mem_piAntidiag.mp ha).1
  have h := Nat.multinomial_spec Finset.univ a
  rw [hs] at h
  have hc : (∏ i, ((a i).factorial : ℂ)) * (Nat.multinomial Finset.univ a : ℂ) =
      (k.factorial : ℂ) := by exact_mod_cast h
  have hp : (∏ i, ((a i).factorial : ℂ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact_mod_cast Nat.factorial_ne_zero (a i)
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hfac : (k.factorial : ℂ)⁻¹ * (Nat.multinomial Finset.univ a : ℂ) =
      (∏ i, ((a i).factorial : ℂ))⁻¹ := by
    field_simp
    linear_combination hc
  change _ = (∏ i, z i ^ a i) * E (∏ i, ((a i).factorial : ℂ)⁻¹ • X i ^ a i)
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  simp only [smul_pow, Finset.prod_smul, map_smul, smul_eq_mul, Finset.prod_inv_distrib]
  linear_combination (∏ i, z i ^ a i) * E (∏ i, X i ^ a i) * hfac

end TiltedIsing.Impl.RG.Weak51

end
