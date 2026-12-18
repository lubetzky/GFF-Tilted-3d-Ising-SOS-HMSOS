-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CorrectGramNode
import Mathlib.Tactic

/-! # Multiplier classes for a uniform first-step Gram bound

The class constants precede every family member. See the proof of Lemma 5.27 [`lem:moving-first-integration`]:
the transformed multiplier is `1-X`, and its modulus is at most one.
This interface does not prescribe centers, a radius, or a common profile.
-/

@[expose] public section
open Classical MeasureTheory
open scoped InnerProductSpace BigOperators ComplexConjugate
namespace TiltedIsing.Impl.RG

/-- Numerical Gram data, independent of the member of the cutoff family.
`ordinaryMass` bounds the integral of the ordinary multiplier's modulus. -/
structure FirstStepFamilyGramConstants where
  ordinaryMass : ℝ
  ordinaryMass_pos : 0 < ordinaryMass

/-- Actual multipliers of a family and their quantitative class bounds.
The identity retains the bare symbol, including its zero set. Bounds are
on the normalized momentum measure, so boundary representatives do not matter.
See the proof of Lemma 5.27 [`lem:moving-first-integration`]. -/
structure FirstStepFamilyCovariance (ι : Type*) (C : FirstStepFamilyGramConstants) where
  symbol : ℝ × ℝ → ℂ
  multiplier : ι → ℝ × ℝ → ℂ
  cutoff : ι → ℝ × ℝ → ℂ
  multiplier_integrable : ∀ y, Integrable (multiplier y) fatPatternMomentumMeasure
  multiplier_mass : ∀ y, (∫ k, ‖multiplier y k‖ ∂fatPatternMomentumMeasure) ≤ C.ordinaryMass
  identity : ∀ y, ∀ᵐ k ∂fatPatternMomentumMeasure,
    symbol k * multiplier y k = 1 - cutoff y k
  interior_measurable : ∀ y, AEStronglyMeasurable (fun k => 1 - cutoff y k)
    fatPatternMomentumMeasure
  interior_bound : ∀ y, ∀ᵐ k ∂fatPatternMomentumMeasure, ‖1 - cutoff y k‖ ≤ 1

/-- The ordinary kernel is the actual normalized inverse Fourier transform. -/
noncomputable def FirstStepFamilyCovariance.kernel {ι : Type*}
    {C : FirstStepFamilyGramConstants} (D : FirstStepFamilyCovariance ι C)
    (y : ι) (x : ℤ × ℤ) : ℂ := normalizedFourierInverse (D.multiplier y) x

/-- The transformed kernel keeps the original bare symbol. -/
noncomputable def FirstStepFamilyCovariance.interior {ι : Type*}
    {C : FirstStepFamilyGramConstants} (D : FirstStepFamilyCovariance ι C)
    (y : ι) (x : ℤ × ℤ) : ℂ :=
  normalizedFourierInverse (fun k => D.symbol k * D.multiplier y k) x

/-- The Fourier character pairs with a bounded transformed multiplier,
without any fixed-center cutoff hypothesis. -/
theorem firstStepFamily_interiorGram
    (h : ℝ × ℝ → ℂ) (hm : AEStronglyMeasurable h fatPatternMomentumMeasure)
    (hb : ∀ᵐ k ∂fatPatternMomentumMeasure, ‖h k‖ ≤ 1) :
    ∃ I : (ℤ × ℤ) → Lp ℂ 2 fatPatternMomentumMeasure,
      (∀ x y, ⟪(correctGramCharacter_memLp y).toLp (correctGramCharacter y), I x⟫_ℂ =
        normalizedFourierInverse h (x-y)) ∧ (∀ x, ‖I x‖ ≤ 1) := by
  have hm' (x : ℤ × ℤ) : MemLp (fun k => correctGramCharacter x k * h k)
      2 fatPatternMomentumMeasure := by
    apply MemLp.of_bound ((correctGramCharacter_memLp x).aestronglyMeasurable.mul hm) 1
    filter_upwards [hb] with k hk
    change ‖correctGramCharacter x k * h k‖ ≤ 1
    simpa only [norm_mul, correctGramCharacter_norm, one_mul] using hk
  refine ⟨fun x => (hm' x).toLp (fun k => correctGramCharacter x k * h k), ?_, ?_⟩
  · intro x y
    rw [normalizedFourierInverse_eq_momentumIntegral, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(correctGramCharacter_memLp y).coeFn_toLp, (hm' x).coeFn_toLp]
      with k hky hkx
    rw [hky, hkx, RCLike.inner_apply']
    simp only [correctGramCharacter, map_mul, ← Complex.exp_conj, Complex.conj_I,
      Complex.conj_ofReal, neg_mul]
    rw [show Complex.exp (-(Complex.I * ((k.1 * y.1 + k.2 * y.2 : ℝ) : ℂ))) *
      (Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ)) * h k) =
      h k * Complex.exp (-(Complex.I * ((k.1 * y.1 + k.2 * y.2 : ℝ) : ℂ)) +
        Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ)) by rw [Complex.exp_add]; ring]
    congr 2
    simp only [Prod.fst_sub, Prod.snd_sub]
    push_cast
    ring
  · intro x
    have hsq := infraredGram_toLp_norm_sq (hm' x)
    have hi : (∫ k, ‖correctGramCharacter x k * h k‖ ^ 2
        ∂fatPatternMomentumMeasure) ≤ 1 := by
      calc
        _ ≤ ∫ _k : ℝ × ℝ, (1 : ℝ) ∂fatPatternMomentumMeasure := by
          apply integral_mono_ae
            ((memLp_two_iff_integrable_sq_norm (hm' x).aestronglyMeasurable).mp (hm' x))
            (integrable_const 1)
          filter_upwards [hb] with k hk
          rw [norm_mul, correctGramCharacter_norm, one_mul]
          nlinarith [norm_nonneg (h k)]
        _ = 1 := by simp
    nlinarith [norm_nonneg ((hm' x).toLp (fun k => correctGramCharacter x k * h k))]

/-- One numerical ordinary mass gives the simultaneous source tradeoff for
every family member and every positive balancing parameter. No witness
constant is chosen after the family member. See the proof of Lemma 5.9 [`lem:correct-gram`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]. -/
theorem firstStepFamily_ordinaryInterior {ι : Type*}
    {C : FirstStepFamilyGramConstants} (D : FirstStepFamilyCovariance ι C)
    (u : ℝ) (hu : 0 < u) (y : ι) :
    ∃ W O I : (ℤ × ℤ) → CorrectGramSpace,
      (∀ x z, ⟪W z, O x⟫_ℂ = D.kernel y (x-z)) ∧
      (∀ x z, ⟪W z, I x⟫_ℂ = D.interior y (x-z)) ∧
      (∀ z, ‖W z‖ ≤ Real.sqrt (1 + u^2)) ∧
      (∀ x, ‖I x‖ ≤ 1) ∧ (∀ x, ‖O x‖ ≤ C.ordinaryMass / u) := by
  obtain ⟨A,B,hi,hA,hB⟩ := infraredGram_representation (D.multiplier_integrable y)
  let A' := fun z : ℤ × ℤ => A (-((z.1 : ℝ),(z.2 : ℝ)))
  let B' := fun x : ℤ × ℤ => B (-((x.1 : ℝ),(x.2 : ℝ)))
  have ho (x z : ℤ × ℤ) : ⟪A' z, B' x⟫_ℂ = D.kernel y (x-z) := by
    rw [← hi, FirstStepFamilyCovariance.kernel, normalizedFourierInverse_eq_momentumIntegral]
    apply integral_congr_ae
    filter_upwards [] with k
    congr 2
    simp [momentumPairing]
    push_cast
    ring
  have ha (z) : ‖A' z‖ ≤ Real.sqrt C.ordinaryMass := by
    apply (Real.le_sqrt (norm_nonneg _) C.ordinaryMass_pos.le).mpr
    exact (hA _).trans_le (D.multiplier_mass y)
  have hb (x) : ‖B' x‖ ≤ Real.sqrt C.ordinaryMass := by
    apply (Real.le_sqrt (norm_nonneg _) C.ordinaryMass_pos.le).mpr
    exact (hB _).trans_le (D.multiplier_mass y)
  obtain ⟨I,hi',hI⟩ := firstStepFamily_interiorGram _ (D.interior_measurable y)
    (D.interior_bound y)
  have he (x z) : normalizedFourierInverse (fun k => 1 - D.cutoff y k) (x-z) =
      D.interior y (x-z) := by
    rw [FirstStepFamilyCovariance.interior]
    simp_rw [normalizedFourierInverse_eq_momentumIntegral]
    apply integral_congr_ae
    filter_upwards [D.identity y] with k hk
    rw [hk]
  obtain ⟨W,O,J,hO,hJ,hw,hj,ho'⟩ := correctGram_directSum_tradeoff
    (fun z => (correctGramCharacter_memLp z).toLp (correctGramCharacter z))
    I A' B' C.ordinaryMass C.ordinaryMass_pos u hu
    (fun z => (correctGramCharacter_toLp_norm z).le) hI ha hb
  exact ⟨W,O,J,fun x z => (hO x z).trans (ho x z),
    fun x z => (hJ x z).trans ((hi' x z).trans (he x z)),hw,hj,ho'⟩

end TiltedIsing.Impl.RG

/-!
## HELPER Statement — `firstStepFamily_ordinaryInterior`

Verbatim Lean statement:

```lean
theorem firstStepFamily_ordinaryInterior {ι : Type*}
    {C : FirstStepFamilyGramConstants} (D : FirstStepFamilyCovariance ι C)
    (u : ℝ) (hu : 0 < u) (y : ι) :
    ∃ W O I : (ℤ × ℤ) → CorrectGramSpace,
      (∀ x z, ⟪W z, O x⟫_ℂ = D.kernel y (x-z)) ∧
      (∀ x z, ⟪W z, I x⟫_ℂ = D.interior y (x-z)) ∧
      (∀ z, ‖W z‖ ≤ Real.sqrt (1 + u^2)) ∧
      (∀ x, ‖I x‖ ≤ 1) ∧ (∀ x, ‖O x‖ ≤ C.ordinaryMass / u)
```

* This is an internal family helper, not `#moving-cutoff-first-step`.
* the proof of Lemma 5.27 [`lem:moving-first-integration`]: cutoff-dependent covariance, external-leg, and common-envelope data
  are represented by the numerical class records and their actual kernels.
* Family members (`member`) occur after the numerical constants. Gram vectors may
  vary with the member; numerical bounds do not.
* No literature input is introduced by this helper.
-/
