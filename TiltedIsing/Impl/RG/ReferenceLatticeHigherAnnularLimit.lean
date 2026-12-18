-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeHigherAnnularSource
public import TiltedIsing.Impl.RG.ReferenceLatticeHigherNumeratorTaylor
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Tactic

/-! # Higher annular pairings at small coupling on the adapted carrier -/

public section

open Classical Filter Metric
open scoped FourierTransform SchwartzMap Topology BigOperators Polynomial

namespace TiltedIsing.Impl.RG

private theorem referenceLatticeHigherVacuumPolynomial_eval
    (D : ReferenceLatticeCarrierDatum) (v : (ℤ × ℤ) → ℂ) {m : ℕ}
    (J : Fin m → ReferenceDensityTorusSource) (g : ℂ) :
    (referenceLatticeCarrierInsertionPolynomial D v
      (referenceLatticeCarrierHigherSourceProduct D J ∅)).eval g =
      referenceLatticeCarrierPartition D g v ∅ := by
  rw [referenceLatticeCarrierInsertionPolynomial_eval]
  simp only [referenceLatticeCarrierHigherSourceProduct, Finset.prod_empty, Subalgebra.coe_one]
  exact referenceLatticeCarrierWardInsertion_one D g v

private theorem referenceLatticeHigherNumerator_tendsto_zero_of_vacuumBound
    (D : ℕ → ReferenceLatticeCarrierDatum) (v : (ℤ × ℤ) → ℂ)
    {m : ℕ} (hm : 0 < m) (J : Fin m → ReferenceDensityTorusSource)
    (R M : ℝ) (hR : 0 < R)
    (hW : ∀ N g, ‖g‖ = R → ‖referenceLatticeCarrierPartition (D N) g v ∅‖ ≤ M)
    (hzero : ∀ r, Tendsto (fun N => referenceLatticeCarrierPolarizedCoefficient (D N) v J r)
      atTop (𝓝 0)) :
    let W N A := referenceLatticeCarrierInsertionPolynomial (D N) v
      (referenceLatticeCarrierHigherSourceProduct (D N) J A)
    ∀ r, Tendsto (fun N => (referenceLatticeSourceMomentNumerator (W N)).coeff r)
      atTop (𝓝 0) := by
  intro W r
  have hb (j : ℕ) : IsBoundedUnder (· ≤ ·) atTop
      (fun N => ‖(W N ∅ ^ m).coeff j‖) := by
    refine isBoundedUnder_of ⟨M ^ m / R ^ j, fun N => ?_⟩
    refine referenceLattice_polynomial_coeff_cauchy _ j R (M ^ m) hR (fun g hg => ?_)
    rw [Polynomial.eval_pow, norm_pow]
    apply pow_le_pow_left₀ (norm_nonneg _) _ _
    change ‖(referenceLatticeCarrierInsertionPolynomial (D N) v
      (referenceLatticeCarrierHigherSourceProduct (D N) J ∅)).eval g‖ ≤ M
    rw [referenceLatticeHigherVacuumPolynomial_eval]
    exact hW N g hg
  have heq (N : ℕ) : (referenceLatticeSourceMomentNumerator (W N)).coeff r =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal r, (W N ∅ ^ m).coeff ij.1 *
        referenceLatticeCarrierPolarizedCoefficient (D N) v J ij.2 :=
    referenceLatticeCarrierHigherNumerator_coeff (D N) v hm J r
  simp_rw [heq]
  have hl (ij : ℕ × ℕ) (_ : ij ∈ Finset.HasAntidiagonal.antidiagonal r) :
      Tendsto (fun N => (W N ∅ ^ m).coeff ij.1 *
        referenceLatticeCarrierPolarizedCoefficient (D N) v J ij.2) atTop (𝓝 0) :=
    isBoundedUnder_le_mul_tendsto_zero (hb _) (hzero _)
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum _ hl

/-- Small-disc part, following The connected
pairing includes all coincident positions. The UV limit at each fixed
adapted period is identically zero on a common closed coupling disc. -/
theorem referenceLatticeHigherAnnularPairing_tendsto_zero_smallCoupling
    (P : GMT20WardTorusParameters) {w δ : ℝ}
    (hP : ReferenceLatticeWardHasGaussianWidth P w) (hδ : 0 < δ) (hw : δ ≤ w)
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1) :
    ∃ ε > (0 : ℝ), ∀ S ∈ K, ∀ V ≥ (1 : ℝ), let B := Real.sqrt V • S
      ∀ (hB : B.det ≠ 0) (m : ℕ), 3 ≤ m →
        ∀ (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
          (hcompact : ∀ i ω, HasCompactSupport (𝓕 (J i ω : ReferenceSamplingPlane → ℂ))),
        (∀ i ω, (0 : ReferenceSamplingPlane) ∉
          tsupport (𝓕 (J i ω : ReferenceSamplingPlane → ℂ))) →
        let sources i := referenceLatticeAnnularSource B hB (J i) (hcompact i)
        let D := referenceLatticeDatum χ B hB
        let v p := P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p)
        let W N A := referenceLatticeCarrierInsertionPolynomial (D N) v
          (referenceLatticeCarrierHigherSourceProduct (D N) sources A)
        TendstoUniformlyOn (fun N g =>
          referenceTorus_terminalCoefficient (fun A => (W N A).eval g) ((W N ∅).eval g))
          0 atTop (closedBall 0 ε) := by
  obtain ⟨ε, hε, hlimit⟩ := referenceLatticeHigherConnected_tendsto_zero_of_numeratorCoefficients
    P hP hδ hw χ K hK hvol
  obtain ⟨γ, hγ, hbound⟩ := referenceLatticeWardProjectedSources_bounded_of_gaussianWidth χ K
    hK hvol δ hδ
  refine ⟨ε, hε, ?_⟩
  intro S hS V hV B hB m hm J hcompact haway sources D v W
  refine hlimit S hS V hV hB m sources ?_
  obtain ⟨M, hM, hMbound⟩ := hbound S hS V hV hB ∅ 0 (fun _ _ _ => 0)
  let R := γ / 2
  have hR : 0 < R := half_pos hγ
  apply referenceLatticeHigherNumerator_tendsto_zero_of_vacuumBound
    D v (by omega) sources R M hR
  · intro N g hg
    have hγg : ‖g‖ < γ := by rw [hg]; dsimp [R]; linarith
    change ‖referenceLatticeTorusPartition χ B hB N g v ∅‖ ≤ M
    have hv : v = (fun p => (referenceLatticeWardGaussianWidthWeight w 0
        (referenceLatticePeriodicMomentum B p) : ℂ)) := funext fun p => hP _
    rw [hv]
    have h := hMbound w hw N g hγg (fun _ => 0) (Fin.elim0)
    rw [show referenceLatticeWardProjectedSource ∅ (fun ω p => ∑ i : Fin 0, (0 : ℂ) * 0) = ∅
      from by simp [referenceLatticeWardProjectedSource]] at h
    exact h
  · intro r
    let i : Fin m := ⟨0, by omega⟩
    apply referenceLatticeCarrierPolarizedCoefficient_tendsto_zero χ K hK hvol S hS
      (Real.sqrt V) (Real.sqrt_pos.mpr (zero_lt_one.trans_le hV)) hB hm sources i
    · exact referenceLatticeAnnularSource_momentum_ne_zero B hB (J i) (hcompact i) (haway i)
    · exact hP.summable (hδ.trans_le hw) B hB

/-! ### Statement for Lemma 5.55 [`lem:reference-density-gaussian`]

```lean
theorem referenceLatticeHigherAnnularPairing_tendsto_zero_smallCoupling
 (P: GMT20WardTorusParameters) {w δ : ℝ}
 (hP: ReferenceLatticeWardHasGaussianWidth P w) (hδ : 0 < δ) (hw: δ ≤ w)
 (χ : ReferenceLatticeProfile) (K: Set (Matrix (Fin 2) (Fin 2) ℝ))
 (hK: IsCompact K) (hvol: ∀ S ∈ K, referenceLatticeVolume S = 1):
 ∃ ε > (0 : ℝ), ∀ S ∈ K, ∀ V ≥ (1 : ℝ), let B := Real.sqrt V • S
 ∀ (hB: B.det ≠ 0) (m: ℕ), 3 ≤ m →
 ∀ (J: Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
 (hcompact: ∀ i ω, HasCompactSupport (𝓕 (J i ω : ReferenceSamplingPlane → ℂ))),
 (∀ i ω, (0 : ReferenceSamplingPlane) ∉
 tsupport (𝓕 (J i ω : ReferenceSamplingPlane → ℂ))) →
 let sources i := referenceLatticeAnnularSource B hB (J i) (hcompact i)
 let D := referenceLatticeDatum χ B hB
 let v p := P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p)
 let W N A := referenceLatticeCarrierInsertionPolynomial (D N) v
 (referenceLatticeCarrierHigherSourceProduct (D N) sources A)
 TendstoUniformlyOn (fun N g =>
 referenceTorus_terminalCoefficient (fun A => (W N A).eval g) ((W N ∅).eval g))
 0 atTop (closedBall 0 ε)
```

- The shared Gaussian potential and cutoff are given by `hP` and `χ`.
- The positive coupling radius is chosen before the compact-family shape, area,
 source order, and list of test profiles.
- `3 ≤ m` is the higher source order. The compactness and exclusion of zero
 are imposed on every chiral Fourier test.
- The terminal coefficient uses the full tested finite-carrier moment product,
 including coincidences, divided by the actual vacuum.
- The limit is zero at fixed periods, uniformly on the small closed disc.
 The construction-domain continuation and the scale-sum comparison
 are subsequent steps.
-/

end TiltedIsing.Impl.RG
