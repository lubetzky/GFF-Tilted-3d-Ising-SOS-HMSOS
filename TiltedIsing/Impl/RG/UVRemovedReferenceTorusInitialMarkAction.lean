-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkBounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Tactic

/-! # The root-pinned row acts on retained fields as the continuum kernel

(`lem:all-order-reference-sampling`: "the bulk localized trees built from
linear propagators and local reference vertices have the same values on the lattice and in the continuum"); 

The twisted quotient rows of the sampler are measurable and
uniformly bounded in the continuum offset, so every root-pinned row is
the vector integral of an integrable function. Pairing the non-root legs
with retained plane waves whose restriction to the period group is the
twist reproduces, leg by leg, the continuum plane waves at the lifted
positions (`referenceUV_torusSampling_planeWave`). Summing over the
lattice positions therefore gives the continuum kernel tested against the
plane waves, with the root leg still sampled at the class `0`.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- Complex scalars pass through the multiplication pairing of a complex
vector measure. -/
theorem referenceTorus_vectorIntegral_const_mul {X : Type*} [MeasurableSpace X]
    (ν : VectorMeasure X ℂ) (c : ℂ) (f : X → ℂ) :
    (∫ᵛ x, c * f x ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) =
      c * ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; ν] := by
  rw [VectorMeasure.integral_eq_setToFun, VectorMeasure.integral_eq_setToFun]
  have h := setToFun_smul (𝕜 := ℂ)
    (dominatedFinMeasAdditive_cbmApplyMeasure ν (ContinuousLinearMap.mul ℝ ℂ))
    (fun c s x => by
      rw [transpose_eq_cbmApplyMeasure, cbmApplyMeasure_apply, cbmApplyMeasure_apply]
      simp only [ContinuousLinearMap.mul_apply', smul_eq_mul, mul_assoc]) c f
  exact h

/-- The twisted quotient rows are measurable in the continuum offset. -/
theorem referenceTorus_twistedRow_measurable (Γ : AddSubgroup (ℤ × ℤ)) (τ : Γ → ℂ)
    (hτ : ∀ b, ‖τ b‖ = 1) (k : ℝ × ℝ → ℂ) (hk : Measurable k)
    (hsum : ∀ x : ℝ × ℝ, Summable fun z : ℤ × ℤ => ‖k (x - rgIntegerDisplacement z)‖)
    (a : (ℤ × ℤ) ⧸ Γ) :
    Measurable fun x => referenceUV_torusTwistedSamplingRow Γ τ k x a := by
  let E := infraredTorusImageEquiv Γ
  let F : Finset Γ → ℝ × ℝ → ℂ := fun s x =>
    ∑ b ∈ s, τ b * k (x - rgIntegerDisplacement (E (a, b)))
  refine measurable_of_tendsto_metrizable' (Filter.atTop : Filter (Finset Γ)) (f := F)
    (fun s => Finset.measurable_sum _ fun b _ =>
      measurable_const.mul (hk.comp (measurable_id.sub_const _))) ?_
  refine tendsto_pi_nhds.mpr fun x => ?_
  exact (infraredTwistedPeriodization_summable Γ τ hτ
    (fun z => k (x - rgIntegerDisplacement z)) (hsum x) a).hasSum

/-- A unit-modulus twisted row is bounded by the planar absolute row. -/
theorem referenceTorus_twistedRow_norm_le (Γ : AddSubgroup (ℤ × ℤ)) (τ : Γ → ℂ)
    (hτ : ∀ b, ‖τ b‖ = 1) (k : ℝ × ℝ → ℂ) (x : ℝ × ℝ) (a : (ℤ × ℤ) ⧸ Γ) (M : ℝ)
    (hM0 : 0 ≤ M)
    (hM : (∑' z : ℤ × ℤ, ‖k (x - rgIntegerDisplacement z)‖ₑ) ≤ ENNReal.ofReal M) :
    ‖referenceUV_torusTwistedSamplingRow Γ τ k x a‖ ≤ M := by
  have hinj : Function.Injective fun b : Γ => infraredTorusImageEquiv Γ (a, b) :=
    (infraredTorusImageEquiv Γ).injective.comp fun _ _ h => (Prod.ext_iff.mp h).2
  have h1 := referenceTorus_twistedRow_enorm_le Γ τ hτ k x a
  have h2 : referenceTorus_rowMajorant Γ k x a ≤
      ∑' z : ℤ × ℤ, ‖k (x - rgIntegerDisplacement z)‖ₑ :=
    ENNReal.tsum_comp_le_tsum_of_injective hinj fun z => ‖k (x - rgIntegerDisplacement z)‖ₑ
  have h3 := (h1.trans h2).trans hM
  rw [← ofReal_norm] at h3
  exact (ENNReal.ofReal_le_ofReal_iff hM0).mp h3

/-- The absolute planar row of the sampler is uniformly bounded. -/
theorem referenceTorus_sampler_absRow_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : InfraredShellData) (h : ℕ), 2 * infraredScale D h ≤ 1 →
      ∀ x : ℝ × ℝ, (∑' z : ℤ × ℤ,
        ‖shellInverseFourierInterpolation (renormalizedExternalCutoff D h)
          (x - rgIntegerDisplacement z)‖ₑ) ≤ ENNReal.ofReal C := by
  obtain ⟨C, c, hC, hc, hb⟩ := jetSampling_row_bound
  refine ⟨C, hC, fun D h hd x => ?_⟩
  have H := hb D h hd 0 le_rfl hc.le x
  simpa only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, mul_one] using H

/-- The planar absolute row of the sampler is summable at every
offset. -/
theorem referenceTorus_sampler_summable (D : InfraredShellData) (h : ℕ) (x : ℝ × ℝ) :
    Summable fun z : ℤ × ℤ =>
      ‖shellInverseFourierInterpolation (renormalizedExternalCutoff D h)
        (x - rgIntegerDisplacement z)‖ :=
  ((finTwoArrowEquiv ℤ).summable_iff
    (f := fun y : ℤ × ℤ => ‖shellInverseFourierInterpolation
      (renormalizedExternalCutoff D h) (x - rgIntegerDisplacement y)‖)).mp
    (jetSampling_summable D h x)

/-- The integrand of a root-pinned row of the sampler is integrable
against the product of the torus Haar measure and a finite pinned
measure. -/
theorem referenceTorus_initialMarkIntegrand_integrable (D : InfraredShellData) (h : ℕ)
    (hd : 2 * infraredScale D h ≤ 1) (L : ℝ) [Fact (0 < L)] (Γ : AddSubgroup (ℤ × ℤ))
    (τ : Γ → ℂ) (hτ : ∀ b, ‖τ b‖ = 1) {n : ℕ}
    (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (a : Fin n → (ℤ × ℤ) ⧸ Γ) (c : ℂ) :
    let k := shellInverseFourierInterpolation (renormalizedExternalCutoff D h)
    (((volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ fun _ => (1 : ℂ)).prod μ
        (ContinuousLinearMap.mul ℝ ℂ)).Integrable fun z =>
      (referenceUV_torusTwistedSamplingRow Γ τ k (referenceUV_squareCellLift L z.1) 0 *
        ∏ i : Fin n, referenceUV_torusTwistedSamplingRow Γ τ k
          (referenceUV_squareCellLift L z.1 + z.2 i.succ) (a i)) * c := by
  intro k
  obtain ⟨C, hC, hrow⟩ := referenceTorus_sampler_absRow_le
  let ν := (volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ fun _ => (1 : ℂ)
  have hν : ν.variation = volume := by
    rw [Measure.variation_withDensityᵥ (integrable_const 1)]
    simp
  have : IsFiniteMeasure ν.variation := hν ▸ inferInstance
  have hk : Measurable k := (jetSampling_continuous D h).measurable
  let R := referenceUV_torusTwistedSamplingRow Γ τ k
  have hR (p : (ℤ × ℤ) ⧸ Γ) : Measurable fun x => R x p :=
    referenceTorus_twistedRow_measurable Γ τ hτ k hk (referenceTorus_sampler_summable D h) p
  have hRb (x : ℝ × ℝ) (p : (ℤ × ℤ) ⧸ Γ) : ‖R x p‖ ≤ C :=
    referenceTorus_twistedRow_norm_le Γ τ hτ k x p C hC.le (hrow D h hd x)
  have hℓ := referenceUV_squareCellLift_measurable L
  have hpos (i : Fin n) : Measurable fun z : ReferenceUVSquareTorus L ×
      (Fin (n + 1) → ℝ × ℝ) => referenceUV_squareCellLift L z.1 + z.2 i.succ :=
    (hℓ.comp measurable_fst).add ((measurable_pi_apply i.succ).comp measurable_snd)
  have hmeas : Measurable fun z : ReferenceUVSquareTorus L × (Fin (n + 1) → ℝ × ℝ) =>
      (R (referenceUV_squareCellLift L z.1) 0 *
        ∏ i : Fin n, R (referenceUV_squareCellLift L z.1 + z.2 i.succ) (a i)) * c :=
    (((hR 0).comp (hℓ.comp measurable_fst)).mul
      (Finset.measurable_prod _ fun i _ => (hR (a i)).comp (hpos i))).mul measurable_const
  apply Integrable.prod_vectorMeasure
  refine Integrable.of_bound hmeas.aestronglyMeasurable (C * C ^ n * ‖c‖)
    (Filter.Eventually.of_forall fun z => ?_)
  rw [norm_mul, norm_mul, norm_prod]
  gcongr
  · exact hRb _ _
  · calc ∏ i : Fin n, ‖R (referenceUV_squareCellLift L z.1 + z.2 i.succ) (a i)‖ ≤
          ∏ _i : Fin n, C := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            (fun i _ => hRb _ _)
      _ = C ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The root-pinned row reproduces the continuum kernel on retained plane
waves. Pair the non-root legs with plane waves of momenta `q i`
inside the plateau of the sampler and the Brillouin zone, each restricting
on the period group `Γ` to the twist `τ` (for `Γ = Lℤ²` and antiperiodic
momenta this is the common antiperiodic sign). Then the lattice sum of
the row against the characters at the class representatives is the
continuum integral of the plane waves at the lifted leg positions; the
root leg is still sampled at the class `0`. -/
theorem referenceTorus_initialMarkRow_planeWave (D : InfraredShellData) (h : ℕ)
    (hd : 2 * infraredScale D h ≤ 1) (L : ℝ) [Fact (0 < L)] (Γ : AddSubgroup (ℤ × ℤ))
    [Fintype ((ℤ × ℤ) ⧸ Γ)] (τ : Γ → ℂ) (hτ : ∀ b, ‖τ b‖ = 1) {n : ℕ}
    (q : Fin n → ℝ × ℝ) (hπ : ∀ i, ‖q i‖ ≤ Real.pi) (hq : ∀ i, ‖q i‖ ≤ 2 * infraredScale D h)
    (hτq : ∀ i (b : Γ), τ b = referenceUV_samplingCharacter (q i) b.val)
    (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    let k := shellInverseFourierInterpolation (renormalizedExternalCutoff D h)
    (∑ a : Fin n → (ℤ × ℤ) ⧸ Γ, referenceTorus_initialMarkRow L Γ τ k μ a *
        ∏ i, referenceUV_samplingCharacter (q i) (infraredTorusImageEquiv Γ (a i, 0))) =
      ∫ᵛ z, referenceUV_torusTwistedSamplingRow Γ τ k (referenceUV_squareCellLift L z.1) 0 *
        ∏ i : Fin n, Complex.exp (Complex.I * (momentumPairing (q i)
          (referenceUV_squareCellLift L z.1 + z.2 i.succ) : ℂ))
      ∂[ContinuousLinearMap.mul ℝ ℂ;
        ((volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ fun _ => (1 : ℂ)).prod μ
          (ContinuousLinearMap.mul ℝ ℂ)] := by
  intro k
  let B := ContinuousLinearMap.mul ℝ ℂ
  let ν := ((volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ fun _ => (1 : ℂ)).prod μ B
  let R := referenceUV_torusTwistedSamplingRow Γ τ k
  let ℓ := referenceUV_squareCellLift L
  let χ (i : Fin n) (p : (ℤ × ℤ) ⧸ Γ) :=
    referenceUV_samplingCharacter (q i) (infraredTorusImageEquiv Γ (p, 0))
  let F (a : Fin n → (ℤ × ℤ) ⧸ Γ) (z : ReferenceUVSquareTorus L × (Fin (n + 1) → ℝ × ℝ)) :=
    (R (ℓ z.1) 0 * ∏ i : Fin n, R (ℓ z.1 + z.2 i.succ) (a i)) * ∏ i, χ i (a i)
  have hint (a : Fin n → (ℤ × ℤ) ⧸ Γ) : ν.Integrable (F a) :=
    referenceTorus_initialMarkIntegrand_integrable D h hd L Γ τ hτ μ a _
  have hrowa (a : Fin n → (ℤ × ℤ) ⧸ Γ) :
      referenceTorus_initialMarkRow L Γ τ k μ a * ∏ i, χ i (a i) = ∫ᵛ z, F a z ∂[B; ν] := by
    rw [mul_comm]
    unfold referenceTorus_initialMarkRow
    rw [← referenceTorus_vectorIntegral_const_mul]
    exact congrArg (fun f => ∫ᵛ z, f z ∂[B; ν]) (funext fun z => mul_comm _ _)
  have hleg (i : Fin n) (x : ℝ × ℝ) :
      (∑ p, R x p * χ i p) = Complex.exp (Complex.I * (momentumPairing (q i) x : ℂ)) := by
    have hτi : τ = fun b : Γ => referenceUV_samplingCharacter (q i) b.val :=
      funext fun b => hτq i b
    have H := referenceUV_torusSampling_planeWave Γ D h x (q i) (hπ i) (hq i)
    simp only at H
    rw [← hτi] at H
    exact H
  calc
    _ = ∑ a : Fin n → (ℤ × ℤ) ⧸ Γ, ∫ᵛ z, F a z ∂[B; ν] :=
      Finset.sum_congr rfl fun a _ => hrowa a
    _ = ∫ᵛ z, ∑ a : Fin n → (ℤ × ℤ) ⧸ Γ, F a z ∂[B; ν] :=
      (VectorMeasure.integral_finsetSum _ fun a _ => hint a).symm
    _ = _ := by
      congr 1
      funext z
      have hz : (∑ a : Fin n → (ℤ × ℤ) ⧸ Γ, F a z) =
          R (ℓ z.1) 0 * ∏ i : Fin n, ∑ p, R (ℓ z.1 + z.2 i.succ) p * χ i p := by
        rw [Fintype.prod_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [F, Finset.prod_mul_distrib, mul_assoc]
      rw [hz]
      simp only [hleg]
      rfl

/-! ## Statement (helpers, not a source node)

* `referenceTorus_twistedRow_measurable`, `referenceTorus_twistedRow_norm_le`,
 `referenceTorus_initialMarkIntegrand_integrable`: the twisted quotient rows
 of the sampler are measurable and bounded by the planar absolute row,
 so the root-pinned row is the vector integral of an integrable function.
* `referenceTorus_initialMarkRow_planeWave`: for plane waves of momenta in
 the sampler plateau (`‖q‖ ≤ 2 s_h`) and the Brillouin zone (`‖q‖ ≤ π`),
 whose restriction to `Γ` is the twist, the lattice sum of the row against
 the characters at the class representatives equals the continuum
 integral of the plane waves at the lifted non-root leg positions.
* NOT proved here: the root leg is not tested; it remains the twisted row
 at the class `0` (translation covariance of the full quotient kernel is
 not formed, by design: `finiteVolumeLift_not_summable_norm`).
-/

end TiltedIsing.Impl.RG
