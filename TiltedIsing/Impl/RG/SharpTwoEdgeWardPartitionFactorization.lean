-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianPartialProjection
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardPartitionMajorant
public import TiltedIsing.Impl.RG.ReferenceDensityNormalizationDictionary
public import TiltedIsing.Impl.RG.ReferenceUVTorusLog
public import TiltedIsing.Impl.RG.ReferenceUVCommonCarrierLog
import TiltedIsing.Impl.RG.ReferenceUVTorusBandComposition
import TiltedIsing.Impl.RG.ReferenceDensityFullBubbleBound
import TiltedIsing.Impl.RG.ReferenceUVTorusPartitionDerivatives
import Mathlib.Tactic

/-! # The scale-zero factorization of the Ward partition series: (O1)

Route X, the partition half of (U). The route integrates "the finitely
many modes below scale 0 exactly": with `h_IR` below every antiperiodic momentum,

`[gⁿ] W_{L,N} = E_IR([gⁿ] Z^IR_N)`,

where
* `E_IR` is the Gaussian functional of the band `(h_IR, 0]` on the algebra of the INFRARED field
 modes (chirality and momentum with nonvanishing scale-zero cutoff). This algebra and `E_IR` do
 not depend on the ultraviolet cutoff `N`;
* `Z^IR_N` is the scale-zero partition series (the band `(0, N]` integrated with every field
 retained, `referenceUV_torusPartitionSeries L hL 0 N N id`), projected onto the
 infrared generators and rescaled `g ↦ g/Δ` (GMT20's normalization `λ = 1/(Z√Δ)`).

The proof: (O1a) the Ward coefficient is `Δ⁻ⁿ (n!)⁻¹ E_ref(Vⁿ)` and `E_ref` is the band functional
of `(h_IR, N]` with either sign (`Vⁿ` has an even number of pairs); (O1b) the band splits at `0`
(`referenceUV_externalSubstitution_integrate_add`); (O1c) the covariance of `(h_IR, 0]` vanishes
off the infrared modes, so its functional factors through the partial generator map
(`gaussianCovarianceFunctional_eq_comp_partialGeneratorMap`).

Combined with the majorant of `SharpTwoEdgeWardPartitionMajorant.lean`, the partition half of
(U) now rests on (O2) alone: bounds on the coordinates of the formal logarithm of `Z^IR_N`
(`gmt20WardPartition_norm_le_of_irLogBound`).
-/

public section

namespace TiltedIsing.Impl.RG

open Grassmann PowerSeries

/-! ## The infrared modes -/

/-- The infrared momenta of the square reference torus: those on which the cumulative cutoff
at scale `0` does not vanish. -/
@[expose] def referenceIRMomentumSet (L : ℝ) : Set (ℤ × ℤ) := {k | referenceDensityScaleCutoff L 0 k ≠ 0}

theorem momentumNorm_smul_le_of_le_one {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (q : ℝ × ℝ) :
    momentumNorm (c • q) ≤ momentumNorm q := by
  unfold momentumNorm
  apply Real.sqrt_le_sqrt
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have h2 : c ^ 2 ≤ 1 := by nlinarith
  have h : (c * q.1) ^ 2 + (c * q.2) ^ 2 = c ^ 2 * (q.1 ^ 2 + q.2 ^ 2) := by ring
  rw [h]
  exact mul_le_of_le_one_left (by positivity) h2

/-- Every infrared momentum is retained at every ultraviolet cutoff `N ≥ 0`. -/
theorem referenceDensityCutoffMultiplier_ne_zero_of_mem_irMomentumSet (L : ℝ) (N : ℕ)
    {k : ℤ × ℤ} (hk : k ∈ referenceIRMomentumSet L) :
    referenceDensityCutoffMultiplier L N k ≠ 0 := by
  have hk' : honeycombShellCutoff (referenceDensityPhysicalModeMomentum L k) ≠ 0 := by
    have h := hk
    simp only [referenceIRMomentumSet, Set.mem_setOf_eq, referenceDensityScaleCutoff, neg_zero,
      zpow_zero, one_smul, referenceDensityShellMomentum] at h
    exact h
  have hpos := lt_of_le_of_ne (honeycombShellCutoff_mem_unitInterval _).1 (Ne.symm hk')
  rw [referenceDensityCutoffMultiplier_eq_physical]
  have hc0 : (0 : ℝ) ≤ (referenceDensityPhysicalCutoffScale N)⁻¹ := by
    unfold referenceDensityPhysicalCutoffScale referenceDensityUVScale
    positivity
  have hc1 : (referenceDensityPhysicalCutoffScale N)⁻¹ ≤ (1 : ℝ) := by
    unfold referenceDensityPhysicalCutoffScale referenceDensityUVScale
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hle := honeycombShellCutoff_antitone _ _
    (momentumNorm_smul_le_of_le_one hc0 hc1 (referenceDensityPhysicalModeMomentum L k))
  exact (lt_of_lt_of_le hpos hle).ne'

theorem referenceIRMomentumSet_finite (L : ℝ) (hL : 0 < L) : (referenceIRMomentumSet L).Finite :=
  (referenceDensityRetainedModeSet_finite L hL 0).subset fun _ hk =>
    referenceDensityCutoffMultiplier_ne_zero_of_mem_irMomentumSet L 0 hk

/-- The infrared field modes: a chirality and an infrared momentum. This type does not depend
on the ultraviolet cutoff. (`hL` is carried only for the finiteness instance.) -/
@[expose] def ReferenceIRMode (L : ℝ) (_hL : 0 < L) := Bool × {k : ℤ × ℤ // k ∈ referenceIRMomentumSet L}

instance referenceIRModeFinite (L : ℝ) (hL : 0 < L) : Finite (ReferenceIRMode L hL) := by
  haveI := (referenceIRMomentumSet_finite L hL).to_subtype
  unfold ReferenceIRMode
  infer_instance

noncomputable instance referenceIRModeFintype (L : ℝ) (hL : 0 < L) :
    Fintype (ReferenceIRMode L hL) :=
  Fintype.ofFinite _

/-- The infrared mode of chirality `b` and momentum `k`. -/
@[expose] def ReferenceIRMode.mk (L : ℝ) (hL : 0 < L) (b : Bool) (k : ℤ × ℤ)
    (hk : k ∈ referenceIRMomentumSet L) : ReferenceIRMode L hL :=
  Prod.mk b (Subtype.mk k hk)

/-- The chirality of an infrared mode. -/
@[expose] def ReferenceIRMode.chirality {L : ℝ} {hL : 0 < L} (x : ReferenceIRMode L hL) : Bool :=
  Prod.fst x

/-- The momentum of an infrared mode. -/
@[expose] def ReferenceIRMode.momentum {L : ℝ} {hL : 0 < L} (x : ReferenceIRMode L hL) :
    ℤ × ℤ :=
  Subtype.val (Prod.snd x)

theorem ReferenceIRMode.mk_inj {L : ℝ} {hL : 0 < L} {b b' : Bool} {k k' : ℤ × ℤ}
    {hk : k ∈ referenceIRMomentumSet L} {hk' : k' ∈ referenceIRMomentumSet L}
    (h : ReferenceIRMode.mk L hL b k hk = ReferenceIRMode.mk L hL b' k' hk') : b = b' ∧ k = k' := by
  have h' : (Prod.mk b (Subtype.mk k hk) : Bool × {k : ℤ × ℤ // k ∈ referenceIRMomentumSet L}) =
      Prod.mk b' (Subtype.mk k' hk') := h
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at h'
  exact h'

@[simp] theorem ReferenceIRMode.chirality_mk (L : ℝ) (hL : 0 < L) (b : Bool) (k : ℤ × ℤ)
    (hk : k ∈ referenceIRMomentumSet L) : (ReferenceIRMode.mk L hL b k hk).chirality = b := rfl

@[simp] theorem ReferenceIRMode.momentum_mk (L : ℝ) (hL : 0 < L) (b : Bool) (k : ℤ × ℤ)
    (hk : k ∈ referenceIRMomentumSet L) : (ReferenceIRMode.mk L hL b k hk).momentum = k := rfl

/-- The number of infrared field modes. -/
noncomputable abbrev referenceIRDim (L : ℝ) (hL : 0 < L) : ℕ := Fintype.card (ReferenceIRMode L hL)

open Classical in
/-- The partial relabelling of the cutoff-`N` field coordinates onto the infrared ones. -/
@[expose] noncomputable def referenceIRSelector (L : ℝ) (hL : 0 < L) (N : ℕ)
    (i : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) :
    Option (Fin (referenceIRDim L hL)) :=
  if h : (referenceDensityTorusDecode L hL N i).2.val ∈ referenceIRMomentumSet L then
    some (Fintype.equivFin (ReferenceIRMode L hL)
      (ReferenceIRMode.mk L hL (referenceDensityTorusDecode L hL N i).1
        (referenceDensityTorusDecode L hL N i).2.val h))
  else none

/-- The covariance of the band `(h_IR, 0]` on the infrared coordinates, with the pair-order
sign. -/
@[expose] noncomputable def referenceIRCovariance (L : ℝ) (hL : 0 < L) :
    Matrix (Fin (referenceIRDim L hL)) (Fin (referenceIRDim L hL)) ℂ :=
  Matrix.diagonal fun a =>
    -((L : ℂ) ^ 2 * referenceDensityScalePropagator L 0
      ((Fintype.equivFin (ReferenceIRMode L hL)).symm a).chirality
      ((Fintype.equivFin (ReferenceIRMode L hL)).symm a).momentum)

/-- **(O1c) The infrared projection.** Below an infrared endpoint `h` (all cutoffs vanish),
the Gaussian functional of the band `(h, 0]` on the cutoff-`N` carrier is the infrared
functional after the projection onto the infrared generators. -/
theorem referenceUV_bandCovariance_infrared_eq_comp (L : ℝ) (hL : 0 < L) (N : ℕ) (h : ℤ)
    (hIR : ∀ k, referenceDensityScaleCutoff L h k = 0) :
    gaussianCovarianceFunctional (-referenceUV_bandCovariance L hL h 0 N) =
      (gaussianCovarianceFunctional (referenceIRCovariance L hL)).comp
        (ExteriorAlgebra.map (partialGeneratorMap (referenceIRSelector L hL N))).toLinearMap := by
  have hprop0 : ∀ ω k, referenceDensityScaleCutoff L 0 k = 0 →
      referenceDensityScalePropagator L 0 ω k = 0 := by
    intro ω k hk
    simp [referenceDensityScalePropagator, hk]
  have hproph : ∀ ω k, referenceDensityScalePropagator L h ω k = 0 := by
    intro ω k
    simp [referenceDensityScalePropagator, hIR k]
  have hdec : Function.Injective (referenceDensityTorusDecode L hL N) :=
    (referenceDensityTorusFieldModeEquiv L hL N).symm.injective
  apply gaussianCovarianceFunctional_eq_comp_partialGeneratorMap
  · intro i j a b hi hj
    unfold referenceIRSelector at hi hj
    by_cases hi' : (referenceDensityTorusDecode L hL N i).2.val ∈ referenceIRMomentumSet L
    · by_cases hj' : (referenceDensityTorusDecode L hL N j).2.val ∈ referenceIRMomentumSet L
      · rw [dif_pos hi', Option.some.injEq] at hi
        rw [dif_pos hj', Option.some.injEq] at hj
        subst hi hj
        simp only [referenceUV_bandCovariance, referenceIRCovariance, Matrix.neg_apply,
          Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij
          simp [hproph]
        · have hne : Fintype.equivFin (ReferenceIRMode L hL)
              (ReferenceIRMode.mk L hL (referenceDensityTorusDecode L hL N i).1
                (referenceDensityTorusDecode L hL N i).2.val hi') ≠
              Fintype.equivFin (ReferenceIRMode L hL)
              (ReferenceIRMode.mk L hL (referenceDensityTorusDecode L hL N j).1
                (referenceDensityTorusDecode L hL N j).2.val hj') := by
            intro he
            apply hij
            have he' := ReferenceIRMode.mk_inj ((Fintype.equivFin (ReferenceIRMode L hL)).injective he)
            exact hdec (Prod.ext he'.1 (Subtype.ext he'.2))
          simp [hij, hne]
      · rw [dif_neg hj'] at hj
        exact absurd hj (by simp)
    · rw [dif_neg hi'] at hi
      exact absurd hi (by simp)
  · intro i j hi
    unfold referenceIRSelector at hi
    by_cases hi' : (referenceDensityTorusDecode L hL N i).2.val ∈ referenceIRMomentumSet L
    · rw [dif_pos hi'] at hi
      exact absurd hi (by simp)
    · have hk : referenceDensityScaleCutoff L 0 (referenceDensityTorusDecode L hL N i).2.val = 0 := by
        simpa [referenceIRMomentumSet] using hi'
      simp only [referenceUV_bandCovariance, Matrix.neg_apply, Matrix.diagonal_apply]
      split_ifs <;> simp [hprop0 _ _ hk, hproph]
  · intro i j hj
    unfold referenceIRSelector at hj
    by_cases hj' : (referenceDensityTorusDecode L hL N j).2.val ∈ referenceIRMomentumSet L
    · rw [dif_pos hj'] at hj
      exact absurd hj (by simp)
    · have hk : referenceDensityScaleCutoff L 0 (referenceDensityTorusDecode L hL N j).2.val = 0 := by
        simpa [referenceIRMomentumSet] using hj'
      simp only [referenceUV_bandCovariance, Matrix.neg_apply, Matrix.diagonal_apply]
      split_ifs with hij
      · subst hij
        simp [hprop0 _ _ hk, hproph]
      · simp

/-! ## The infrared expectation and the projected scale-zero series -/

/-- The infrared expectation `E_IR` on the even infrared algebra. Independent of `N`. -/
@[expose] noncomputable def referenceIRExpectation (L : ℝ) (hL : 0 < L) :
    Algebra.even (referenceIRDim L hL) →ₗ[ℂ] ℂ :=
  (gaussianCovarianceFunctional (referenceIRCovariance L hL)).comp
    (Algebra.even (referenceIRDim L hL)).val.toLinearMap

/-- The projection `π_IR` of the cutoff-`N` even algebra onto the even infrared algebra. -/
@[expose] noncomputable def referenceIRProjection (L : ℝ) (hL : 0 < L) (N : ℕ) :
    Algebra.even (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) →ₐ[ℂ]
      Algebra.even (referenceIRDim L hL) :=
  evenExteriorMap (partialGeneratorMap (referenceIRSelector L hL N))

/-- The scale-zero partition series of the Ward interaction (reference coupling): the band
`(0, N]` integrated, every field retained. -/
@[expose] noncomputable def gmt20WardScaleZeroPartitionSeries (P : GMT20WardTorusParameters)
    (L : ℝ) (hL : 0 < L) (N : ℕ) :
    PowerSeries (Algebra.even (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) :=
  referenceUV_torusPartitionSeries L hL 0 N N LinearMap.id
    (fun _ : Unit => referenceDensityTorusInteraction L hL N 1 (gmt20WardPotentialSample P L))
    (fun _ => (referenceDensityTorusInteraction_even_zeroScalar L hL N 1 _).1)

/-- `Z^IR_N`: the scale-zero series projected onto the infrared modes, in the Ward coupling
(`g ↦ g/Δ`). -/
@[expose] noncomputable def gmt20WardIRPartitionSeries (P : GMT20WardTorusParameters)
    (L : ℝ) (hL : 0 < L) (N : ℕ) : PowerSeries (Algebra.even (referenceIRDim L hL)) :=
  rescale (algebraMap ℂ (Algebra.even (referenceIRDim L hL)) ((P.discriminant.val : ℂ)⁻¹))
    (PowerSeries.map (referenceIRProjection L hL N).toRingHom
      (gmt20WardScaleZeroPartitionSeries P L hL N))

theorem gmt20WardScaleZeroPartitionSeries_coeff (P : GMT20WardTorusParameters) (L : ℝ)
    (hL : 0 < L) (N n : ℕ) :
    ((coeff n (gmt20WardScaleZeroPartitionSeries P L hL N) : Algebra.even _) : Algebra _) =
      ((n.factorial : ℂ))⁻¹ • externalCovarianceFunctional (-referenceUV_bandCovariance L hL 0 N N)
        (referenceUV_externalSubstitution LinearMap.id
          (referenceDensityTorusInteraction L hL N 1 (gmt20WardPotentialSample P L) ^ n)) := by
  rw [← map_smul]
  change externalCovarianceFunctional _ ((((Finsupp.single () n).support.sort (· ≤ ·)).map
      (fun i => (((Finsupp.single () n) i).factorial : ℂ)⁻¹ •
        referenceUV_externalSubstitution LinearMap.id
          (referenceDensityTorusInteraction L hL N 1 (gmt20WardPotentialSample P L)) ^
            ((Finsupp.single () n) i))).prod) = _
  congr 1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Finsupp.support_single_ne_zero _ hn.ne']
    simp [map_pow]

theorem gmt20WardIRPartitionSeries_coeff (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L)
    (N n : ℕ) :
    ((coeff n (gmt20WardIRPartitionSeries P L hL N) : Algebra.even _) : Algebra _) =
      ((P.discriminant.val : ℂ)⁻¹ ^ n) • ExteriorAlgebra.map
        (partialGeneratorMap (referenceIRSelector L hL N))
        ((coeff n (gmt20WardScaleZeroPartitionSeries P L hL N) : Algebra.even _) : Algebra _) := by
  rw [gmt20WardIRPartitionSeries, coeff_rescale, coeff_map, Subalgebra.coe_mul, Subalgebra.coe_pow,
    Subalgebra.coe_algebraMap, ← map_pow, ← Algebra.smul_def]
  rfl

theorem gmt20WardIRPartitionSeries_constantCoeff (P : GMT20WardTorusParameters) (L : ℝ)
    (hL : 0 < L) (N : ℕ) : constantCoeff (gmt20WardIRPartitionSeries P L hL N) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, gmt20WardIRPartitionSeries, coeff_rescale, coeff_map,
    pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply]
  have h : constantCoeff (gmt20WardScaleZeroPartitionSeries P L hL N) = 1 :=
    referenceUV_torusPartitionSeries_constantCoeff L hL 0 N N LinearMap.id _ _
  rw [h, map_one]

/-- **(O1) The scale-zero factorization** (PROVEN). For every cutoff `N` and order `n`,
`[gⁿ] W_{L,N} = E_IR([gⁿ] Z^IR_N)`, with `E_IR` independent of `N`. -/
theorem gmt20WardPartitionSeries_coeff_eq_irExpectation (P : GMT20WardTorusParameters) (L : ℝ)
    (hL : 0 < L) (N n : ℕ) :
    coeff n (gmt20WardPartitionSeries P L hL N) =
      referenceIRExpectation L hL (coeff n (gmt20WardIRPartitionSeries P L hL N)) := by
  set V := referenceDensityTorusInteraction L hL N 1 (gmt20WardPotentialSample P L) with hVdef
  set h := referenceDensityTorusIRScaleIndex L - 1
  have hIR : ∀ k, referenceDensityScaleCutoff L h k = 0 :=
    referenceDensityScaleCutoff_at_infraredEndpoint_eq_zero L hL
  have hVn : V ^ n ∈ pairHomogeneous _ (2 * n) :=
    pow_mem_pairHomogeneous (referenceDensityTorusInteraction_mem L hL N 1 _) n
  set lam : ℂ := ((P.wavefunction.val * Real.sqrt P.discriminant.val : ℝ) : ℂ)⁻¹ with hlam
  have hscal : ((P.wavefunction.val : ℂ) ^ 2) ^ n * lam ^ (2 * n) =
      ((P.discriminant.val : ℂ)⁻¹) ^ n := by
    have hZ : (P.wavefunction.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.wavefunction.property.ne'
    have hΔ : (P.discriminant.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.discriminant.property.ne'
    have hs : ((Real.sqrt P.discriminant.val : ℝ) : ℂ) ^ 2 = (P.discriminant.val : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt P.discriminant.property.le]
    rw [pow_mul, ← mul_pow]
    congr 1
    rw [hlam]
    push_cast
    rw [inv_pow, mul_pow, hs]
    field_simp
  -- (O1a) the Ward coefficient through the reference band functional of `(h, N]`
  have h1 : coeff n (gmt20WardPartitionSeries P L hL N) =
      (n.factorial : ℂ)⁻¹ * ((P.discriminant.val : ℂ)⁻¹) ^ n *
        gaussianCovarianceFunctional (referenceDensityTorusBandCovariance L hL h N N) (V ^ n) := by
    rw [referenceDensityTorusGaussianExpectation_eq_band_of_lowerCutoff_zero L hL N h hIR,
      gaussianExpectationLinearMap_apply]
    simp only [gmt20WardPartitionSeries, gmt20WardTwoSourceSeries, LinkedCluster.momentSeries,
      coeff_mk, twoSourceEvenMoment, gaussianExpectationLinearMap_apply, Finset.prod_empty,
      one_mul]
    rw [Subalgebra.coe_pow]
    change _ * (_ * gaussianExpectation (gmt20WardGaussianKernel P L hL N) _ (V ^ n)) = _
    rw [gaussianExpectation_pairHomogeneous_scale _ _ (referenceDensityTorusFullKernelDet_ne_zero L hL N)
      (gmt20WardGaussianKernel_det_ne_zero P L hL N) lam (gmt20WardGaussianKernel_inv P L hL N) hVn,
      ← hscal]
    ring
  -- the sign of the covariance is invisible on `2n` pairs
  have h2 : gaussianCovarianceFunctional (referenceDensityTorusBandCovariance L hL h N N) (V ^ n) =
      gaussianCovarianceFunctional (-referenceUV_bandCovariance L hL h N N) (V ^ n) :=
    (gaussianCovarianceFunctional_neg_of_mem_pairHomogeneous _ hVn).symm
  -- (O1b) the split of the band at `0`
  set Y := externalCovarianceFunctional (-referenceUV_bandCovariance L hL 0 N N)
    (referenceUV_externalSubstitution LinearMap.id (V ^ n)) with hY
  have h3 : gaussianCovarianceFunctional (-referenceUV_bandCovariance L hL h N N) (V ^ n) =
      gaussianCovarianceFunctional (-referenceUV_bandCovariance L hL h 0 N) Y := by
    apply smul_one_algebraZero_injective
    rw [← externalCovarianceFunctional_substitution_zero,
      ← externalCovarianceFunctional_substitution_zero,
      referenceUV_bandCovariance_split L hL h 0 N N,
      add_comm (-referenceUV_bandCovariance L hL h 0 N),
      referenceUV_externalSubstitution_integrate_add]
  -- (O1c) the infrared projection
  have h4 : gaussianCovarianceFunctional (-referenceUV_bandCovariance L hL h 0 N) Y =
      gaussianCovarianceFunctional (referenceIRCovariance L hL)
        (ExteriorAlgebra.map (partialGeneratorMap (referenceIRSelector L hL N)) Y) := by
    rw [referenceUV_bandCovariance_infrared_eq_comp L hL N h hIR]
    rfl
  rw [h1, h2, h3, h4]
  change _ = gaussianCovarianceFunctional (referenceIRCovariance L hL)
    ((coeff n (gmt20WardIRPartitionSeries P L hL N) : Algebra.even _) : Algebra _)
  rw [gmt20WardIRPartitionSeries_coeff, gmt20WardScaleZeroPartitionSeries_coeff, ← hVdef, ← hY]
  simp only [map_smul, smul_eq_mul]
  ring

/-! ## The partition half of (U) from (O2) alone -/

theorem grassmannEven_moduleFinite (d : ℕ) : Module.Finite ℂ (Algebra.even d) := by
  haveI : Module.Finite ℂ (Algebra d) := Module.Finite.of_basis (monomialBasis d)
  exact Module.Finite.of_injective (Algebra.even d).val.toLinearMap Subtype.val_injective

/-- A fixed basis of the even subalgebra (used only through `basisCoordNorm`). -/
@[expose] noncomputable def grassmannEvenBasis (d : ℕ) :
    Module.Basis (Fin (Module.finrank ℂ (Algebra.even d))) ℂ (Algebra.even d) :=
  haveI := grassmannEven_moduleFinite d
  Module.finBasis ℂ (Algebra.even d)

/-- **The partition half of (U) from (O2)** (PROVEN UNDER FURTHER ASSUMPTIONS; a conditional
helper, not a source result). (O1) is now discharged; the only premise is `hS`, the bound
`K γ₀⁻ʳ` on the basis coordinates of `[gʳ] log Z^IR_N`, uniform in `N`. The radius `γ₀` passes
unchanged to the conclusion; the bound depends on `L` through `E_IR`, the basis and `K`. -/
theorem gmt20WardPartition_norm_le_of_irLogBound (P : GMT20WardTorusParameters) (L : ℝ)
    (hL : 0 < L) {K γ₀ : ℝ} (hK : 0 ≤ K) (hγ₀ : 0 < γ₀)
    (hS : ∀ N r, basisCoordNorm (grassmannEvenBasis (referenceIRDim L hL))
      (coeff r (referenceUV_formalLog (gmt20WardIRPartitionSeries P L hL N))) ≤ K * γ₀⁻¹ ^ r)
    {γ₁ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₁₀ : γ₁ < γ₀) (N : ℕ) (g : ℂ) (hg : ‖g‖ ≤ γ₁) :
    ‖∑' n, coeff n (gmt20WardPartitionSeries P L hL N) * g ^ n‖ ≤
      (∑ i, ‖referenceIRExpectation L hL (grassmannEvenBasis (referenceIRDim L hL) i)‖) *
        (basisCoordNorm (grassmannEvenBasis (referenceIRDim L hL)) 1 + 1) *
        Real.exp ((basisMulConst (grassmannEvenBasis (referenceIRDim L hL)) + 1) *
          (K * (1 - γ₁ / γ₀)⁻¹)) :=
  gmt20WardPartition_norm_le_of_irPartitionSeries P L hL (grassmannEvenBasis _)
    (referenceIRExpectation L hL) (gmt20WardIRPartitionSeries P L hL)
    (gmt20WardIRPartitionSeries_constantCoeff P L hL)
    (gmt20WardPartitionSeries_coeff_eq_irExpectation P L hL) hK hγ₀ hS hγ₁ hγ₁₀ N g hg

/-! ## (O2) on the scale-zero formal logarithm itself -/

/-- The scale-zero partition series is the formal exponential of its formal logarithm, at every
coefficient. -/
theorem gmt20WardScaleZeroPartitionSeries_coeff_eq_sum_log (P : GMT20WardTorusParameters)
    (L : ℝ) (hL : 0 < L) (N n : ℕ) :
    coeff n (gmt20WardScaleZeroPartitionSeries P L hL N) =
      ∑ j ∈ Finset.range (n + 1), ((j.factorial : ℂ)⁻¹) •
        coeff n ((referenceUV_formalLog (gmt20WardScaleZeroPartitionSeries P L hL N)) ^ j) := by
  have hZ0 : constantCoeff (gmt20WardScaleZeroPartitionSeries P L hL N) = 1 :=
    referenceUV_torusPartitionSeries_constantCoeff L hL 0 N N LinearMap.id _ _
  have h0 : constantCoeff (referenceUV_formalLog (gmt20WardScaleZeroPartitionSeries P L hL N)) = 0 :=
    constantCoeff_logOf hZ0
  rw [← coeff_exp_subst_eq_sum _ h0, ← referenceUV_formalExp, referenceUV_formalExp_formalLog hZ0]

/-- The infrared projection of the scale-zero formal logarithm, in the Ward coupling. -/
@[expose] noncomputable def gmt20WardIRLogSeries (P : GMT20WardTorusParameters) (L : ℝ)
    (hL : 0 < L) (N : ℕ) : PowerSeries (Algebra.even (referenceIRDim L hL)) :=
  rescale (algebraMap ℂ (Algebra.even (referenceIRDim L hL)) ((P.discriminant.val : ℂ)⁻¹))
    (PowerSeries.map (referenceIRProjection L hL N).toRingHom
      (referenceUV_formalLog (gmt20WardScaleZeroPartitionSeries P L hL N)))

/-- (O1) in exponential form: `[gⁿ] W_{L,N} = E_IR([gⁿ] exp S_N)` with `S_N` the projected
scale-zero formal logarithm. -/
theorem gmt20WardPartitionSeries_coeff_eq_irExp (P : GMT20WardTorusParameters) (L : ℝ)
    (hL : 0 < L) (N n : ℕ) :
    coeff n (gmt20WardPartitionSeries P L hL N) =
      referenceIRExpectation L hL (∑ j ∈ Finset.range (n + 1), ((j.factorial : ℂ)⁻¹) •
        coeff n ((gmt20WardIRLogSeries P L hL N) ^ j)) := by
  rw [gmt20WardPartitionSeries_coeff_eq_irExpectation]
  congr 1
  rw [gmt20WardIRPartitionSeries, coeff_rescale, coeff_map,
    gmt20WardScaleZeroPartitionSeries_coeff_eq_sum_log, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gmt20WardIRLogSeries, ← map_pow (rescale _), coeff_rescale, ← map_pow (PowerSeries.map _),
    coeff_map]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, mul_smul_comm]

/-- **The partition half of (U) from (O2) on the scale-zero formal logarithm** (PROVEN UNDER
FURTHER ASSUMPTIONS; a conditional helper, not a source result). The only premise `hS` bounds
the basis coordinates of the infrared projection of `[gʳ] log Z_N`, where `Z_N` is
`referenceUV_torusPartitionSeries L hL 0 N N id` of the Ward interaction (reference coupling),
by `K ρ⁻ʳ` uniformly in `N`. The Ward radius is then `Δ ρ`. -/
theorem gmt20WardPartition_norm_le_of_scaleZeroLogBound (P : GMT20WardTorusParameters) (L : ℝ)
    (hL : 0 < L) {K ρ : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ)
    (hS : ∀ N r, basisCoordNorm (grassmannEvenBasis (referenceIRDim L hL))
      (referenceIRProjection L hL N
        (coeff r (referenceUV_formalLog (gmt20WardScaleZeroPartitionSeries P L hL N)))) ≤
          K * ρ⁻¹ ^ r)
    {γ₁ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₁₀ : γ₁ < P.discriminant.val * ρ) (N : ℕ) (g : ℂ)
    (hg : ‖g‖ ≤ γ₁) :
    ‖∑' n, coeff n (gmt20WardPartitionSeries P L hL N) * g ^ n‖ ≤
      (∑ i, ‖referenceIRExpectation L hL (grassmannEvenBasis (referenceIRDim L hL) i)‖) *
        (basisCoordNorm (grassmannEvenBasis (referenceIRDim L hL)) 1 + 1) *
        Real.exp ((basisMulConst (grassmannEvenBasis (referenceIRDim L hL)) + 1) *
          (K * (1 - γ₁ / (P.discriminant.val * ρ))⁻¹)) := by
  have hΔ := P.discriminant.property
  refine gmt20WardPartition_norm_le_of_irFactorization P L hL (grassmannEvenBasis _)
    (referenceIRExpectation L hL) (gmt20WardIRLogSeries P L hL)
    (gmt20WardPartitionSeries_coeff_eq_irExp P L hL) hK (mul_pos hΔ hρ) (fun N r => ?_)
    hγ₁ hγ₁₀ N g hg
  rw [gmt20WardIRLogSeries, coeff_rescale, coeff_map, ← map_pow, ← Algebra.smul_def,
    basisCoordNorm_smul]
  have hn : ‖((P.discriminant.val : ℂ)⁻¹) ^ r‖ = (P.discriminant.val⁻¹) ^ r := by
    rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hΔ.le]
  rw [hn]
  calc (P.discriminant.val⁻¹) ^ r * basisCoordNorm (grassmannEvenBasis (referenceIRDim L hL))
          ((referenceIRProjection L hL N).toRingHom
            (coeff r (referenceUV_formalLog (gmt20WardScaleZeroPartitionSeries P L hL N)))) ≤
        (P.discriminant.val⁻¹) ^ r * (K * ρ⁻¹ ^ r) :=
        mul_le_mul_of_nonneg_left (hS N r) (by positivity)
    _ = K * (P.discriminant.val * ρ)⁻¹ ^ r := by rw [mul_inv, mul_pow]; ring

/-! ## (O2) as a bound on monomial coordinates -/

theorem parityMap_parityMap (d : ℕ) (y : Algebra d) :
    parityMap (GeneratorSpace d) (parityMap (GeneratorSpace d) y) = y := by
  have h : (parityMap (GeneratorSpace d)).comp (parityMap (GeneratorSpace d)) =
      AlgHom.id ℂ (Algebra d) := by
    simp only [parityMap, ExteriorAlgebra.map_comp_map, LinearMap.neg_comp, LinearMap.comp_neg,
      LinearMap.id_comp, neg_neg, ExteriorAlgebra.map_id]
  exact congrArg (fun F : Algebra d →ₐ[ℂ] Algebra d => F y) h

/-- The even part `(y + parity y)/2` of a monomial, as an element of the even subalgebra. -/
@[expose] noncomputable def grassmannEvenMonomial (d : ℕ) (U : Finset (Fin (2 * d))) :
    Algebra.even d :=
  ⟨(1/2 : ℂ) • (monomialBasis d U + parityMap (GeneratorSpace d) (monomialBasis d U)), by
    change GrassmannEven _
    rw [grassmannEven_iff_parityMap, map_smul, map_add, parityMap_parityMap, add_comm]⟩

/-- On the even subalgebra the basis coordinate norm is dominated by the monomial coordinates,
with a constant depending only on `d`. -/
theorem basisCoordNorm_grassmannEvenBasis_le (d : ℕ) (x : Algebra.even d) :
    basisCoordNorm (grassmannEvenBasis d) x ≤
      (∑ V, basisCoordNorm (grassmannEvenBasis d) (grassmannEvenMonomial d V)) *
        ∑ U, ‖(monomialBasis d).repr (x : Algebra d) U‖ := by
  have hx : x = ∑ U, (monomialBasis d).repr (x : Algebra d) U • grassmannEvenMonomial d U := by
    apply Subtype.ext
    have hpar : parityMap (GeneratorSpace d) (x : Algebra d) = x :=
      (grassmannEven_iff_parityMap _).mp x.property
    have hsum := (monomialBasis d).sum_repr (x : Algebra d)
    simp only [grassmannEvenMonomial, AddSubmonoidClass.coe_finset_sum, SetLike.val_smul]
    calc (x : Algebra d) = (1/2 : ℂ) • ((x : Algebra d) + parityMap (GeneratorSpace d) x) := by
          rw [hpar, ← two_smul ℂ (x : Algebra d), smul_smul]; norm_num
      _ = _ := by
          conv_lhs => rw [← hsum]
          rw [map_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
          refine Finset.sum_congr rfl fun U _ => ?_
          rw [map_smul, ← smul_add, smul_comm]
  conv_lhs => rw [hx]
  refine (basisCoordNorm_sum_le _ _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun U _ => ?_
  rw [basisCoordNorm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun V => basisCoordNorm (grassmannEvenBasis d)
      (grassmannEvenMonomial d V)) (fun V _ => basisCoordNorm_nonneg _ _) (Finset.mem_univ U))
    (norm_nonneg _)

/-- **The partition half of (U) at fixed `L` from monomial bounds on the projected scale-zero
logarithm** (PROVEN UNDER FURTHER ASSUMPTIONS; a conditional helper, not a source result).
The premise bounds every monomial coordinate of `π_N([gʳ] log Z_N)` by `K ρ⁻ʳ` uniformly in
`N`; the conclusion holds on every disc of radius `γ₁ < Δ ρ` with a bound independent of `N`. -/
theorem gmt20WardPartition_bounded_of_scaleZeroLogCoordBound (P : GMT20WardTorusParameters)
    (L : ℝ) (hL : 0 < L) {K ρ : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ)
    (hS : ∀ N r U, ‖(monomialBasis (referenceIRDim L hL)).repr
      ((referenceIRProjection L hL N (coeff r (referenceUV_formalLog
        (gmt20WardScaleZeroPartitionSeries P L hL N))) : Algebra.even _) : Algebra _) U‖ ≤
          K * ρ⁻¹ ^ r)
    {γ₁ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₁₀ : γ₁ < P.discriminant.val * ρ) :
    ∃ B : ℝ, ∀ (N : ℕ) (g : ℂ), ‖g‖ ≤ γ₁ →
      ‖∑' n, coeff n (gmt20WardPartitionSeries P L hL N) * g ^ n‖ ≤ B := by
  set d := referenceIRDim L hL
  set C := ∑ V, basisCoordNorm (grassmannEvenBasis d) (grassmannEvenMonomial d V) with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun V _ => basisCoordNorm_nonneg _ _
  set m : ℝ := (Fintype.card (Finset (Fin (2 * d))) : ℝ)
  have hK' : 0 ≤ C * (m * K) := by positivity
  refine ⟨_, fun N g hg => gmt20WardPartition_norm_le_of_scaleZeroLogBound P L hL hK' hρ
    (fun N r => ?_) hγ₁ hγ₁₀ N g hg⟩
  refine (basisCoordNorm_grassmannEvenBasis_le d _).trans ?_
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC0
  calc _ ≤ ∑ _U : Finset (Fin (2 * d)), K * ρ⁻¹ ^ r := Finset.sum_le_sum fun U _ => hS N r U
    _ = m * (K * ρ⁻¹ ^ r) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end TiltedIsing.Impl.RG

/-!
## Statements

### `gmt20WardPartitionSeries_coeff_eq_irExpectation` (PROVEN; route-X internal, not a source
statement)

- Role: obligation (O1) of the partition half of (U).
- Statement: `∀ P L (hL: 0 < L) N n, [gⁿ] W_{L,N} = E_IR([gⁿ] Z^IR_N)`, with `E_IR`
 (`referenceIRExpectation L hL`) on the even algebra of the infrared modes
 (`ReferenceIRMode L hL`: chirality and momentum with nonzero scale-zero cutoff), independent of
 `N`; `Z^IR_N` the infrared projection of `referenceUV_torusPartitionSeries L hL 0 N N id`
 of the Ward interaction, rescaled `g ↦ g/Δ`.
- Premises: none beyond the model's (`P`, `0 < L`). The infrared endpoint is
 `referenceDensityTorusIRScaleIndex L - 1` (all cutoffs vanish there).
- Square shape: the infrared mode set is the square torus' set; the projection lemma
 `gaussianCovarianceFunctional_eq_comp_partialGeneratorMap` is shape-free.

### `gmt20WardPartition_bounded_of_scaleZeroLogCoordBound` (PROVEN UNDER FURTHER ASSUMPTIONS;
conditional helper)

- Quantifiers: `P, L, hL` fixed; `K, ρ` may depend on `L` but not on `N`; then for every
 `γ₁ < Δ ρ` there is `B` with `‖W_{L,N}(g)‖ ≤ B` for all `N` and `‖g‖ ≤ γ₁`.
- Premise (NOT discharged; this is (O2)): every monomial coordinate of
 `π_N([gʳ] log Z_N)` is at most `K ρ⁻ʳ`, uniformly in `N`, where `Z_N` is the scale-zero
 series (reference coupling). Here, `ρ` must not depend on `L`.
-/
