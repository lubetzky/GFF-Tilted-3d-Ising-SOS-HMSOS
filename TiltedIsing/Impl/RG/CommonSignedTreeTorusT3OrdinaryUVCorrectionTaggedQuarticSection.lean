-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldPullback
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFiniteMoment
import TiltedIsing.Impl.Dimers.PatternAlgebraNormalized
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.Instances.Matrix

/-! # Tagged quartic coordinates of the finite UV section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann
open scoped FirstSourceGaussianBanach Topology

/-- The three unabsorbed Gaussian stages, with the compensator left as
a separate exponential on the intermediary section. -/
@[expose] noncomputable def physicalT3UnabsorbedSectionMoment {n m d : ℕ}
    (fast : Matrix (Fin n) (Fin n) ℂ) (C J : Matrix (Fin m) (Fin m) ℂ)
    (b w : Fin n → Fin m → ℂ) (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (X : Algebra n) : Algebra d :=
  finiteVolumeShellMoment 0 LinearMap.id emit
    (finiteVolumeShellMoment C LinearMap.id LinearMap.id
      (finiteVolumeShellMoment fast LinearMap.id (firstStepGaussianLinearGeneratorMap b w) X *
        bilinearExp m J))

/-- The same section in the absorbed coordinates. The original fast
covariance is augmented by the lifted correction, and the emission
maps include both colour reciprocals. -/
@[expose] noncomputable def physicalT3AbsorbedSectionMoment {n m d : ℕ}
    (fast : Matrix (Fin n) (Fin n) ℂ) (C J : Matrix (Fin m) (Fin m) ℂ)
    (b w : Fin n → Fin m → ℂ) (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (X : Algebra n) : Algebra d :=
  let A := 1 + J.transpose * C
  let B := 1 + C * J.transpose
  let K := C * A⁻¹
  let R := firstStepGaussianLinearGeneratorMap
    (B⁻¹ : Matrix (Fin m) (Fin m) ℂ) (A.transpose⁻¹ : Matrix (Fin m) (Fin m) ℂ)
  let site := fast + Matrix.of (fun i j => ∑ u, ∑ v, b i u * K u v * w j v)
  finiteVolumeShellMoment site LinearMap.id ((emit.comp R).comp
    (firstStepGaussianLinearGeneratorMap b w)) X

/-- Exterior-coordinate readout of the connected interaction, normalized
by the augmentation of the same finite moment. -/
@[expose] noncomputable def physicalT3SectionConnectedCoord {d : ℕ}
    (I : Finset (Fin (2*d))) (Y : Algebra d) : ℂ :=
  (monomialBasis d).coord I
    (finiteVolumeConnectedInteraction ((grassmannScalarPart d Y)⁻¹ • Y))

private theorem sectionMoment_eq_residual_mul {n m d : ℕ}
    (fast : Matrix (Fin n) (Fin n) ℂ) (C J : Matrix (Fin m) (Fin m) ℂ)
    (b w : Fin n → Fin m → ℂ) (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (X : Algebra n) (hA : (1 + J.transpose * C).det ≠ 0) :
    let A := 1 + J.transpose * C
    let Q := J - J * (C * A⁻¹).transpose * J
    physicalT3UnabsorbedSectionMoment fast C J b w emit X =
      A.det • (IsNilpotent.exp (ExteriorAlgebra.map emit (bilinearForm m Q)) *
        physicalT3AbsorbedSectionMoment fast C J b w emit X) := by
  intro A Q
  have h := vacuumPlanarSpatial_compensatedFieldMoment_eq_pulledBack fast C 0 J b w emit X
    (by simpa only [add_zero] using hA)
  simp only [add_zero] at h
  change physicalT3UnabsorbedSectionMoment fast C J b w emit X =
    A.det • (ExteriorAlgebra.map emit (bilinearExp m Q) *
      physicalT3AbsorbedSectionMoment fast C J b w emit X) at h
  rw [Dimers.bipartiteBilinearExp_eq_nilpotent_exp,
    IsNilpotent.map_exp ⟨_, bilinearForm_pow_eq_zero Q⟩] at h
  exact h

/-- The normalized quartic equality on the full finite section. The
input is arbitrary even, so products of ordinary primitives remain
inside both moments. -/
theorem physicalT3_quarticSection_eq_of_even {n m d : ℕ}
    (fast : Matrix (Fin n) (Fin n) ℂ) (C J : Matrix (Fin m) (Fin m) ℂ)
    (b w : Fin n → Fin m → ℂ) (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (X : Algebra n) (hX : GrassmannEven X) (hA : (1 + J.transpose * C).det ≠ 0)
    (hZ : grassmannScalarPart d (physicalT3AbsorbedSectionMoment fast C J b w emit X) ≠ 0)
    (I : Finset (Fin (2*d))) (hI : I.card = 4) :
    physicalT3SectionConnectedCoord I (physicalT3UnabsorbedSectionMoment fast C J b w emit X) =
      physicalT3SectionConnectedCoord I (physicalT3AbsorbedSectionMoment fast C J b w emit X) := by
  let A := 1 + J.transpose * C
  let Q := J - J * (C * A⁻¹).transpose * J
  let Qe := ExteriorAlgebra.map emit (bilinearForm m Q)
  let Z := physicalT3AbsorbedSectionMoment fast C J b w emit X
  have hQ : IsNilpotent (bilinearForm m Q) := ⟨_, bilinearForm_pow_eq_zero Q⟩
  have hEvenZ : GrassmannEven Z := shellMoment_even _ _ _ hX
  have hp (i j : Fin m) : (monomialBasis d).coord I (ExteriorAlgebra.map emit (pair i j)) = 0 := by
    have hpair : ExteriorAlgebra.ιMulti ℂ 2 ![blackVector i, whiteVector j] = pair i j := by
      simp only [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]
      rfl
    rw [← hpair, ExteriorAlgebra.map_apply_ιMulti]
    exact Reference.coord_ιMulti_eq_zero_of_card_ne _ (by omega)
  have hz : (monomialBasis d).coord I Qe = 0 := by
    simp [Qe, bilinearForm, map_sum, hp]
  unfold physicalT3SectionConnectedCoord
  rw [sectionMoment_eq_residual_mul fast C J b w emit X hA,
    vacuumPlanarSpatial_connectedInteraction_scaled_residual Qe Z A.det hA
      (hQ.map _) (map_even emit (bilinearForm_even Q)) hEvenZ hZ, map_add, hz, zero_add]

/-- The plane correction acts on the connected fast output plus the
quadratic compensator. The fast vacuum is a single scalar factor,
including when the input contains products of ordinary primitives. -/
theorem physicalT3_unabsorbedSectionMoment_eq_centeredFast_of_augmentation
    {n m d : ℕ} (fast : Matrix (Fin n) (Fin n) ℂ) (C J : Matrix (Fin m) (Fin m) ℂ)
    (b w : Fin n → Fin m → ℂ) (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (X : Algebra n) (hX : GrassmannEven X) :
    let P := finiteVolumeShellMoment fast LinearMap.id (firstStepGaussianLinearGeneratorMap b w) X
    let a := grassmannScalarPart m P
    let U := finiteVolumeConnectedInteraction (a⁻¹ • P) + bilinearForm m J
    a ≠ 0 →
      physicalT3UnabsorbedSectionMoment fast C J b w emit X =
        a • finiteVolumeShellMoment 0 LinearMap.id emit
          (finiteVolumeShellMoment C LinearMap.id LinearMap.id (IsNilpotent.exp U)) := by
  intro P a U ha
  let L := finiteVolumeConnectedInteraction (a⁻¹ • P)
  let Q := bilinearForm m J
  have he : GrassmannEven P := shellMoment_even _ _ _ hX
  have hunit : grassmannScalarPart m (a⁻¹ • P) = 1 := by
    rw [map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ ha
  obtain ⟨hn, hEq⟩ := finiteVolume_exp_connectedInteraction (a⁻¹ • P) (he.smul a⁻¹) hunit
  change IsNilpotent L at hn
  have hP : P = a • IsNilpotent.exp L := by
    change IsNilpotent.exp L = a⁻¹ • P at hEq
    rw [hEq, smul_smul, mul_inv_cancel₀ ha, one_smul]
  have hQ : IsNilpotent Q := ⟨_, bilinearForm_pow_eq_zero J⟩
  have hcomm : Commute L Q := (bilinearForm_commute J L).symm
  have hproduct : P * bilinearExp m J = a • IsNilpotent.exp U := by
    rw [hP, Dimers.bipartiteBilinearExp_eq_nilpotent_exp, smul_mul_assoc,
      ← IsNilpotent.exp_add_of_commute hcomm hn hQ]
  change vacuumPlanarSpatial_shellMomentLinear 0 LinearMap.id emit
    (vacuumPlanarSpatial_shellMomentLinear C LinearMap.id LinearMap.id (P * bilinearExp m J)) = _
  rw [hproduct, map_smul, map_smul]
  rfl

/-- At a tagged lower input based at the unit, the absorbed vacuum
guard holds on a neighborhood of zero. All tags can vary at once. -/
theorem physicalT3_absorbedSection_augmentation_ne_zero_near_of_based
    {ι : Type*} [Fintype ι] {n m d : ℕ}
    (fast : Matrix (Fin n) (Fin n) ℂ) (C J : Matrix (Fin m) (Fin m) ℂ)
    (b w : Fin n → Fin m → ℂ) (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (X : (Option ι → ℂ) → Algebra n) (hX : ContinuousAt X 0) (hX₀ : X 0 = 1) :
    ∀ᶠ t in 𝓝 (0 : Option ι → ℂ),
      grassmannScalarPart d (physicalT3AbsorbedSectionMoment fast C (t none • J) b w emit (X t))
        ≠ 0 := by
  letI sectionMomentTopologicalRing (r : ℕ) : IsTopologicalRing (Algebra r) :=
    @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra r) inferInstance
  letI sectionMomentContinuousSMul (r : ℕ) : ContinuousSMul ℂ (Algebra r) :=
    (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra r).norm_smul_le).continuousSMul
  let E₀ := vacuumPlanarSpatial_shellMomentLinear fast LinearMap.id
    (firstStepGaussianLinearGeneratorMap b w)
  let E₁ := vacuumPlanarSpatial_shellMomentLinear C LinearMap.id LinearMap.id
  let E₂ := vacuumPlanarSpatial_shellMomentLinear 0 LinearMap.id emit
  let aug := (grassmannScalarPart d).toContinuousLinearMap
  let M (t : Option ι → ℂ) := E₂ (E₁ (E₀ (X t) * bilinearExp m (t none • J)))
  have hForm (t : Option ι → ℂ) : bilinearForm m (t none • J) = t none • bilinearForm m J := by
    simp [bilinearForm, Finset.smul_sum, smul_smul, smul_eq_mul]
  have hExp : ContinuousAt (fun t : Option ι → ℂ => bilinearExp m (t none • J)) 0 := by
    simp only [bilinearExp, hForm, finiteExp]
    apply Continuous.continuousAt
    exact continuous_finsetSum _ fun k _ =>
      (((continuous_apply none).smul continuous_const).pow k).const_smul ((k.factorial : ℂ)⁻¹)
  have hM : ContinuousAt (fun t => aug (M t)) 0 :=
    aug.continuous.continuousAt.comp (E₂.continuous.continuousAt.comp
      (E₁.continuous.continuousAt.comp ((E₀.continuous.continuousAt.comp hX).mul hExp)))
  have hJ₀ : bilinearExp m ((0 : ℂ) • J) = 1 := by
    rw [Dimers.bipartiteBilinearExp_eq_nilpotent_exp, zero_smul]
    simp [bilinearForm]
  have hM₀ : aug (M 0) ≠ 0 := by
    simp only [M, Pi.zero_apply, hX₀, hJ₀, mul_one, E₀, E₁, E₂,
      vacuumPlanarSpatial_shellMomentLinear_one, aug, LinearMap.coe_toContinuousLinearMap',
      referenceUV_scalarPart_one]
    exact one_ne_zero
  have hDet : Continuous (fun t : Option ι → ℂ =>
      (1 + (t none • J).transpose * C).det) := by
    apply Continuous.matrix_det
    fun_prop
  have hDetNear : ∀ᶠ t in 𝓝 (0 : Option ι → ℂ), (1 + (t none • J).transpose * C).det ≠ 0 :=
    hDet.continuousAt.eventually_ne (by simp)
  filter_upwards [hM.eventually_ne hM₀, hDetNear] with t ht hDett
  intro hz
  apply ht
  change grassmannScalarPart d (physicalT3UnabsorbedSectionMoment fast C (t none • J) b w emit (X t)) = 0
  let Z := physicalT3AbsorbedSectionMoment fast C (t none • J) b w emit (X t)
  let A := 1 + (t none • J).transpose * C
  let Q := t none • J - (t none • J) * (C * A⁻¹).transpose * (t none • J)
  let rest := IsNilpotent.exp (ExteriorAlgebra.map emit (bilinearForm m Q))
  have h : physicalT3UnabsorbedSectionMoment fast C (t none • J) b w emit (X t) =
      A.det • (rest * Z) :=
    sectionMoment_eq_residual_mul fast C (t none • J) b w emit (X t) hDett
  rw [h, grassmannScalarPart_eq_augmentation]
  let ε : Algebra d →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  change ε (A.det • (rest * Z)) = 0
  have hz' : ε Z = 0 := by
    change grassmannScalarPart d Z = 0 at hz
    rwa [grassmannScalarPart_eq_augmentation] at hz
  rw [map_smul, map_mul, hz', mul_zero, smul_zero]

/-- Ordinary tags use the coordinates `some i`; the compensator uses
`none`. This is the ordinary monomial coefficient convention, with a
factorial for each tag's own multiplicity. The input may contain any
number of ordinary tags and products of the corresponding primitives. -/
theorem physicalT3_taggedQuarticSection_coeff_eq_of_germ
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n m d : ℕ}
    (fast : Matrix (Fin n) (Fin n) ℂ) (C J : Matrix (Fin m) (Fin m) ℂ)
    (b w : Fin n → Fin m → ℂ) (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (X : (Option ι → ℂ) → Algebra n) (I : Finset (Fin (2*d))) (hI : I.card = 4)
    (hex : ∀ᶠ t in 𝓝 (0 : Option ι → ℂ), GrassmannEven (X t))
    (hZ : ∀ᶠ t in 𝓝 (0 : Option ι → ℂ),
      grassmannScalarPart d (physicalT3AbsorbedSectionMoment fast C (t none • J) b w emit (X t))
        ≠ 0)
    {k : ℕ} (tags : Fin k → Option ι) :
    let M t := physicalT3SectionConnectedCoord I
      (physicalT3UnabsorbedSectionMoment fast C (t none • J) b w emit (X t))
    let Z t := physicalT3SectionConnectedCoord I
      (physicalT3AbsorbedSectionMoment fast C (t none • J) b w emit (X t))
    let factorial : ℂ := ∏ tag : Option ι, (((Finset.univ.filter (fun j => tags j = tag)).card.factorial : ℕ) : ℂ)
    factorial⁻¹ * iteratedFDeriv ℂ k M 0 (fun j => Pi.single (tags j) 1) =
      factorial⁻¹ * iteratedFDeriv ℂ k Z 0 (fun j => Pi.single (tags j) 1) := by
  intro M Z factorial
  have hDet : Continuous (fun t : Option ι → ℂ =>
      (1 + (t none • J).transpose * C).det) := by
    apply Continuous.matrix_det
    fun_prop
  have hA : ∀ᶠ t in 𝓝 (0 : Option ι → ℂ), (1 + (t none • J).transpose * C).det ≠ 0 :=
    hDet.continuousAt.eventually_ne (by simp)
  have h : M =ᶠ[𝓝 0] Z := by
    filter_upwards [hex, hA, hZ] with t ht hAt hZt
    exact physicalT3_quarticSection_eq_of_even fast C (t none • J) b w emit (X t) ht hAt hZt I hI
  rw [(h.iteratedFDeriv ℂ k).eq_of_nhds]

end TiltedIsing.Impl.RG.Packet3

