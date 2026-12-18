-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AnnularCanonicalProjection
public import TiltedIsing.Impl.RG.ReferenceUVGaussianProbeNaturality

/-! # Removing the upper-cutoff activity mask from spatial vertices -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The active-mode filter applied to both colours of a canonical
Fourier vertex. The cutoff value itself remains in the covariance. -/
@[expose] noncomputable def packet7C3FourierMask {n : ℕ} (keep : Fin n → Prop) [DecidablePred keep] :
    GeneratorSpace n →ₗ[ℂ] GeneratorSpace n :=
  firstStepGaussianLinearGeneratorMap
    (fun i j => if keep i then if i = j then 1 else 0 else 0)
    (fun i j => if keep i then if i = j then 1 else 0 else 0)

/-- Applying a mode mask to the bare vertices preserves the full labelled
cumulant when the Gaussian has zero rows and columns on the omitted
modes. Only the external projection needs to retain the mask. -/
theorem packet7C3_cumulant_map_fourierMask {n d : ℕ} {I : Type*}
    [Fintype I] [LinearOrder I]
    (C : Matrix (Fin n) (Fin n) ℂ) (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (keep : Fin n → Prop) [DecidablePred keep]
    (hrow : ∀ i j, ¬ keep i → C i j = 0) (hcol : ∀ i j, ¬ keep j → C i j = 0)
    (X : I → Algebra n) :
    gaussianCovarianceJointCumulant C
      (fun i => referenceUV_externalSubstitution P (ExteriorAlgebra.map (packet7C3FourierMask keep) (X i))) =
      gaussianCovarianceJointCumulant C
        (fun i => referenceUV_externalSubstitution (P.comp (packet7C3FourierMask keep)) (X i)) := by
  classical
  let B (i j : Fin n) : ℂ := if keep i then if i = j then 1 else 0 else 0
  let F := firstStepGaussianLinearGeneratorMap B B
  have hmap (x : Algebra n) :
      referenceUV_externalSubstitution P (ExteriorAlgebra.map F x) =
        ExteriorAlgebra.map (F.prodMap (LinearMap.id : GeneratorSpace d →ₗ[ℂ] _))
          (referenceUV_externalSubstitution (P.comp F) x) := by
    simp only [referenceUV_externalSubstitution, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    congr 2
    apply LinearMap.ext
    intro y
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.inl_apply, LinearMap.inr_apply,
      Prod.mk_add_mk, add_zero, zero_add, LinearMap.prodMap_apply, LinearMap.id_apply]
  have hC : (Matrix.of (fun i j => ∑ a, ∑ b, B i a * C a b * B j b)) = C := by
    ext i j
    by_cases hi : keep i
    · by_cases hj : keep j
      · simp only [Matrix.of_apply, B, hi, hj, ite_true, ite_mul, mul_ite, zero_mul, mul_zero,
          one_mul, mul_one, Finset.sum_ite_eq, Finset.mem_univ]
      · simp [B, hj, hcol i j hj]
    · simp [B, hi, hrow i j hi]
  change gaussianCovarianceJointCumulant C
    (fun i => referenceUV_externalSubstitution P (ExteriorAlgebra.map F (X i))) = _
  simp_rw [hmap]
  exact (referenceUV_covarianceCumulant_linear C B B (fun i => referenceUV_externalSubstitution (P.comp F) (X i))).trans
    (congrArg (fun A => gaussianCovarianceJointCumulant A (fun i => referenceUV_externalSubstitution (P.comp F) (X i))) hC)

/-- Above the first upper cutoff, an inactive top mode is also absent
from the lower radius-two cutoff. -/
theorem packet7C3_scaleZeroCutoff_zero_of_topCutoff_zero (L : ℝ)
    (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M) (p : ℤ × ℤ)
    (h : nativeUVC3TopCutoff L top M p = 0) :
    nativeUVC3ScaleCutoff L 0 p = 0 := by
  let r := momentumNorm (referenceDensityShellMomentum L p)
  have hr : 0 ≤ r := momentumNorm_nonneg _
  have hp : (2 : ℝ) ≤ 2 ^ M := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hM
  have hr' : 2 ≤ r := by
    by_contra! hsmall
    have hmul : ((2 : ℝ)^M)⁻¹ * r ≤ 1 := by
      exact (inv_mul_le_iff₀ (by positivity)).mpr (by simpa using hsmall.le.trans hp)
    have htop : (top : ℝ) * (((2 : ℝ)^M)⁻¹ * r) ≤ 1 := by
      exact (mul_le_of_le_one_left (mul_nonneg (by positivity) hr) top.property.2).trans hmul
    have hone : nativeUVC3TopCutoff L top M p = 1 := by
      unfold nativeUVC3TopCutoff
      rw [zpow_neg, zpow_natCast, mul_assoc]
      exact GMT17Native.chartProfile.eq_one _ htop
    rw [hone] at h
    exact one_ne_zero h
  unfold nativeUVC3ScaleCutoff
  simp only [neg_zero, zpow_zero, one_mul]
  exact GMT17Native.chartProfile.eq_zero _ hr'

private theorem topBand_vanishesRow (L : ℝ) (hL : 0 < L)
    (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (i j : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1))))
    (hi : nativeUVC3TopCutoff L top M (referenceDensityTorusDecode L hL (M+1) i).2.val = 0) :
    nativeUVC3TopBandCovariance L hL top 0 M i j = 0 := by
  by_cases h : i = j
  · subst j
    have h₀ := packet7C3_scaleZeroCutoff_zero_of_topCutoff_zero L top M hM _ hi
    simp only [nativeUVC3TopBandCovariance, Matrix.diagonal_apply_eq,
      nativeUVC3TopBandMultiplier, hi, h₀, sub_self, Complex.ofReal_zero, zero_div, mul_zero]
  · exact Matrix.diagonal_apply_ne _ h

private theorem topBand_vanishesCol (L : ℝ) (hL : 0 < L)
    (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (i j : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1))))
    (hj : nativeUVC3TopCutoff L top M (referenceDensityTorusDecode L hL (M+1) j).2.val = 0) :
    nativeUVC3TopBandCovariance L hL top 0 M i j = 0 := by
  by_cases h : i = j
  · subst j
    exact topBand_vanishesRow L hL top M hM i i hj
  · exact Matrix.diagonal_apply_ne _ h

/-- An unmasked C.3 vertex gives the same labelled cumulants when
the mask is applied to the external projection. -/
theorem packet7C3_topCumulant_map_fourierMask {d : ℕ} {I : Type*}
    [Fintype I] [LinearOrder I] (L : ℝ) (hL : 0 < L)
    (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1))) →ₗ[ℂ]
      GeneratorSpace d) (X : I → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1)))) :
    let keep i := nativeUVC3TopCutoff L top M (referenceDensityTorusDecode L hL (M+1) i).2.val ≠ 0
    let C := -nativeUVC3TopBandCovariance L hL top 0 M
    gaussianCovarianceJointCumulant C
      (fun i => referenceUV_externalSubstitution P (ExteriorAlgebra.map (packet7C3FourierMask keep) (X i))) =
      gaussianCovarianceJointCumulant C
        (fun i => referenceUV_externalSubstitution (P.comp (packet7C3FourierMask keep)) (X i)) := by
  intro keep C
  apply packet7C3_cumulant_map_fourierMask C P keep _ _ X
  · intro i j hi
    rw [show C i j = -(nativeUVC3TopBandCovariance L hL top 0 M i j) from rfl,
      topBand_vanishesRow L hL top M hM i j (not_ne_iff.mp hi), neg_zero]
  · intro i j hj
    rw [show C i j = -(nativeUVC3TopBandCovariance L hL top 0 M i j) from rfl,
      topBand_vanishesCol L hL top M hM i j (not_ne_iff.mp hj), neg_zero]

end TiltedIsing.Impl.Reference
