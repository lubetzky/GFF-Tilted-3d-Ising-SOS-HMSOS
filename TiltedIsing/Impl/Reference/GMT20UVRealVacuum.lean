-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT20UVPrintedComparison
import TiltedIsing.Impl.Reference.GMT20UVVacuumMoments
import TiltedIsing.Impl.Reference.GMT20UVVacuumGuard
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import Mathlib.Tactic

/-! # Real-coupling nonvanishing of the finite GMT20 vacuum

Vacuum nonvanishing uses the same signed Fourier-generator covariance and
the width Gaussian of the finite density block. It is independent of the
size of the antiperiodic torus.
-/

public section

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann Filter
open scoped Topology

private theorem augmentation_map {W W' : Type*} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup W'] [Module ℂ W'] (f : W →ₗ[ℂ] W') :
    ExteriorAlgebra.algebraMapInv.comp (ExteriorAlgebra.map f) =
      (ExteriorAlgebra.algebraMapInv : ExteriorAlgebra ℂ W →ₐ[ℂ] ℂ) := by
  apply ExteriorAlgebra.hom_ext
  ext x
  simp [ExteriorAlgebra.algebraMapInv]

private theorem scalarPart_restrictModes (b c L : ℝ) (A : Alg (irDim b L)) :
    scalarPart (gmt20NativeRestrictModes b c L A) = scalarPart A := by
  simp only [gmt20NativeRestrictModes, scalarPart_apply, ← AlgHom.comp_apply, augmentation_map]

private theorem augmentation_externalCovariance {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (X : GaussianExternalAlgebra n d) :
    ExteriorAlgebra.algebraMapInv (externalCovarianceFunctional C X) =
      gaussianCovarianceFunctional C
        (ExteriorAlgebra.map (LinearMap.fst ℂ (GeneratorSpace n) (GeneratorSpace d)) X) := by
  let A : Algebra d →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  let F := ExteriorAlgebra.map (LinearMap.fst ℂ (GeneratorSpace n) (GeneratorSpace d))
  let iL := ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d))
  let iR := ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d))
  have h_inl : F.comp iL = AlgHom.id ℂ (Algebra n) := by
    apply ExteriorAlgebra.hom_ext
    ext x
    simp [F, iL]
  have h_inr : F.comp iR = (Algebra.ofId ℂ (Algebra n)).comp A := by
    apply ExteriorAlgebra.hom_ext
    ext x
    simp [F, iR, A, ExteriorAlgebra.algebraMapInv]
  have h : A.toLinearMap.comp (externalCovarianceFunctional C) =
      (gaussianCovarianceFunctional C).comp F.toLinearMap := by
    apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span n d)
    rintro _ ⟨r, s, t, b, w, p, _, _, rfl⟩
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, externalCovarianceFunctional_word,
      map_smul]
    let W := gaussianColourWord b w
    let H := ExteriorAlgebra.ιMulti ℂ t p
    change gaussianCovarianceFunctional C W • A H =
      gaussianCovarianceFunctional C (F (iL W * iR H))
    rw [map_mul, ← AlgHom.comp_apply F iL, ← AlgHom.comp_apply F iR, h_inl, h_inr]
    simp only [AlgHom.id_apply, AlgHom.comp_apply, Algebra.ofId_apply]
    rw [← Algebra.commutes (A H) W, ← Algebra.smul_def, map_smul,
      smul_eq_mul, smul_eq_mul, mul_comm]
  exact LinearMap.congr_fun h X

private theorem partialWick_vacuum_moment {m : ℕ} (C : Fin m → ℂ)
    (V : Alg m) (r : ℕ) :
    scalarPart (partialWick C ((substitute V)^r)) =
      gaussianCovarianceFunctional (Matrix.diagonal C) ((gmt20NativeUVBareColourMap m V)^r) := by
  have hsplit :
      ExteriorAlgebra.map (LinearMap.fst ℂ (GeneratorSpace m) (GeneratorSpace m))
        (splitAlg (substitute V)) = gmt20NativeUVBareColourMap m V := by
    simp only [splitAlg, substitute, gmt20NativeUVBareColourMap, ← AlgHom.comp_apply,
      ExteriorAlgebra.map_comp_map]
    rfl
  rw [partialWick_eq_external, LinearMap.comp_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, scalarPart_phiEmbed,
    augmentation_externalCovariance, map_pow, map_pow, hsplit]

private theorem signedField_vacuumPullback {m n : ℕ} (e : Fin m → Fin n)
    (a : ℂ) (D : Matrix (Fin n) (Fin n) ℂ) (Y : Algebra m) :
    let B := fun i j => if e i = j then -a else 0
    let W := fun i j => if e i = j then a else 0
    gaussianCovarianceFunctional (-D)
      (ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap B W) Y) =
        gaussianCovarianceFunctional ((a * a) • D.submatrix e e) Y := by
  classical
  intro B W
  have hmatrix : (Matrix.of fun i j => ∑ p, ∑ q, B i p * (-D) p q * W j q) =
      (a * a) • D.submatrix e e := by
    ext i j
    simp only [B, W, Matrix.of_apply, Matrix.neg_apply, ite_mul, mul_ite, zero_mul,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.smul_apply,
      Matrix.submatrix_apply, smul_eq_mul]
    ring
  have hh := firstStepGaussianLinearFunctional_naturality (-D) B W
  rw [hmatrix] at hh
  exact LinearMap.congr_fun hh Y

private theorem signedNativeGaussian_eq
    (α₁ α₂ β₁ β₂ Z : ℝ) (hΔ : 0 < α₁ * β₂ - α₂ * β₁) (hZ : 0 < Z)
    (L : ℝ) (hL : 0 < L) (N : ℕ) (Y : Algebra (irDim (gmt20NativeUVRadius N) L)) :
    let P := gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ
    let C := gmt20NativeUVCovariance P gmt20ProjectNativeUVProfile 2 L N
    gaussianCovarianceFunctional (-referenceUV_bandCovariance L hL 0 N N)
      (ExteriorAlgebra.map (gmt20NativeUVSignedFieldMap P L hL N) Y) =
        gaussianCovarianceFunctional (Matrix.diagonal C) Y := by
  classical
  intro P C
  let a := ((Real.sqrt P.sqrtDisc : ℝ) : ℂ)⁻¹
  have ha : a * a = (P.sqrtDisc : ℂ)⁻¹ := by
    dsimp only [a]
    rw [← mul_inv, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt P.sqrtDisc_pos.le]
  rw [gmt20NativeUVSignedFieldMap, signedField_vacuumPullback]
  change gaussianCovarianceFunctional ((a * a) • _) Y = _
  rw [ha]
  congr 1
  exact congrArg gaussianCovarianceFunctional
    (gmt20NativeUVCovariance_project_eq_band_submatrix α₁ α₂ β₁ β₂ Z
      hΔ hZ L hL N).symm

private theorem nativeUV_signedVacuumMoment
    (α₁ α₂ β₁ β₂ Z : ℝ) (hΔ : 0 < α₁ * β₂ - α₂ * β₁) (hZ : 0 < Z)
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ) (hL : 0 < L) (N r : ℕ) :
    let P := gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ
    let C := gmt20NativeUVCovariance P gmt20ProjectNativeUVProfile 2 L N
    let V := gmt20NativeUVVertex P gmt20ProjectNativeUVProfile v g L N
    scalarPart (partialWick C ((substitute V)^r)) =
      gaussianCovarianceFunctional (-referenceUV_bandCovariance L hL 0 N N)
        ((referenceDensityTorusInteraction L hL N (g / (P.discriminant : ℂ))
          (gmt20NativeUVTransfer v L))^r) := by
  intro P C V
  rw [partialWick_vacuum_moment]
  have hV := gmt20NativeUVVertex_eq_signedInteraction P v g L hL N
  change ExteriorAlgebra.map (gmt20NativeUVSignedFieldMap P L hL N)
    (gmt20NativeUVBareColourMap (irDim (gmt20NativeUVRadius N) L) V) =
      referenceDensityTorusInteraction L hL N (g / (P.discriminant : ℂ))
        (gmt20NativeUVTransfer v L) at hV
  rw [← hV,
    ← map_pow (ExteriorAlgebra.map (gmt20NativeUVSignedFieldMap P L hL N))]
  exact (signedNativeGaussian_eq α₁ α₂ β₁ β₂ Z hΔ hZ L hL N _).symm

/-- For any real coupling, the scalar part of the actual finite
width-Gaussian weight is at least one. No lower bound on the period
relative to the Gaussian width enters the finite moment argument. -/
theorem gmt20NativeUVWidthGaussian_vacuum_re_ge_one
    (α₁ α₂ β₁ β₂ Z : ℝ) (hΔ : 0 < α₁ * β₂ - α₂ * β₁) (hZ : 0 < Z)
    (w : ℝ) (hw : 0 < w) (g L : ℝ) (hL : 0 < L) (N : ℕ) :
    let P := gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ
    1 ≤ (scalarPart (gmt20NativeUVWeight P gmt20ProjectNativeUVProfile 2
      (gmt20NativeUVWidthGaussian w hw) g L N)).re := by
  intro P
  let b := gmt20NativeUVRadius N
  let v := gmt20NativeUVWidthGaussian w hw
  let C := gmt20NativeUVCovariance P gmt20ProjectNativeUVProfile 2 L N
  let V := gmt20NativeUVVertex P gmt20ProjectNativeUVProfile v (g : ℂ) L N
  let F := gmt20NativeRestrictModes b 2 L
  change 1 ≤ (scalarPart (F (partialWick C (expTrunc (substitute V))))).re
  rw [scalarPart_restrictModes]
  let T := L / w
  have hT : 0 < T := div_pos hL hw
  have hside : w * T = L := mul_div_cancel₀ _ hw.ne'
  let periodT : Fact (0 < T) := ⟨hT⟩
  let period : Fact (0 < w*T) := ⟨mul_pos hw hT⟩
  have htransfer (p : ℤ × ℤ) : gmt20NativeUVTransfer v L p = gaussianWeight T p := by
    rw [← hside, gmt20NativeUVWidthGaussian_transfer_eq_torus P w T hw hT,
      referencePlanar_widthTorusPotential_fourier T w hT hw]
  let D := -referenceUV_bandCovariance L hL 0 N N
  let X := referenceDensityTorusInteraction L hL N ((g : ℂ) / (P.discriminant : ℂ))
    (gmt20NativeUVTransfer v L)
  have hm (r : ℕ) : scalarPart (partialWick C ((substitute V)^r)) =
      gaussianCovarianceFunctional D (X^r) :=
    nativeUV_signedVacuumMoment α₁ α₂ β₁ β₂ Z hΔ hZ v (g : ℂ) L hL N r
  have hpos (r : ℕ) : 0 ≤ (gaussianCovarianceFunctional D (X^r)).re := by
    let f (p : ℤ × ℤ) : ℝ := Real.exp
      (-(((2 * Real.pi / T) • ((p.1 : ℝ), (p.2 : ℝ))).1 ^ 2 +
         ((2 * Real.pi / T) • ((p.1 : ℝ), (p.2 : ℝ))).2 ^ 2) / 4)
    have hW : gmt20NativeUVTransfer v L = fun p => (f p : ℂ) := by
      funext p
      exact (htransfer p).trans (gaussianWeight_eq_exp T p)
    simpa only [D, X, hW, Complex.ofReal_div] using
      gmt20UV_densityInteraction_vacuumMoment_nonneg L hL N 0 N
        (g / P.discriminant) f (fun _ => (Real.exp_pos _).le) r
  have hOne : gaussianCovarianceFunctional D (1 : Algebra
      (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) = 1 := by
    simpa using gaussianCovarianceFunctional_pairWord D (Fin.elim0 : Fin 0 → _) Fin.elim0
  simp only [expTrunc, map_sum, map_smul, smul_eq_mul, hm, Complex.re_sum]
  have hr (r : ℕ) : 0 ≤ (((r.factorial : ℂ)⁻¹) *
      gaussianCovarianceFunctional D (X^r)).re := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    exact mul_nonneg (by positivity) (hpos r)
  have h := Finset.single_le_sum (f := fun r => (((r.factorial : ℂ)⁻¹) *
    gaussianCovarianceFunctional D (X^r)).re) (fun r _ => hr r)
      (Finset.mem_range.mpr (show 0 < 4 * irDim b L + 2 by omega))
  simpa only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, hOne, one_mul,
    Complex.one_re] using h

namespace GMT20Printed

/-- The empty coordinate of the actual finite ordinary block converges to
zero at every positive fixed period for real coupling. -/
theorem widthGaussian_uvBlock_tendsto_empty
    (α₁ α₂ β₁ β₂ Z : ℝ) (hΔ : 0 < α₁ * β₂ - α₂ * β₁) (hZ : 0 < Z)
    (w : ℝ) (hw : 0 < w) (g L : ℝ) (hL : 0 < L) :
    let P := gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ
    let χ := UVProfile.ofNative gmt20ProjectNativeUVProfile
    let v := Potential.ofNative (gmt20NativeUVWidthGaussian w hw)
    Tendsto (fun N : ℤ => (basis _).coord ∅ (logNormalized (uvWeight P χ v 2 g L N).1))
      atTop (𝓝 0) := by
  intro P χ v
  apply (tendsto_scalarPart_logNormalized_zero_iff atTop _ _).mpr
  filter_upwards [eventually_ge_atTop (0 : ℤ)] with N hN
  have hNat : (N.toNat : ℤ) = N := Int.toNat_of_nonneg hN
  rw [← hNat, uvWeight_fst_eq_native]
  intro hzero
  have hp := gmt20NativeUVWidthGaussian_vacuum_re_ge_one α₁ α₂ β₁ β₂ Z hΔ hZ w hw
    g L hL N.toNat
  change 1 ≤ (scalarPart (gmt20NativeUVWeight P gmt20ProjectNativeUVProfile 2
    (gmt20NativeUVWidthGaussian w hw) g L (N.toNat : ℤ))).re at hp
  rw [hzero, Complex.zero_re] at hp
  norm_num at hp

/-- When the slow carrier is empty, the scalar limit gives the whole
coefficientwise UV limit of the actual finite ordinary block. -/
theorem widthGaussian_uvBlock_tendsto_of_no_slow_modes
    (α₁ α₂ β₁ β₂ Z : ℝ) (hΔ : 0 < α₁ * β₂ - α₂ * β₁) (hZ : 0 < Z)
    (w : ℝ) (hw : 0 < w) (g L : ℝ) (hL : 0 < L)
    (hslow : irModes 2 L = ∅) :
    let P := gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ
    let χ := UVProfile.ofNative gmt20ProjectNativeUVProfile
    let v := Potential.ofNative (gmt20NativeUVWidthGaussian w hw)
    ∀ S, Tendsto (fun N : ℤ => (basis _).coord S
      (logNormalized (uvWeight P χ v 2 g L N).1)) atTop (𝓝 0) := by
  intro P χ v S
  have hd : irDim 2 L = 0 := by
    apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun a => Finset.notMem_empty a.1.val (hslow ▸ a.1.property)⟩
  have hS : S = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i _
    have hzero : 4 * irDim 2 L = 0 := by rw [hd, mul_zero]
    exact (Fin.cast hzero i).elim0
  rw [hS]
  exact widthGaussian_uvBlock_tendsto_empty α₁ α₂ β₁ β₂ Z hΔ hZ w hw g L hL

end GMT20Printed

end TiltedIsing.Impl.Reference

