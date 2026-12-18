-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceR1Candidate
public import TiltedIsing.Impl.RG.ReferenceDensityNormalizationDictionary
public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedGrassmannTransport
public import TiltedIsing.Impl.Reference.GMT20ProjectProfileInstance
import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity
import Mathlib.Tactic

/-!
# Modewise comparison of the native and canonical UV bands

GMT20 (4.3), (4.6) and (6.6), pp. 23 and 32. In the common adapted
momentum frame the project radial profile gives a scale-zero support
radius of two. On each label the band Wick contraction retains the
factor `L²` of the Fourier generators and the factor `1/√Δ`
from the dressed dispersion.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The project profile in the native UV-profile interface. -/
noncomputable def gmt20ProjectNativeUVProfile : GMT20NativeUVProfile where
  toFun := gmt20ProjectProfile
  smooth := gmt20ProjectProfile.smooth
  range r := ⟨gmt20ProjectProfile.nonneg r, gmt20ProjectProfile.le_one r⟩
  eq_one := gmt20ProjectProfile.eq_one
  eq_zero := gmt20ProjectProfile.eq_zero

private theorem projectProfile_eq_shellCutoff (s : ℝ) (hs : 0 ≤ s) (q : ℝ × ℝ) :
    gmt20ProjectProfile (s * planeNorm q) = honeycombShellCutoff (s • q) := by
  rw [gmt20ProjectProfile_apply (mul_nonneg hs (planeNorm_nonneg q)), honeycombShellCutoff]
  have hq : planeNorm q ^ 2 = q.1 ^ 2 + q.2 ^ 2 :=
    Real.sq_sqrt (by positivity)
  change Real.smoothTransition ((4 - (s * planeNorm q) ^ 2) / 3) =
    Real.smoothTransition ((4 - ((s * q.1) ^ 2 + (s * q.2) ^ 2)) / 3)
  rw [mul_pow, hq]
  congr 1
  ring

/-- The two bands have the same upper and lower multipliers on every
integer momentum label. The difference of dispersions is the explicit
factor `√Δ`, independently of the period and the UV endpoint. -/
theorem gmt20NativeUVCovariance_project_eq_scaledBand
    (α₁ α₂ β₁ β₂ Z : ℝ) (hΔ : 0 < α₁ * β₂ - α₂ * β₁) (hZ : 0 < Z)
    (L : ℝ) (N : ℤ) (i : Fin (irDim (gmt20NativeUVRadius N) L)) :
    let P := gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ
    let a := (irEquiv (gmt20NativeUVRadius N) L).symm i
    let n := a.1.val
    let plusChirality := decide (a.2 = 1)
    gmt20NativeUVCovariance P gmt20ProjectNativeUVProfile 2 L N i =
      ((L : ℂ) ^ 2 / (P.sqrtDisc : ℂ)) *
        (referenceDensityScalePropagator L N plusChirality n -
          referenceDensityScalePropagator L 0 plusChirality n) := by
  intro P a n plusChirality
  have hmode : referenceDensityShellMomentum L n = adaptedMode L n := rfl
  have hUV : gmt20ProjectNativeUVProfile.cutoff P L N n = referenceDensityScaleCutoff L N n := by
    unfold GMT20NativeUVProfile.cutoff referenceDensityScaleCutoff
    rw [P.chartInv_modeMomentum, hmode]
    exact projectProfile_eq_shellCutoff _ (by positivity) _
  have hIR : P.irCutoff 2 0 (adaptedMode L n) = referenceDensityScaleCutoff L 0 n := by
    unfold referenceDensityScaleCutoff
    rw [hmode, neg_zero, zpow_zero]
    have hRad : 2 * ((2 : ℝ) ^ (0 : ℕ) * planeNorm (adaptedMode L n)) / 2 =
        1 * planeNorm (adaptedMode L n) := by ring
    unfold irCutoff irProfile
    rw [hRad]
    exact projectProfile_eq_shellCutoff 1 (by norm_num) _
  have hD : P.dispersion a.2 (P.modeMomentum L n) = (P.sqrtDisc : ℂ) *
      referenceDensityShellDispersion plusChirality (adaptedMode L n) := by
    rw [modeMomentum, P.dispersion_chart]
    rcases Int.units_eq_one_or a.2 with h | h <;>
      norm_num [plusChirality, h, referenceDensityShellDispersion, referenceDensityDiracDispersion,
        Complex.mul_re, Complex.mul_im]
  unfold gmt20NativeUVCovariance
  change (L : ℂ) ^ 2 *
      ((gmt20ProjectNativeUVProfile.cutoff P L N n - P.irCutoff 2 0 (adaptedMode L n) : ℝ) : ℂ) /
      P.dispersion a.2 (P.modeMomentum L n) = _
  rw [hUV, hIR, hD, Complex.ofReal_sub]
  simp only [referenceDensityScalePropagator, hmode, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The radius carrier at a nonnegative UV index is exactly the support
of the project cutoff on the antiperiodic grid. -/
theorem mem_gmt20NativeUVModes_iff_cutoff_ne_zero {L : ℝ} (hL : 0 < L)
    (N : ℕ) (n : ℤ × ℤ) :
    n ∈ irModes (gmt20NativeUVRadius N) L ↔ referenceDensityCutoffMultiplier L N n ≠ 0 := by
  have hb : 0 < (2 : ℝ) ^ N := by positivity
  have hrad : gmt20NativeUVRadius N = 2 * (2 : ℝ) ^ N := by
    unfold gmt20NativeUVRadius
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_one, mul_comm]
  have hm : referenceDensityPhysicalModeMomentum L n = adaptedMode L n := rfl
  have hχ : referenceDensityCutoffMultiplier L N n =
      gmt20ProjectProfile (((2 : ℝ) ^ N)⁻¹ * planeNorm (adaptedMode L n)) := by
    unfold referenceDensityCutoffMultiplier referenceDensityPhysicalCutoffScale referenceDensityUVScale
    rw [hm]
    exact (projectProfile_eq_shellCutoff _ (inv_nonneg.mpr hb.le) _).symm
  let r := ((2 : ℝ) ^ N)⁻¹ * planeNorm (adaptedMode L n)
  have hr : 0 ≤ r := mul_nonneg (inv_nonneg.mpr hb.le) (planeNorm_nonneg _)
  have hlt : r < 2 ↔ planeNorm (adaptedMode L n) < gmt20NativeUVRadius N := by
    dsimp only [r]
    rw [inv_mul_lt_iff₀ hb, hrad, mul_comm _ (2 : ℝ)]
  have hmem :
      n ∈ irModes (gmt20NativeUVRadius N) L ↔ planeNorm (adaptedMode L n) < gmt20NativeUVRadius N := by
    constructor
    · intro h
      exact (Finset.mem_filter.mp h).2
    · intro h
      by_contra hn
      exact (not_lt_of_ge (le_planeNorm_of_not_mem_irModes (by rw [hrad]; positivity) hL hn)) h
  rw [hmem, ← hlt]
  change r < 2 ↔ _
  rw [show referenceDensityCutoffMultiplier L N n = gmt20ProjectProfile r from hχ]
  refine ⟨fun h => ?_, gmt20ProjectProfile.lt_two_of_ne_zero⟩
  rw [gmt20ProjectProfile_apply hr]
  apply ne_of_gt (Real.smoothTransition.pos_of_pos ?_)
  nlinarith [mul_pos (sub_pos.mpr h) (by linarith : 0 < 2 + r)]

/-- Pair the native UV generator labels with the canonical labels of the
same antiperiodic modes. The Boolean chirality is true for the positive
chirality. -/
noncomputable def gmt20NativeUVModeEquiv (L : ℝ) (hL : 0 < L) (N : ℕ) :
    IRPair (gmt20NativeUVRadius N) L ≃ ReferenceDensityTorusFieldMode L hL N where
  toFun a := (decide (a.2 = 1),
    ⟨a.1.val, (mem_gmt20NativeUVModes_iff_cutoff_ne_zero hL N a.1.val).mp a.1.property⟩)
  invFun a := (⟨a.2.val, (mem_gmt20NativeUVModes_iff_cutoff_ne_zero hL N a.2.val).mpr a.2.property⟩,
    if a.1 then 1 else -1)
  left_inv a := by
    refine Prod.ext (Subtype.ext rfl) ?_
    rcases Int.units_eq_one_or a.2 with h | h <;> norm_num [h]
  right_inv a := by
    rcases a with ⟨χ, k⟩
    refine Prod.ext ?_ (Subtype.ext rfl)
    cases χ <;> norm_num

/-- The covariance comparison in the coordinate order of the native
finite algebra. The canonical band is first reindexed by mode and chirality. -/
theorem gmt20NativeUVCovariance_project_eq_band_submatrix
    (α₁ α₂ β₁ β₂ Z : ℝ) (hΔ : 0 < α₁ * β₂ - α₂ * β₁) (hZ : 0 < Z)
    (L : ℝ) (hL : 0 < L) (N : ℕ) :
    let P := gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ
    let e := ((irEquiv (gmt20NativeUVRadius N) L).symm.trans
      (gmt20NativeUVModeEquiv L hL N)).trans (referenceDensityTorusFieldModeEquiv L hL N)
    Matrix.diagonal (gmt20NativeUVCovariance P gmt20ProjectNativeUVProfile 2 L N) =
      (P.sqrtDisc : ℂ)⁻¹ • (referenceUV_bandCovariance L hL 0 N N).submatrix e e := by
  intro P e
  ext i j
  by_cases hij : i = j
  · subst j
    let a := (irEquiv (gmt20NativeUVRadius N) L).symm i
    have hd : referenceDensityTorusDecode L hL N (e i) = gmt20NativeUVModeEquiv L hL N a := by
      simp only [referenceDensityTorusDecode, e, Equiv.trans_apply, Equiv.symm_apply_apply, a]
    have hchir : (referenceDensityTorusDecode L hL N (e i)).1 = decide (a.2 = 1) := by
      rw [hd]
      rfl
    have hmode : (referenceDensityTorusDecode L hL N (e i)).2.val = a.1.val := by
      rw [hd]
      rfl
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul,
      referenceUV_bandCovariance, hchir, hmode]
    have h := gmt20NativeUVCovariance_project_eq_scaledBand α₁ α₂ β₁ β₂ Z hΔ hZ L N i
    change _ = ((L : ℂ) ^ 2 / (P.sqrtDisc : ℂ)) *
      (referenceDensityScalePropagator L N (decide (a.2 = 1)) a.1.val -
        referenceDensityScalePropagator L 0 (decide (a.2 = 1)) a.1.val) at h
    rw [h, div_eq_mul_inv, mul_left_comm]
    exact mul_assoc _ _ _
  · have he : e i ≠ e j := fun h => hij (e.injective h)
    rw [Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply, Matrix.submatrix_apply,
      referenceUV_bandCovariance, Matrix.diagonal_apply_ne _ he, smul_zero]

/-- The project-profile native vertex on its exact Fourier carrier.
The cutoff mask agrees with the support of the generators, including
the fourth mode computed by momentum conservation. -/
theorem gmt20NativeUVVertex_project_eq_modeSum (P : GMT20Parameters)
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ) (hL : 0 < L) (N : ℕ) :
    let b := gmt20NativeUVRadius N
    gmt20NativeUVVertex P gmt20ProjectNativeUVProfile v g L N =
      (g / (L : ℂ) ^ 6) •
        ∑ a ∈ irModes b L, ∑ d ∈ irModes b L, ∑ k ∈ irModes b L,
          v.fourier (adaptedMode L a - adaptedMode L d) •
            (phiMode b L true a 1 * phiMode b L false d 1 *
              phiMode b L true k (-1) * phiMode b L false (a - d + k) (-1)) := by
  intro b
  have hcut (n : ℤ × ℤ) :
      gmt20ProjectNativeUVProfile.cutoff P L N n = referenceDensityCutoffMultiplier L N n := by
    unfold GMT20NativeUVProfile.cutoff referenceDensityCutoffMultiplier
      referenceDensityPhysicalCutoffScale referenceDensityUVScale
    rw [P.chartInv_modeMomentum, zpow_neg, zpow_natCast]
    exact projectProfile_eq_shellCutoff _ (by positivity) _
  have hfield (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
      (if gmt20ProjectNativeUVProfile.cutoff P L N n = 0 then 0 else phiMode b L p n w) =
        phiMode b L p n w := by
    rw [hcut]
    by_cases hn : n ∈ irModes b L
    · exact ite_eq_right ((mem_gmt20NativeUVModes_iff_cutoff_ne_zero hL N n).mp hn)
    · have hzero := not_ne_iff.mp
        (fun h => hn ((mem_gmt20NativeUVModes_iff_cutoff_ne_zero hL N n).mpr h))
      rw [hzero]
      simp [phiMode, hn]
  dsimp only [b] at hfield ⊢
  simp only [gmt20NativeUVVertex, hfield]

/-- The field map from the native band coordinates to the signed
canonical Gaussian convention. The two field factors are
`-Δ⁻¹/⁴` and `Δ⁻¹/⁴`, on the minus and plus generators respectively. -/
noncomputable def gmt20NativeUVSignedFieldMap (P : GMT20Parameters)
    (L : ℝ) (hL : 0 < L) (N : ℕ) :
    GeneratorSpace (irDim (gmt20NativeUVRadius N) L) →ₗ[ℂ]
      GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) :=
  let e := ((irEquiv (gmt20NativeUVRadius N) L).symm.trans
    (gmt20NativeUVModeEquiv L hL N)).trans (referenceDensityTorusFieldModeEquiv L hL N)
  let a := ((Real.sqrt P.sqrtDisc : ℝ) : ℂ)⁻¹
  firstStepGaussianLinearGeneratorMap
    (fun i j => if e i = j then -a else 0) (fun i j => if e i = j then a else 0)

/-- Transport all connected coupling orders on the supplied interaction
under the signed field map. The native Wick covariance is the pullback
of the negative band used by the canonical tree coefficient. -/
theorem gmt20NativeUVSignedFieldMap_connected
    (α₁ α₂ β₁ β₂ Z : ℝ) (hΔ : 0 < α₁ * β₂ - α₂ * β₁) (hZ : 0 < Z)
    (L : ℝ) (hL : 0 < L) (N : ℕ) (V : Algebra (irDim (gmt20NativeUVRadius N) L)) (r : ℕ) :
    let P := gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ
    let F := ExteriorAlgebra.map (gmt20NativeUVSignedFieldMap P L hL N)
    diracSuccessiveConnectedCoefficient [-referenceUV_bandCovariance L hL 0 N N] (F V) r =
      F (diracSuccessiveConnectedCoefficient
        [Matrix.diagonal (gmt20NativeUVCovariance P gmt20ProjectNativeUVProfile 2 L N)] V r) := by
  classical
  intro P F
  let e := ((irEquiv (gmt20NativeUVRadius N) L).symm.trans
    (gmt20NativeUVModeEquiv L hL N)).trans (referenceDensityTorusFieldModeEquiv L hL N)
  let a := ((Real.sqrt P.sqrtDisc : ℝ) : ℂ)⁻¹
  let B := fun i j => if e i = j then -a else 0
  let W := fun i j => if e i = j then a else 0
  let C := referenceUV_bandCovariance L hL 0 N N
  have ha : a * a = (P.sqrtDisc : ℂ)⁻¹ := by
    dsimp only [a]
    rw [← mul_inv, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt P.sqrtDisc_pos.le]
  have hmatrix : (Matrix.of fun i j => ∑ p, ∑ q, B i p * (-C) p q * W j q) =
      Matrix.diagonal (gmt20NativeUVCovariance P gmt20ProjectNativeUVProfile 2 L N) := by
    rw [gmt20NativeUVCovariance_project_eq_band_submatrix]
    ext i j
    simp only [B, W, Matrix.of_apply, Matrix.neg_apply, ite_mul, mul_ite, zero_mul,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.smul_apply,
      Matrix.submatrix_apply, smul_eq_mul]
    change -a * (-C (e i) (e j)) * a = (P.sqrtDisc : ℂ)⁻¹ * C (e i) (e j)
    rw [← ha]
    ring
  have h := referencePlanar_connectedCoefficient_colourLinear [-C] B W V r
  rw [List.map_cons, List.map_nil, hmatrix] at h
  exact h

end TiltedIsing.Impl.Reference

