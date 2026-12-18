-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardFixedVolumeAnalyticBound
public import TiltedIsing.Impl.RG.ReferenceLatticeWardPressure
public import TiltedIsing.Impl.RG.ReferenceLatticeWardRouteXAnalysis
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardZeroFree
import TiltedIsing.Impl.RG.ReferenceLatticeWardPhysicalShift
import TiltedIsing.Impl.RG.ReferenceLatticeWardSourceNormalization
import Mathlib.Tactic

/-! # Fixed-volume Cauchy estimates for the physical Ward series -/

public section

open Classical PowerSeries Topology Filter
namespace TiltedIsing.Impl.RG

open PowerSeriesEval ReferenceLatticePowerSeriesEval

/-- The physical Ward moment series for an arbitrary subset of two sources. -/
@[expose] noncomputable def referenceLatticeWardMomentSeries
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (J : Fin 2 → ReferenceDensityTorusSource) (A : Finset (Fin 2)) : PowerSeries ℂ :=
  referenceLatticeCarrierWardTwoSourceSeries P (referenceLatticeDatum χ B hB N)
    (referenceLatticeVolume B) (referenceLatticeVolume_pos B hB).ne'
    (fun p => P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p)) J A

/-- The finite Ward partition in the physical bare coupling. -/
noncomputable abbrev referenceLatticeWardVacuumSeries
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) : PowerSeries ℂ :=
  referenceLatticeWardMomentSeries P χ B hB N (fun _ => ∅) ∅

/-- The finite unnormalized mixed insertion in the physical bare coupling. -/
noncomputable abbrev referenceLatticeWardMixedSeries
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (k : ℤ × ℤ) (ω : Bool) : PowerSeries ℂ :=
  referenceLatticeWardMomentSeries P χ B hB N (referenceLatticeWardTransferSources k ω) Finset.univ

/-- The Ward vacuum has constant coefficient one at every cutoff. -/
theorem referenceLatticeWardVacuumSeries_constantCoeff
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) :
    constantCoeff (referenceLatticeWardVacuumSeries P χ B hB N) = 1 :=
  referenceLatticeCarrierWardTwoSourceSeries_constantCoeff_empty _ _ _ _ _ _

/-- The finite Ward moment series terminates at the Grassmann truncation degree. -/
theorem referenceLatticeWardMomentSeries_coeff_eq_zero
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (J : Fin 2 → ReferenceDensityTorusSource) (A : Finset (Fin 2))
    (n : ℕ) (hn : referenceLatticeCarrierWardExpDegree (referenceLatticeDatum χ B hB N) ≤ n) :
    coeff n (referenceLatticeWardMomentSeries P χ B hB N J A) = 0 :=
  (referenceLatticeCarrierWardTwoSourceSeries_hasSum P (referenceLatticeDatum χ B hB N)
    (referenceLatticePeriodicMomentum B) (referenceLatticeVolume B)
    (referenceLatticeVolume_pos B hB).ne' J A).1 n hn

/-- For the Gaussian potential the connected transfer is the volume times the normalized
mixed moment coefficient. -/
theorem referenceLatticeWardTransferCoefficient_eq_coeff_mul_inv_of_gaussianWidth
    (P : GMT20WardTorusParameters) {w : ℝ} (hP : ReferenceLatticeWardHasGaussianWidth P w)
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (k : ℤ × ℤ) (ω : Bool) (r : ℕ) :
    referenceLatticeWardTransferCoefficient P χ B hB N k ω r =
      (referenceLatticeVolume B : ℂ) * coeff r (referenceLatticeWardMixedSeries P χ B hB N k ω *
        (referenceLatticeWardVacuumSeries P χ B hB N)⁻¹) := by
  unfold referenceLatticeWardTransferCoefficient
  dsimp only
  rw [referenceLatticeCarrierWardMixedConnected_eq_mul_inv_of_even P χ B hB N _ _ _
    (fun p => by
      rw [referenceLatticeWardPeriodicMomentum_neg, hP.even])]
  rfl

/-- The unit-width instance of the connected transfer identity. -/
theorem referenceLatticeWardTransferCoefficient_eq_coeff_mul_inv
    (P : GMT20WardTorusParameters) (hP : P.adaptedPotential = gmt20GaussianPotential)
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (k : ℤ × ℤ) (ω : Bool) (r : ℕ) :
    referenceLatticeWardTransferCoefficient P χ B hB N k ω r =
      (referenceLatticeVolume B : ℂ) * coeff r (referenceLatticeWardMixedSeries P χ B hB N k ω *
        (referenceLatticeWardVacuumSeries P χ B hB N)⁻¹) := by
  exact referenceLatticeWardTransferCoefficient_eq_coeff_mul_inv_of_gaussianWidth P (referenceLatticeWardHasGaussianWidth_one P hP) χ B hB N k ω r

/-- The uniform vacuum bound in (U) bounds the vacuum Taylor coefficients on each
strictly smaller circle. -/
theorem referenceLatticeWardVacuumSeries_coeff_bound_of_analyticBound
    {P : GMT20WardTorusParameters} {χ : ReferenceLatticeProfile}
    {B : Matrix (Fin 2) (Fin 2) ℝ} {hB : B.det ≠ 0} {γ M a ρ : ℝ}
    (hU : ReferenceLatticeWardFixedVolumeAnalyticBound P χ B hB γ M a)
    (hρ : 0 < ρ) (hργ : ρ < γ) (N n : ℕ) :
    ‖coeff n (referenceLatticeWardVacuumSeries P χ B hB N)‖ * ρ ^ n ≤ M :=
  norm_coeff_mul_pow_le_of_sphere _ hρ (lt_add_one ρ)
    (absConv_of_coeff_eq_zero _ _ (referenceLatticeWardMomentSeries_coeff_eq_zero P χ B hB N _ _))
    (fun z hz => (hU N z (hz ▸ hργ)).1) n

/-- On a circle with a positive vacuum lower bound, Cauchy's estimate transfers the
unnormalized mixed bound to the connected coefficients. -/
theorem referenceLatticeWardTransferCoefficient_norm_mul_pow_le_of_circle_of_gaussianWidth
    (P : GMT20WardTorusParameters) {w : ℝ} (hP : ReferenceLatticeWardHasGaussianWidth P w)
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (N : ℕ) (k : ℤ × ℤ) (ω : Bool) {s s' Y₀ δ : ℝ} (hs : 0 < s) (hss' : s < s') (hδ : 0 < δ)
    (hZF : ∀ g : ℂ, ‖g‖ < s' →
      ∑' n, coeff n (referenceLatticeWardVacuumSeries P χ B hB N) * g ^ n ≠ 0)
    (hY : ∀ g : ℂ, ‖g‖ = s →
      ‖∑' n, coeff n (referenceLatticeWardMixedSeries P χ B hB N k ω) * g ^ n‖ ≤ Y₀)
    (hW : ∀ g : ℂ, ‖g‖ = s →
      δ ≤ ‖∑' n, coeff n (referenceLatticeWardVacuumSeries P χ B hB N) * g ^ n‖) (r : ℕ) :
    ‖referenceLatticeWardTransferCoefficient P χ B hB N k ω r‖ * s ^ r ≤
      referenceLatticeVolume B * (Y₀ / δ) := by
  let W := referenceLatticeWardVacuumSeries P χ B hB N
  let Y := referenceLatticeWardMixedSeries P χ B hB N k ω
  let d := referenceLatticeCarrierWardExpDegree (referenceLatticeDatum χ B hB N)
  have hW0 : constantCoeff W = 1 := referenceLatticeWardVacuumSeries_constantCoeff P χ B hB N
  have hWfin : ∀ n, d ≤ n → coeff n W = 0 :=
    referenceLatticeWardMomentSeries_coeff_eq_zero P χ B hB N _ _
  have hWsum (g : ℂ) : ∑' n, coeff n W * g ^ n =
      ∑ n ∈ Finset.range d, coeff n W * g ^ n :=
    tsum_eq_sum fun n hn => by rw [hWfin n (by simpa using hn), zero_mul]
  have hWa (g : ℂ) : AbsConv W g := absConv_of_coeff_eq_zero g d hWfin
  have hYa (g : ℂ) : AbsConv Y g :=
    absConv_of_coeff_eq_zero g d (referenceLatticeWardMomentSeries_coeff_eq_zero P χ B hB N _ _)
  have hWi (g : ℂ) (hg : ‖g‖ < s') : AbsConv W⁻¹ g :=
    absConv_inv_of_polynomial_of_zeroFree hW0 d hWfin s' (fun g' hg' => by
      rw [← hWsum]; exact hZF g' hg') g hg
  obtain ⟨t, hst, hts'⟩ := exists_between hss'
  have ht : ‖(t : ℂ)‖ < s' := by
    simpa [Real.norm_eq_abs, abs_of_pos (hs.trans hst)] using hts'
  have hfa : AbsConv (Y * W⁻¹) (t : ℂ) := absConv_mul (hYa _) (hWi _ ht)
  have hC (z : ℂ) (hz : ‖z‖ = s) : ‖∑' n, coeff n (Y * W⁻¹) * z ^ n‖ ≤ Y₀ / δ := by
    have hzs : ‖z‖ < s' := hz ▸ hss'
    have hprod := (hasSum_mul (hYa z) (hWi z hzs) (hYa z).of_norm.hasSum
      (hWi z hzs).of_norm.hasSum).2
    rw [hprod.tsum_eq]
    have hinv := tsum_inv_mul_tsum_eq_one (by rw [hW0]; exact one_ne_zero) (hWa z) (hWi z hzs)
    rw [eq_inv_of_mul_eq_one_left hinv, norm_mul, norm_inv, ← div_eq_mul_inv]
    exact div_le_div₀ ((norm_nonneg _).trans (hY z hz)) (hY z hz) hδ (hW z hz)
  have key := norm_coeff_mul_pow_le_of_sphere (Y * W⁻¹) hs hst hfa hC r
  rw [referenceLatticeWardTransferCoefficient_eq_coeff_mul_inv_of_gaussianWidth P hP, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (referenceLatticeVolume_pos B hB), mul_assoc]
  exact mul_le_mul_of_nonneg_left key (referenceLatticeVolume_pos B hB).le

/-- Cauchy's bound for the unit-width Gaussian. -/
theorem referenceLatticeWardTransferCoefficient_norm_mul_pow_le_of_circle
    (P : GMT20WardTorusParameters) (hP : P.adaptedPotential = gmt20GaussianPotential)
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (N : ℕ) (k : ℤ × ℤ) (ω : Bool) {s s' Y₀ δ : ℝ} (hs : 0 < s) (hss' : s < s') (hδ : 0 < δ)
    (hZF : ∀ g : ℂ, ‖g‖ < s' →
      ∑' n, coeff n (referenceLatticeWardVacuumSeries P χ B hB N) * g ^ n ≠ 0)
    (hY : ∀ g : ℂ, ‖g‖ = s →
      ‖∑' n, coeff n (referenceLatticeWardMixedSeries P χ B hB N k ω) * g ^ n‖ ≤ Y₀)
    (hW : ∀ g : ℂ, ‖g‖ = s →
      δ ≤ ‖∑' n, coeff n (referenceLatticeWardVacuumSeries P χ B hB N) * g ^ n‖) (r : ℕ) :
    ‖referenceLatticeWardTransferCoefficient P χ B hB N k ω r‖ * s ^ r ≤
      referenceLatticeVolume B * (Y₀ / δ) := by
  exact referenceLatticeWardTransferCoefficient_norm_mul_pow_le_of_circle_of_gaussianWidth P (referenceLatticeWardHasGaussianWidth_one P hP)
    χ B hB N k ω hs hss' hδ hZF hY hW r

/-- At one volume, the vacuum and insertion estimates give a small cutoff-uniform
coefficient disc. Its radius may depend on the vacuum prefactor at that volume. -/
theorem referenceLatticeWardTransferCoefficient_bound_small_of_analyticBound_of_gaussianWidth
    {P : GMT20WardTorusParameters} {w : ℝ} (hP : ReferenceLatticeWardHasGaussianWidth P w)
    {χ : ReferenceLatticeProfile} {B : Matrix (Fin 2) (Fin 2) ℝ} {hB : B.det ≠ 0}
    {γ M a : ℝ} (hU : ReferenceLatticeWardFixedVolumeAnalyticBound P χ B hB γ M a)
    (hγ : 0 < γ) (ha : 0 ≤ a) :
    ∃ ρ > (0 : ℝ), ∀ N k ω n,
      ‖referenceLatticeWardTransferCoefficient P χ B hB N k ω n‖ * ρ ^ n ≤
        2 * referenceLatticeVolume B * M := by
  let s := γ / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hsγ : s < γ := by dsimp [s]; linarith
  have hM : 1 ≤ M := by
    have h := referenceLatticeWardVacuumSeries_coeff_bound_of_analyticBound hU hs hsγ 0 0
    simpa [coeff_zero_eq_constantCoeff_apply, referenceLatticeWardVacuumSeries_constantCoeff]
      using h
  let ρ := s / (4 * M + 4)
  have hden : 0 < 4 * M + 4 := by linarith
  have hρ : 0 < ρ := div_pos hs hden
  have hρs : ρ < s := div_lt_self hs (by linarith)
  have hlow (N : ℕ) (g : ℂ) (hg : ‖g‖ ≤ 2 * ρ) :
      1 / 2 ≤ ‖∑' i, coeff i (referenceLatticeWardVacuumSeries P χ B hB N) * g ^ i‖ := by
    have hq : ‖g‖ / s ≤ 1 / (2 * M + 2) := by
      apply (div_le_iff₀ hs).2
      convert hg using 1
      dsimp only [ρ]
      field_simp
      <;> ring
    have hlt : ‖g‖ / s < 1 := hq.trans_lt (by
      rw [div_lt_one (by linarith)]
      linarith)
    have hg' : ‖g‖ < s := (div_lt_one hs).1 hlt
    have hh := norm_tsum_sub_one_le_of_coeff_bound _
      (referenceLatticeWardVacuumSeries_constantCoeff P χ B hB N)
      hs (referenceLatticeWardVacuumSeries_coeff_bound_of_analyticBound hU hs hsγ N) g hg'
    have hhalf : M * (‖g‖ / s) / (1 - ‖g‖ / s) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]
      rw [le_div_iff₀ (by linarith : 0 < 2 * M + 2)] at hq
      nlinarith [div_nonneg (norm_nonneg g) hs.le]
    have htriangle := norm_sub_norm_le (1 : ℂ)
      (1 - ∑' i, coeff i (referenceLatticeWardVacuumSeries P χ B hB N) * g ^ i)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at htriangle
    linarith
  refine ⟨ρ, hρ, fun N k ω n => ?_⟩
  have hZF (g : ℂ) (hg : ‖g‖ < 2 * ρ) :
      ∑' i, coeff i (referenceLatticeWardVacuumSeries P χ B hB N) * g ^ i ≠ 0 := by
    intro hzero
    have h := hlow N g hg.le
    rw [hzero, norm_zero] at h
    norm_num at h
  have hY (g : ℂ) (hg : ‖g‖ = ρ) :
      ‖∑' i, coeff i (referenceLatticeWardMixedSeries P χ B hB N k ω) * g ^ i‖ ≤ M := by
    refine ((hU N g (hg ▸ (hρs.trans hsγ))).2 k ω).trans ?_
    refine mul_le_of_le_one_right (by linarith) (Real.exp_le_one_iff.mpr ?_)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (by positivity)
  have h := referenceLatticeWardTransferCoefficient_norm_mul_pow_le_of_circle_of_gaussianWidth
    P hP χ B hB N k ω hρ (by linarith : ρ < 2 * ρ) (by norm_num : (0 : ℝ) < 1 / 2)
    hZF hY (fun g hg => hlow N g (hg ▸ (by linarith))) n
  convert h using 1 <;> ring

/-- The local coefficient disc for the unit-width Gaussian. -/
theorem referenceLatticeWardTransferCoefficient_bound_small_of_analyticBound
    {P : GMT20WardTorusParameters} (hP : P.adaptedPotential = gmt20GaussianPotential)
    {χ : ReferenceLatticeProfile} {B : Matrix (Fin 2) (Fin 2) ℝ} {hB : B.det ≠ 0}
    {γ M a : ℝ} (hU : ReferenceLatticeWardFixedVolumeAnalyticBound P χ B hB γ M a)
    (hγ : 0 < γ) (ha : 0 ≤ a) :
    ∃ ρ > (0 : ℝ), ∀ N k ω n,
      ‖referenceLatticeWardTransferCoefficient P χ B hB N k ω n‖ * ρ ^ n ≤
        2 * referenceLatticeVolume B * M := by
  exact referenceLatticeWardTransferCoefficient_bound_small_of_analyticBound_of_gaussianWidth (referenceLatticeWardHasGaussianWidth_one P hP) hU hγ ha

end TiltedIsing.Impl.RG
