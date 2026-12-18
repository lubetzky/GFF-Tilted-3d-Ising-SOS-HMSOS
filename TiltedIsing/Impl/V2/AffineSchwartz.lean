-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.AffinePairing
import all TiltedIsing.Impl.Transfer.HmsosPhysicalHeightTransferFidiProof
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

public section

namespace TiltedIsing.V2

open MeasureTheory Set Filter
open scoped SchwartzMap ContDiff
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "EProd" => coordinateChangeEuclideanProductMeasurableEquiv

private noncomputable def diagonalSchwartz (f : 𝓢(Plane, ℝ)) : 𝓢(DiagonalPoint, ℝ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ hmsosPhysicalProductCoordinateEquiv.symm f

private theorem product_symm_eq (t : DiagonalPoint) :
    (EProd).symm t = hmsosPhysicalProductCoordinateEquiv.symm t := by
  apply (EProd).injective
  rw [MeasurableEquiv.apply_symm_apply, hmsosPhysicalProductCoordinateEquiv_apply]
  simp

private theorem diagonalSchwartz_apply (f : 𝓢(Plane, ℝ)) (t : DiagonalPoint) :
    diagonalSchwartz f t = f ((EProd).symm t) := by
  rw [product_symm_eq]
  rfl

private theorem centered_surface_continuous
    (ν : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching) :
    Continuous (quantitativeCoordinateChangeG ν M) :=
  ((diagonalLiftHeight_continuous_forVolume M).add
    (continuous_const.mul continuous_fst)).add (continuous_const.mul continuous_snd)

private theorem centered_surface_growth
    (ν : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching) (t : DiagonalPoint) :
    ‖quantitativeCoordinateChangeG ν M t‖ ≤
      (30 + |lozengeOrientationDensity ν 0| + |lozengeOrientationDensity ν 1|) * ‖t‖ := by
  have hzero : diagonalLiftHeight M (0, 0) = 0 := by
    have h0 : matchingHeight M (0, 0) = 0 := matchingHeight_zero M
    simpa [diagonalPointOfHexCoord, h0] using diagonalLiftHeight_integer M (0, 0)
  have h := coordinateChange_diagonalHeight_lipschitz M t (0, 0)
  rw [hzero, sub_zero] at h
  have hd := (periodDistance_comparison true t (0, 0)).2
  have h₁ : |t.1| ≤ ‖t‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs]
    exact le_max_left _ _
  have h₂ : |t.2| ≤ ‖t‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact le_max_right _ _
  have hD : periodDistance true t (0, 0) ≤ 2 * ‖t‖ := by
    simp only [coordinateLength, Prod.fst_sub, Prod.snd_sub, sub_zero] at hd
    linarith
  rw [Real.norm_eq_abs]
  unfold quantitativeCoordinateChangeG
  calc
    _ ≤ |diagonalLiftHeight M t| + |lozengeOrientationDensity ν 0 * t.1| +
        |lozengeOrientationDensity ν 1 * t.2| := (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ 15 * (2 * ‖t‖) + |lozengeOrientationDensity ν 0| * ‖t‖ +
        |lozengeOrientationDensity ν 1| * ‖t‖ := by
      rw [abs_mul, abs_mul]
      gcongr
      exact h.trans (mul_le_mul_of_nonneg_left hD (by norm_num))
    _ = _ := by ring

private theorem norm_diagonalFloor_le (t : DiagonalPoint) :
    ‖diagonalPointOfHexCoord (⌊t.1⌋, ⌊t.2⌋)‖ ≤ ‖t‖ + 1 := by
  have h (x : ℝ) : |(⌊x⌋ : ℝ)| ≤ |x| + 1 := by
    have hl := Int.floor_le x
    have hu := Int.lt_floor_add_one x
    exact abs_le.mpr ⟨by linarith [(abs_le.mp (le_refl |x|)).1],
      by linarith [le_abs_self x]⟩
  simp only [diagonalPointOfHexCoord, Prod.norm_def, Real.norm_eq_abs]
  exact max_le ((h _).trans (add_le_add_left (le_max_left _ _) _))
    ((h _).trans (add_le_add_left (le_max_right _ _) _))

private theorem affineCellHeightV2_1_measurable
    (ν : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching) :
    Measurable (affineCellHeightV2_1 ν M) :=
  (measurable_of_countable (fun x : HexCoord =>
    quantitativeCoordinateChangeG ν M (diagonalPointOfHexCoord x))).comp (by fun_prop)

private theorem inv_add_norm_cube_integrable :
    Integrable (fun t : DiagonalPoint => ((1 + ‖t‖) ^ 3)⁻¹) := by
  have h := integrable_one_add_norm (E := DiagonalPoint) (μ := volume) (r := 3) (by
    change (Module.finrank ℝ (ℝ × ℝ) : ℝ) < 3
    rw [Module.finrank_prod, Module.finrank_self]
    norm_num)
  convert h using 1
  funext t
  rw [Real.rpow_neg (by positivity), Real.rpow_ofNat]

private theorem schwartz_nearby_bound (f : 𝓢(DiagonalPoint, ℝ)) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ t z : DiagonalPoint, ‖z - t‖ ≤ 1 →
        ‖f z‖ ≤ D * ((1 + ‖t‖) ^ 5)⁻¹ ∧
        ‖fderiv ℝ f z‖ ≤ D * ((1 + ‖t‖) ^ 5)⁻¹ := by
  let S := ((Finset.Iic (5, 1)).sup (fun m =>
    SchwartzMap.seminorm ℝ m.1 m.2)) f
  have hS : 0 ≤ S := apply_nonneg _ _
  refine ⟨2 ^ (10 : ℕ) * S, by positivity, fun t z hz => ?_⟩
  have ht : ‖t‖ ≤ ‖z‖ + 1 := by
    calc
      ‖t‖ ≤ ‖z‖ + ‖t - z‖ := by simpa using (norm_add_le z (t - z))
      _ ≤ _ := by rw [norm_sub_rev]; gcongr
  have hpow : (1 + ‖t‖) ^ 5 ≤ 2 ^ (5 : ℕ) * (1 + ‖z‖) ^ 5 := by
    rw [← mul_pow]
    gcongr
    linarith [norm_nonneg z]
  have hbound (n : ℕ) (hn : n ≤ 1) :
      ‖iteratedFDeriv ℝ n f z‖ ≤ 2 ^ (10 : ℕ) * S * ((1 + ‖t‖) ^ 5)⁻¹ := by
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (5, 1))
      (k := 5) le_rfl hn f z
    change (1 + ‖z‖) ^ 5 * ‖iteratedFDeriv ℝ n f z‖ ≤ 2 ^ (5 : ℕ) * S at h
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc
      _ ≤ (2 ^ (5 : ℕ) * (1 + ‖z‖) ^ 5) * ‖iteratedFDeriv ℝ n f z‖ := by
        rw [mul_comm ‖iteratedFDeriv ℝ n f z‖]
        gcongr
      _ = 2 ^ (5 : ℕ) * ((1 + ‖z‖) ^ 5 * ‖iteratedFDeriv ℝ n f z‖) := by ring
      _ ≤ 2 ^ (5 : ℕ) * (2 ^ (5 : ℕ) * S) := by gcongr
      _ = _ := by ring
  exact ⟨by simpa using hbound 0 (by decide),
    by simpa only [norm_iteratedFDeriv_one] using hbound 1 le_rfl⟩

private theorem integrable_affine_products (ν : StationaryErgodicLozengeLaw)
    (k : ℕ+) (f : 𝓢(Plane, ℝ)) (M : PlaneHoneycombMatching) :
    let F : DiagonalPoint → ℝ := fun t => f ((EProd).symm t)
    let Δ (r : ℝ) : DiagonalPoint := (r / (k : ℝ), r / (k : ℝ))
    let C (t : DiagonalPoint) := affineCellHeightV2_1 ν M ((k : ℝ) • t)
    let P := (volume : Measure DiagonalPoint).prod (volume.restrict (Ioc (0 : ℝ) 1))
    Integrable (fun p : DiagonalPoint × ℝ => C (p.1 + Δ p.2) * F p.1) P ∧
    Integrable (fun p : DiagonalPoint × ℝ => C p.1 * F (p.1 - Δ p.2)) P ∧
    Integrable (fun t : DiagonalPoint => C t * F t) ∧
    Integrable (fun t : DiagonalPoint => quantitativeCoordinateChangeG ν M ((k : ℝ) • t) * F t) := by
  dsimp only
  let F := diagonalSchwartz f
  let Δ (r : ℝ) : DiagonalPoint := (r / (k : ℝ), r / (k : ℝ))
  let C (t : DiagonalPoint) := affineCellHeightV2_1 ν M ((k : ℝ) • t)
  let Q := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)
  have : IsFiniteMeasure Q := isFiniteMeasure_restrict.2 (by simp [Real.volume_Ioc])
  let B := 30 + |lozengeOrientationDensity ν 0| + |lozengeOrientationDensity ν 1|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨D, hD, hnear⟩ := schwartz_nearby_bound F
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast k.pos
  have hC : Measurable C := (affineCellHeightV2_1_measurable ν M).comp (by fun_prop)
  have hd (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) : ‖Δ r‖ ≤ 1 := by
    have h : 0 ≤ r / (k : ℝ) := div_nonneg hr.1.le (by linarith)
    simpa only [Δ, Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg h, max_self] using
      (div_le_one (show (0 : ℝ) < k by linarith)).2 (hr.2.trans hk)
  have hgrowth (t z : DiagonalPoint) (hz : ‖z - t‖ ≤ 1) :
      ‖C z‖ ≤ B * ((k : ℝ) + 1) * (1 + ‖t‖) := by
    have hn : ‖z‖ ≤ 1 + ‖t‖ := by
      calc
        ‖z‖ ≤ ‖z - t‖ + ‖t‖ := by simpa using norm_add_le (z - t) t
        _ ≤ _ := by gcongr
    calc
      _ ≤ B * (‖(k : ℝ) • z‖ + 1) := (centered_surface_growth ν M _).trans (by
        gcongr
        exact norm_diagonalFloor_le _)
      _ ≤ _ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ k)]
        rw [mul_assoc]
        gcongr
        nlinarith [norm_nonneg t]
  let K := B * ((k : ℝ) + 1) * D
  let W : DiagonalPoint → ℝ := fun t => K * ((1 + ‖t‖) ^ 3)⁻¹
  have hW : Integrable W := inv_add_norm_cube_integrable.const_mul K
  have hprod (t z y : DiagonalPoint) (hz : ‖z - t‖ ≤ 1) (hy : ‖y - t‖ ≤ 1) :
      ‖C z * F y‖ ≤ W t := by
    rw [norm_mul]
    calc
      _ ≤ (B * ((k : ℝ) + 1) * (1 + ‖t‖)) * (D * ((1 + ‖t‖) ^ 5)⁻¹) :=
        mul_le_mul (hgrowth t z hz) (hnear t y hy).1 (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        dsimp [W, K]
        have h₀ : 0 < 1 + ‖t‖ := by positivity
        field_simp [h₀.ne']
        nlinarith [mul_nonneg (mul_nonneg hB hD) (norm_nonneg t)]
  simp_rw [← diagonalSchwartz_apply]
  change Integrable (fun p : DiagonalPoint × ℝ => C (p.1 + Δ p.2) * F p.1) (volume.prod Q) ∧
    Integrable (fun p : DiagonalPoint × ℝ => C p.1 * F (p.1 - Δ p.2)) (volume.prod Q) ∧
    Integrable (fun t : DiagonalPoint => C t * F t) ∧
    Integrable (fun t : DiagonalPoint => quantitativeCoordinateChangeG ν M ((k : ℝ) • t) * F t)
  have hrQ : ∀ᵐ r ∂Q, r ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hrP : ∀ᵐ p : DiagonalPoint × ℝ ∂volume.prod Q, p.2 ∈ Ioc (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure DiagonalPoint))).ae hrQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (hW.comp_fst Q).mono'
      (((hC.comp (show Measurable (fun p : DiagonalPoint × ℝ => p.1 + Δ p.2) by
        unfold Δ; fun_prop)).mul (F.continuous.measurable.comp measurable_fst)).aestronglyMeasurable)
    filter_upwards [hrP] with p hp
    exact hprod p.1 (p.1 + Δ p.2) p.1 (by simpa using hd p.2 hp) (by simp)
  · apply (hW.comp_fst Q).mono'
      (((hC.comp measurable_fst).mul (F.continuous.measurable.comp
        (show Measurable (fun p : DiagonalPoint × ℝ => p.1 - Δ p.2) by
          unfold Δ; fun_prop))).aestronglyMeasurable)
    filter_upwards [hrP] with p hp
    exact hprod p.1 p.1 (p.1 - Δ p.2) (by simp) (by rw [norm_sub_rev]; simpa [sub_sub_cancel_left, norm_neg] using hd p.2 hp)
  · exact hW.mono' (hC.mul F.continuous.measurable).aestronglyMeasurable
      (Eventually.of_forall fun t => hprod t t t (by simp) (by simp))
  · apply hW.mono' (by
      exact (((centered_surface_continuous ν M).comp (by fun_prop)).mul
        F.continuous).aestronglyMeasurable)
    filter_upwards with t
    have ht : ‖quantitativeCoordinateChangeG ν M ((k : ℝ) • t)‖ ≤
        B * ((k : ℝ) + 1) * (1 + ‖t‖) := by
      refine (centered_surface_growth ν M _).trans ?_
      rw [mul_assoc, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ k)]
      gcongr
      · linarith
      · linarith
    rw [norm_mul]
    refine (mul_le_mul ht (hnear t t (by simp)).1 (norm_nonneg _) (by positivity)).trans ?_
    dsimp [W, K]
    have h₀ : 0 < 1 + ‖t‖ := by positivity
    field_simp [h₀.ne']
    nlinarith [mul_nonneg (mul_nonneg hB hD) (norm_nonneg t)]

/-- For Schwartz tests the change of variables holds at every matching. -/
theorem affinePairingV2_1_eq_testPairing_translateAverage
    (ν : StationaryErgodicLozengeLaw) (k : ℕ+) (f : 𝓢(Plane, ℝ)) (M : PlaneHoneycombMatching) :
    affinePairingV2_1 ν k f M =
      testPairing (hmsosDiagonalHeightLaw ν : Measure _) k (affineTranslateAverageV2_1 k f)
        (matchingHeight M) := by
  exact affinePairingV2_1_eq_testPairing_translateAverage_of_integrable ν k f M
    (integrable_affine_products ν k f M).1 (integrable_affine_products ν k f M).2.1

/-- The spatial surface integral against a Schwartz test exists at every matching. -/
theorem affinePairingV2_1_integrable
    (ν : StationaryErgodicLozengeLaw) (k : ℕ+) (f : 𝓢(Plane, ℝ)) (M : PlaneHoneycombMatching) :
    Integrable (fun t => quantitativeCoordinateChangeG ν M t *
      f ((EProd).symm (coordinateChangeRescale (k : ℝ) t))) := by
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast k.ne_zero
  have hi := (integrable_affine_products ν k f M).2.2.2
  convert hi.comp_smul (inv_ne_zero hk) using 1
  funext t
  have hs : coordinateChangeRescale (k : ℝ) t = ((k : ℝ)⁻¹) • t := by
    ext <;> simp [coordinateChangeRescale, div_eq_mul_inv, mul_comm]
  simp [hs, smul_smul]

/-- The Schwartz and pinned-mode pairings are measurable on the matching law. -/
theorem affinePairingV2_1_measurable
    (ν : StationaryErgodicLozengeLaw) (k : ℕ+) {f : Plane → ℝ} (hf : Continuous f) :
    Measurable (affinePairingV2_1 ν k f) :=
  hmsosDiagonalSurfaceInterpolationPairing_measurable ν _
    (by simpa [Function.comp_def, product_symm_eq] using
      hf.comp hmsosPhysicalProductCoordinateEquiv.symm.continuous) k

end TiltedIsing.V2

end
