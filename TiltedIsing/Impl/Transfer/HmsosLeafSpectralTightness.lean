-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosLeafSpectralVariance
import TiltedIsing.Impl.Transfer.SosPhysicalSobolevSelfRoot
import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeCentering
import TiltedIsing.Impl.Height.LogKernelSpatial
import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeSobolevExtension
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmPatch
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Tactic
/-! # Pinned scalar-spectral height
The actual smooth tests and rectangle modes come from one pinned sample.
The proof of Corollary 5.57 [`cor:height-covariance-limit`] gives the covariance bound and rectangle exhaustion.
-/

public section
namespace TiltedIsing.Impl.Height

open MeasureTheory Filter Topology TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge
open scoped RealInnerProductSpace ContDiff ENNReal BigOperators
private theorem sum_mul_sum_kernel {ι : Type*} (A : Finset ι) (a b : ι → ℝ) :
    (∑ x ∈ A, ∑ y ∈ A, a x * b y) = (∑ x ∈ A, a x) * ∑ y ∈ A, b y := by
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]

private theorem zero_sum_square_eq_increment_kernel {ι : Type*} (A : Finset ι)
    (w g : ι → ℝ) (hw : ∑ x ∈ A, w x = 0) :
    (∑ x ∈ A, w x * g x) ^ 2 =
      -(1 / 2 : ℝ) * ∑ x ∈ A, ∑ y ∈ A, (w x * w y) * (g x - g y) ^ 2 := by
  have h (x y : ι) :
      (w x * w y) * (g x - g y) ^ 2 =
        (w x * g x ^ 2) * w y + w x * (w y * g y ^ 2) -
        (2 * (w x * g x)) * (w y * g y) := by ring
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_mul_sum_kernel A (fun x => w x * g x ^ 2) w,
    sum_mul_sum_kernel A w (fun y => w y * g y ^ 2),
    sum_mul_sum_kernel A (fun x => 2 * (w x * g x)) (fun y => w y * g y)]
  rw [← Finset.mul_sum]
  simp only [hw, mul_zero, zero_mul, add_zero, zero_sub]
  ring

/-- The two site-variance terms cancel in the finite zero-sum test (the proof of Corollary 5.57 [`cor:height-covariance-limit`]). -/
theorem centeredHeightTestVariance_eq_incrementKernel_of_zeroSum
    (μ : Measure (ℤ × ℤ → ℤ)) (g : (ℤ × ℤ) → (ℤ × ℤ → ℤ) → ℝ)
    (A : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) (hw : ∑ x ∈ A, w x = 0)
    (hinc : ∀ x y, Integrable (fun h => (g x h - g y h) ^ 2) μ) :
    (∫ h, (∑ x ∈ A, w x * g x h) ^ 2 ∂μ) =
      -(1 / 2 : ℝ) * ∑ x ∈ A, ∑ y ∈ A, (w x * w y) *
        ∫ h, (g x h - g y h) ^ 2 ∂μ := by
  simp_rw [zero_sum_square_eq_increment_kernel A w _ hw]
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]
    · exact fun y _ => (hinc x y).const_mul _
  · exact fun x _ => integrable_finsetSum _ fun y _ => (hinc x y).const_mul _

noncomputable section
local notation "Plane" => HeightTestPlane
local notation "Height" => (ℤ × ℤ → ℤ)
private def cellHeight (μ : ProbabilityMeasure Height) (k : ℕ+) (h : Height) (u : Plane) : ℝ :=
  coefficientRgCenteredHeight μ (heightSpectralCellSite k u) h

private theorem measurable_cellHeight (μ : ProbabilityMeasure Height) (k : ℕ+) (h : Height) :
    Measurable (cellHeight μ k h) :=
  (measurable_of_countable fun x => coefficientRgCenteredHeight μ x h).comp
    (measurable_heightSpectralCellSite k)

private theorem finite_cellSites_on_compact (k : ℕ+) (K : Set Plane) (hK : IsCompact K) :
    ∃ A : Finset (ℤ × ℤ), ∀ u ∈ K, heightSpectralCellSite k u ∈ A := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨N, hN⟩ := exists_nat_gt (((k : ℕ) : ℝ) * max 0 R + 1)
  let J := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let A := J ×ˢ J
  refine ⟨A, fun u hu => ?_⟩
  have hk : 0 < ((k : ℕ) : ℝ) := by exact_mod_cast k.property
  have hsite (i : Fin 2) : ⌊u i * ((k : ℕ) : ℝ)⌋ ∈ J := by
    have hi : |u i| ≤ max 0 R := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le u i).trans ((hR u hu).trans (le_max_right _ _))
    have hu₁ := mul_le_mul_of_nonneg_right (abs_le.mp hi).1 hk.le
    have hu₂ := mul_le_mul_of_nonneg_right (abs_le.mp hi).2 hk.le
    have hl := Int.lt_floor_add_one (u i * ((k : ℕ) : ℝ))
    have hh := Int.floor_le (u i * ((k : ℕ) : ℝ))
    apply Finset.mem_Icc.mpr
    constructor
    · have h : -(N : ℝ) ≤ (⌊u i * ((k : ℕ) : ℝ)⌋ : ℝ) := by linarith
      exact_mod_cast h
    · have h : (⌊u i * ((k : ℕ) : ℝ)⌋ : ℝ) ≤ N := by linarith
      exact_mod_cast h
  exact Finset.mem_product.mpr ⟨hsite 0, hsite 1⟩

private theorem cellHeight_bounded_on_compact (μ : ProbabilityMeasure Height) (k : ℕ+) (h : Height)
    (K : Set Plane) (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ K, ‖cellHeight μ k h u‖ ≤ B := by
  obtain ⟨A, hA⟩ := finite_cellSites_on_compact k K hK
  refine ⟨∑ x ∈ A, ‖coefficientRgCenteredHeight μ x h‖,
    Finset.sum_nonneg (fun _ _ => norm_nonneg _), fun u hu => ?_⟩
  exact Finset.single_le_sum (f := fun x => ‖coefficientRgCenteredHeight μ x h‖)
    (fun _ _ => norm_nonneg _) (hA u hu)
private theorem integrable_cellHeight_test (μ : ProbabilityMeasure Height) (k : ℕ+) (h : Height)
    (F : Plane → ℝ) (hF : Integrable F) (hFc : HasCompactSupport F) :
    Integrable (fun u => cellHeight μ k h u * F u) := by
  obtain ⟨B, hB, hbound⟩ := cellHeight_bounded_on_compact μ k h (tsupport F) hFc.isCompact
  apply (hF.norm.const_mul B).mono'
    ((measurable_cellHeight μ k h).aestronglyMeasurable.mul hF.aestronglyMeasurable)
  filter_upwards with u
  change ‖cellHeight μ k h u * F u‖ ≤ B * ‖F u‖
  by_cases hu : u ∈ tsupport F
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hbound u hu) (norm_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport hu]

private theorem integral_cellHeight_test (μ : ProbabilityMeasure Height) (k : ℕ+) (h : Height)
    (F : Plane → ℝ) (hF : Integrable F) (hFc : HasCompactSupport F) :
    (∫ u, cellHeight μ k h u * F u) = TiltedIsing.testPairing (μ : Measure Height) k F h := by
  have hh := integral_heightSpectralCellSite k F (fun x => coefficientRgCenteredHeight μ x h)
    (integrable_cellHeight_test μ k h F hF hFc)
  change _ = ∑' x, coefficientRgCenteredHeight μ x h * ∫ u in hmsosTestCell k x, F u
  simpa only [cellHeight, smul_eq_mul, heightTestCell_eq_hmsosTestCell] using hh

private def pinnedCellHeight (μ : ProbabilityMeasure Height) (k : ℕ+) (h : Height)
    (η : HmsosUnitTest) (u : Plane) : ℝ :=
  cellHeight μ k h u - TiltedIsing.testPairing (μ : Measure Height) k η.1.1 h

private theorem integral_pinnedCellHeight_test (μ : ProbabilityMeasure Height) (k : ℕ+) (h : Height)
    (η : HmsosUnitTest) (F : Plane → ℝ) (hF : Integrable F) (hFc : HasCompactSupport F) :
    (∫ u, pinnedCellHeight μ k h η u * F u) =
      TiltedIsing.testPairing (μ : Measure Height) k F h -
        (∫ u, F u) * TiltedIsing.testPairing (μ : Measure Height) k η.1.1 h := by
  unfold pinnedCellHeight
  simp only [sub_mul]
  rw [integral_sub (integrable_cellHeight_test μ k h F hF hFc) (hF.const_mul _),
    integral_const_mul, integral_cellHeight_test μ k h F hF hFc, mul_comm (∫ u, F u)]

private def fromProduct : (ℝ × ℝ) → Plane :=
  coordinateChangeEuclideanProductMeasurableEquiv.symm

private theorem continuous_fromProduct : Continuous fromProduct := by
  change Continuous (fun z : ℝ × ℝ => WithLp.toLp 2 ![z.1, z.2])
  fun_prop

private theorem fromProduct_coords (z : ℝ × ℝ) : ((fromProduct z) 0, (fromProduct z) 1) = z := by
  rfl

private theorem integral_fromProduct (G : Plane → ℝ) :
    (∫ z, G (fromProduct z)) = ∫ u, G u :=
  coordinateChangeEuclideanProduct_measurePreserving.symm.integral_comp
    coordinateChangeEuclideanProductMeasurableEquiv.symm.measurableEmbedding G

private theorem memLp_pinnedRectangle (μ : ProbabilityMeasure Height) (k : ℕ+) (h : Height)
    (η : HmsosUnitTest) (U : CorrectionRectangle) :
    MemLp (fun z => pinnedCellHeight μ k h η (fromProduct z)) 2 U.measure := by
  let S := Set.Icc U.lower.1 U.upper.1 ×ˢ Set.Icc U.lower.2 U.upper.2
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hSK : IsCompact (fromProduct '' S) := hS.image continuous_fromProduct
  obtain ⟨B, hB, hbound⟩ := cellHeight_bounded_on_compact μ k h _ hSK
  have hm : Measurable (pinnedCellHeight μ k h η) :=
    (measurable_cellHeight μ k h).sub measurable_const
  refine MemLp.of_bound (hm.comp continuous_fromProduct.measurable).aestronglyMeasurable
    (B + ‖TiltedIsing.testPairing (μ : Measure Height) k η.1.1 h‖) ?_
  filter_upwards [ae_restrict_mem (μ := volume) U.measurableSet_window] with z hz
  have hz' : z ∈ S := ⟨⟨hz.1.1.le, hz.1.2⟩, ⟨hz.2.1.le, hz.2.2⟩⟩
  exact (norm_sub_le _ _).trans (add_le_add_left (hbound _ ⟨z, hz', rfl⟩) _)

private theorem integral_pinnedRectangle_mode (μ : ProbabilityMeasure Height) (k : ℕ+) (h : Height)
    (η : HmsosUnitTest) (U : CorrectionRectangle) (j : ℕ × ℕ) :
    (∫ z, U.sineMode j z * pinnedCellHeight μ k h η (fromProduct z) ∂U.measure) =
      ∫ u, pinnedCellHeight μ k h η u * hmsosRectangleSineTest U j u := by
  rw [← integral_fromProduct]
  unfold hmsosRectangleSineTest CorrectionRectangle.measure
  simp_rw [fromProduct_coords]
  have he (z : ℝ × ℝ) :
      pinnedCellHeight μ k h η (fromProduct z) * U.window.indicator (U.sineMode j) z =
        U.window.indicator (fun v => U.sineMode j v * pinnedCellHeight μ k h η (fromProduct v)) z := by
    by_cases hz : z ∈ U.window <;> simp [hz, mul_comm]
  simp_rw [he]
  rw [integral_indicator U.measurableSet_window]

/-- The pinned cell sample and its coefficients in the complete Dirichlet sine basis. -/
def pinnedHeightSobolevRealization (μ : ProbabilityMeasure Height) (k : ℕ+)
    (η : HmsosUnitTest) (s : ℝ) (hs : 0 ≤ s) (h : Height) :
    HmsosLocalSobolevField s η := by
  let H (U : CorrectionRectangle) := (memLp_pinnedRectangle μ k h η U).toLp _
  apply HmsosLocalSobolevField.mk
    (fun f => ∫ u, pinnedCellHeight μ k h η u * f.1 u)
    (fun U => hmsosRectangleSobolevOfL2 U s hs (H U))
  · rw [integral_pinnedCellHeight_test μ k h η η.1.1
      (η.1.2.1.continuous.integrable_of_hasCompactSupport η.1.2.2) η.1.2.2, η.2, one_mul, sub_self]
  intro U f hsup
  have hfc : Continuous (hmsosTestOnProduct f) := f.2.1.continuous.comp continuous_fromProduct
  let hF : MemLp (hmsosTestOnProduct f) 2 U.measure :=
    (hfc.memLp_of_hasCompactSupport (f.2.2.comp_homeomorph
      ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans
        (LinearEquiv.finTwoArrow ℝ ℝ)).toContinuousLinearEquiv.toHomeomorph.symm)).restrict _
  let F := hF.toLp _
  have hcoeff (j : ℕ × ℕ) : U.sineBasis.repr F j = hmsosTestSineCoefficient U f j := by
    rw [U.sineBasis_repr]
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp] with z hz
    rw [hz]
  have he := U.sineBasis.hasSum_inner_mul_inner (H U) F
  simp only [← U.sineBasis.repr_apply_apply] at he
  have heq : (fun j => inner ℝ (H U) (U.sineBasis j) * U.sineBasis.repr F j) =
      fun j => HmsosRectangleSobolevField.coefficient (hmsosRectangleSobolevOfL2 U s hs (H U)) j *
        hmsosTestSineCoefficient U f j := by
    funext j
    rw [real_inner_comm, ← U.sineBasis.repr_apply_apply, hcoeff,
      hmsosRectangleSobolevOfL2_coefficient, U.sineBasis_repr]
  rw [heq] at he
  refine ⟨he.summable, ?_⟩
  rw [he.tsum_eq, L2.inner_def]
  have hint : (∫ z, inner ℝ (H U z) (F z) ∂U.measure) =
      ∫ z, pinnedCellHeight μ k h η (fromProduct z) * hmsosTestOnProduct f z ∂U.measure := by
    apply integral_congr_ae
    filter_upwards [(memLp_pinnedRectangle μ k h η U).coeFn_toLp, hF.coeFn_toLp] with z hz₁ hz₂
    rw [show H U z = _ from hz₁, show F z = _ from hz₂]
    simp [mul_comm]
  rw [hint, ← integral_fromProduct]
  unfold CorrectionRectangle.measure
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
    have hnot : z ∉ tsupport (hmsosTestOnProduct f) :=
      fun hmem => hz (interior_subset (hsup hmem))
    have hfz : hmsosTestOnProduct f z = 0 := image_eq_zero_of_notMem_tsupport hnot
    exact mul_eq_zero_of_right _ hfz)).symm

/-- Every rectangle coordinate is the spectral image of one locally square-integrable pinned sample. -/
theorem pinnedHeightSobolevRealization_asL2 (μ : ProbabilityMeasure Height) (k : ℕ+)
    (η : HmsosUnitTest) (h : Height) :
    ∃ f : ℝ × ℝ → ℝ, ∀ U : CorrectionRectangle, ∃ hf : MemLp f 2 U.measure,
      ∀ (s : ℝ) (hs : 0 ≤ s), (pinnedHeightSobolevRealization μ k η s hs h).rectangle U =
        hmsosRectangleSobolevOfL2 U s hs (hf.toLp f) :=
  ⟨fun z => pinnedCellHeight μ k h η (fromProduct z), fun U =>
    ⟨memLp_pinnedRectangle μ k h η U, fun _ _ => rfl⟩⟩
/-- Both the smooth and rectangle observations belong to the same pinned
realization of the frozen exact cell pairing. -/
theorem pinnedHeightSobolevRealization_realizes (μ : ProbabilityMeasure Height) (k : ℕ+)
    (η : HmsosUnitTest) (s : ℝ) (hs : 0 ≤ s) (h : Height) :
    HmsosRealizesTestPairing (μ : Measure Height) k h (pinnedHeightSobolevRealization μ k η s hs h) := by
  refine ⟨fun f => integral_pinnedCellHeight_test μ k h η f.1
    (f.2.1.continuous.integrable_of_hasCompactSupport f.2.2) f.2.2, fun U j => ?_⟩
  change HmsosRectangleSobolevField.coefficient
    (hmsosRectangleSobolevOfL2 U s hs ((memLp_pinnedRectangle μ k h η U).toLp _)) j = _
  rw [hmsosRectangleSobolevOfL2_coefficient]
  have he :
      (∫ z, U.sineMode j z * (memLp_pinnedRectangle μ k h η U).toLp _ z ∂U.measure) =
        ∫ z, U.sineMode j z * pinnedCellHeight μ k h η (fromProduct z) ∂U.measure := by
    apply integral_congr_ae
    filter_upwards [(memLp_pinnedRectangle μ k h η U).coeFn_toLp] with z hz
    rw [hz]
  rw [he, integral_pinnedRectangle_mode]
  exact integral_pinnedCellHeight_test μ k h η _ (hmsosRectangleSineTest_integrable U j)
    (hmsosRectangleSineTest_hasCompactSupport U j)

/-- Measurability in the joint field topology, including the rectangle
observations. -/
theorem measurable_pinnedHeightSobolevRealization (μ : ProbabilityMeasure Height) (k : ℕ+)
    (η : HmsosUnitTest) (s : ℝ) (hs : 0 ≤ s) :
    Measurable (pinnedHeightSobolevRealization μ k η s hs) :=
  (hmsosRealizesTestPairing_continuous _ (pinnedHeightSobolevRealization_realizes μ k η s hs)).measurable

private def latticePosition (x : ℤ × ℤ) : Plane :=
  WithLp.toLp 2 ![(x.1 : ℝ), (x.2 : ℝ)]

private theorem latticePosition_sub (x y : ℤ × ℤ) :
    latticePosition (x - y) = latticePosition x - latticePosition y := by
  ext i
  fin_cases i <;> simp [latticePosition, Int.cast_sub]

private theorem cellPosition_rounding_bound (k : ℕ+) (u : Plane) :
    ‖latticePosition (heightSpectralCellSite k u) - (((k : ℕ) : ℝ) • u)‖ ≤ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h (i : Fin 2) :
      |(latticePosition (heightSpectralCellSite k u) - (((k : ℕ) : ℝ) • u)) i| ≤ 1 := by
    have h₁ := Int.floor_le (u i * ((k : ℕ) : ℝ))
    have h₂ := Int.lt_floor_add_one (u i * ((k : ℕ) : ℝ))
    have he : (latticePosition (heightSpectralCellSite k u) - (((k : ℕ) : ℝ) • u)) i =
        (⌊u i * ((k : ℕ) : ℝ)⌋ : ℝ) - u i * ((k : ℕ) : ℝ) := by
      fin_cases i <;> simp [latticePosition, heightSpectralCellSite, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, mul_comm]
    rw [he]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith only [sq_abs (((latticePosition (heightSpectralCellSite k u) -
    (((k : ℕ) : ℝ) • u)) 0)),
    sq_abs (((latticePosition (heightSpectralCellSite k u) - (((k : ℕ) : ℝ) • u)) 1)),
    (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 (h 0), (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 (h 1)]

private theorem scaledCellDistance_log_bound (Ld : Plane ≃ₗ[ℝ] Plane) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ+, ∀ u v : Plane,
      |Real.log (2 + ‖Ld (latticePosition (heightSpectralCellSite k u - heightSpectralCellSite k v))‖) -
        Real.log ((k : ℕ) : ℝ) - Real.log (‖u - v‖ + (((k : ℕ) : ℝ)⁻¹))| ≤ C := by
  let A := ‖(Ld.toContinuousLinearEquiv : Plane →L[ℝ] Plane)‖
  let B := ‖(Ld.symm.toContinuousLinearEquiv : Plane →L[ℝ] Plane)‖
  have hA : 0 ≤ A := norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  let M := 7 * (1 + A + B)
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hM' : 0 < M := zero_lt_one.trans_le hM
  refine ⟨Real.log M, Real.log_nonneg hM, fun k u v => ?_⟩
  let K : ℝ := ((k : ℕ) : ℝ)
  have hK : 0 < K := by dsimp [K]; exact_mod_cast k.property
  let X := latticePosition (heightSpectralCellSite k u - heightSpectralCellSite k v)
  let Y := K • (u - v)
  have hXY : ‖X - Y‖ ≤ 4 := by
    have he : X - Y = (latticePosition (heightSpectralCellSite k u) - K • u) -
        (latticePosition (heightSpectralCellSite k v) - K • v) := by
      dsimp [X, Y]
      rw [latticePosition_sub, smul_sub]
      abel
    rw [he]
    have hsum := add_le_add (cellPosition_rounding_bound k u) (cellPosition_rounding_bound k v)
    exact (norm_sub_le _ _).trans (by simpa only [show (2 : ℝ) + 2 = 4 by norm_num] using hsum)
  have hx : ‖X‖ ≤ K * ‖u - v‖ + 4 := by
    have h := norm_add_le (X - Y) Y
    rw [sub_add_cancel] at h
    have hy : ‖Y‖ = K * ‖u - v‖ := by simp [Y, norm_smul, abs_of_pos hK]
    linarith
  have hy : K * ‖u - v‖ ≤ ‖X‖ + 4 := by
    have h := norm_sub_le X (X - Y)
    have he : X - (X - Y) = Y := by abel
    rw [he, show ‖Y‖ = K * ‖u - v‖ by simp [Y, norm_smul, abs_of_pos hK]] at h
    linarith
  have ha : ‖Ld X‖ ≤ A * ‖X‖ :=
    (Ld.toContinuousLinearEquiv : Plane →L[ℝ] Plane).le_opNorm X
  have hb : ‖X‖ ≤ B * ‖Ld X‖ := by
    have hh := (Ld.symm.toContinuousLinearEquiv : Plane →L[ℝ] Plane).le_opNorm (Ld X)
    change ‖Ld.symm (Ld X)‖ ≤ B * ‖Ld X‖ at hh
    rwa [LinearEquiv.symm_apply_apply] at hh
  let d := ‖u - v‖ + K⁻¹
  let l := (2 + ‖Ld X‖) / K
  have hd : 0 < d := add_pos_of_nonneg_of_pos (norm_nonneg _) (inv_pos.mpr hK)
  have hl : 0 < l := div_pos (by positivity) hK
  have he : K * d = K * ‖u - v‖ + 1 := by
    dsimp [d]
    rw [mul_add, mul_inv_cancel₀ hK.ne']
  have h₁ : l ≤ M * d := by
    apply (div_le_iff₀ hK).mpr
    rw [mul_right_comm, mul_assoc, he]
    have h₁ := mul_le_mul_of_nonneg_left hx hA
    have h₂ := mul_nonneg (show 0 ≤ M - A by dsimp [M]; linarith)
      (norm_nonneg (u - v))
    have h₃ := mul_nonneg h₂ hK.le
    dsimp [M] at h₃ ⊢
    nlinarith only [h₁, ha, h₃, hA, hB]
  have h₂ : d ≤ M * l := by
    apply (mul_le_mul_iff_right₀ hK).mp
    rw [he]
    have hML : K * (M * l) = M * (2 + ‖Ld X‖) := by
      dsimp [l]
      rw [mul_comm K, mul_assoc, div_mul_cancel₀ _ hK.ne']
    rw [hML]
    have hh := mul_nonneg (show 0 ≤ M - B by dsimp [M]; linarith) (norm_nonneg (Ld X))
    dsimp [M] at hh ⊢
    nlinarith only [hy, hb, hh, hA, hB]
  change |Real.log (2 + ‖Ld X‖) - Real.log K - Real.log d| ≤ _
  rw [← Real.log_div (by positivity) hK.ne']
  change |Real.log l - Real.log d| ≤ _
  have ha₁ := Real.log_le_log hl h₁
  have ha₂ := Real.log_le_log hd h₂
  rw [Real.log_mul hM'.ne' hd.ne'] at ha₁
  rw [Real.log_mul hM'.ne' hl.ne'] at ha₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The unpinned increment kernel after removing the common logarithm
has a fixed locally integrable logarithmic envelope off the diagonal.
Every zero-total cell test cancels the removed constant. -/
theorem scaledHeightVariogram_log_bound_of_logHeightVariance
    (μ : ProbabilityMeasure Height) (aStar : ℝ) (ha : 0 ≤ aStar)
    (AD Ld : Plane ≃ₗ[ℝ] Plane) (hvar : CoefficientRgLogHeightVariance μ aStar AD Ld)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ+, ∀ u v : Plane, u ≠ v → ‖u - v‖ ≤ R →
      |(∫ h, (coefficientRgCenteredHeight μ (heightSpectralCellSite k u -
          heightSpectralCellSite k v) h) ^ 2 ∂(μ : Measure Height)) -
        (aStar / (Real.pi * |LinearMap.det AD.toLinearMap|)) * Real.log ((k : ℕ) : ℝ)| ≤
        C + (aStar / (Real.pi * |LinearMap.det AD.toLinearMap|)) * |Real.log ‖u - v‖| := by
  obtain ⟨B, hB, hvar⟩ := hvar
  obtain ⟨D, hD, hdist⟩ := scaledCellDistance_log_bound Ld
  let A := aStar / (Real.pi * |LinearMap.det AD.toLinearMap|)
  have hA : 0 ≤ A := div_nonneg ha (mul_nonneg Real.pi_pos.le (abs_nonneg _))
  have hlog₀ : 0 ≤ Real.log (R + 1) := Real.log_nonneg (by linarith)
  refine ⟨B + A * (D + Real.log (R + 1)),
    add_nonneg hB.le (mul_nonneg hA (add_nonneg hD hlog₀)), fun k u v hne huv => ?_⟩
  let K : ℝ := ((k : ℕ) : ℝ)
  have hK : 1 ≤ K := by dsimp [K]; exact_mod_cast k.property
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  let x := heightSpectralCellSite k u - heightSpectralCellSite k v
  let l := Real.log (2 + ‖Ld (latticePosition x)‖)
  let d := ‖u - v‖ + K⁻¹
  have hd₀ : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hd : 0 < d := add_pos_of_pos_of_nonneg hd₀ (inv_nonneg.mpr hK₀.le)
  have hlog :
      |Real.log d| ≤ |Real.log ‖u - v‖| + Real.log (R + 1) := by
    have h₁ := Real.log_le_log hd₀ (le_add_of_nonneg_right (inv_nonneg.mpr hK₀.le))
    have h₂ := Real.log_le_log hd (add_le_add huv (inv_le_one_of_one_le₀ hK))
    have h₃ := neg_abs_le (Real.log ‖u - v‖)
    have h₄ := Real.log_nonneg (show 1 ≤ R + 1 by linarith)
    change Real.log ‖u - v‖ ≤ Real.log d at h₁
    exact abs_le.mpr ⟨by linarith, by linarith [abs_nonneg (Real.log ‖u - v‖)]⟩
  have hh : |l - Real.log K| ≤ D + (|Real.log ‖u - v‖| + Real.log (R + 1)) := by
    rw [show l - Real.log K = (l - Real.log K - Real.log d) + Real.log d by ring]
    exact (abs_add_le _ _).trans (add_le_add (hdist k u v) hlog)
  have hv := (hvar x).2
  have hl : (fun i : Fin 2 => if i = 0 then (x.1 : ℝ) else (x.2 : ℝ)) =
      ![(x.1 : ℝ), (x.2 : ℝ)] := by
    funext i
    fin_cases i <;> rfl
  rw [hl] at hv
  let V := ∫ h, (coefficientRgCenteredHeight μ x h) ^ 2 ∂(μ : Measure Height)
  change |V - A * Real.log K| ≤ _
  rw [show V - A * Real.log K = (V - A * l) + A * (l - Real.log K) by ring]
  calc
    _ ≤ |V - A * l| + A * |l - Real.log K| := by
      simpa only [abs_mul, abs_of_nonneg hA] using abs_add_le (V - A * l) (A * (l - Real.log K))
    _ ≤ B + A * (D + (|Real.log ‖u - v‖| + Real.log (R + 1))) :=
      add_le_add hv (mul_le_mul_of_nonneg_left hh hA)
    _ = _ := by ring

private theorem pinnedHeightRectangleCenteredTest
    (μ : ProbabilityMeasure Height) (k : ℕ+) (η : HmsosUnitTest) (s : ℝ) (hs : 0 ≤ s)
    (U : CorrectionRectangle) (j : ℕ × ℕ) :
    let F := hmsosCenteredObservationTest η (.inr (U, j))
    Integrable F ∧ HasCompactSupport F ∧ (∫ u, F u) = 0 ∧
      ∀ h, HmsosRectangleSobolevField.coefficient
        ((pinnedHeightSobolevRealization μ k η s hs h).rectangle U) j =
        TiltedIsing.testPairing (μ : Measure Height) k F h := by
  let f := hmsosRectangleSineTest U j
  let F := hmsosCenteredObservationTest η (.inr (U, j))
  let I := ∫ u, f u
  have hη : Integrable η.1.1 volume :=
    η.1.2.1.continuous.integrable_of_hasCompactSupport η.1.2.2
  have hf := hmsosRectangleSineTest_integrable U j
  have hfc := hmsosRectangleSineTest_hasCompactSupport U j
  have hF : Integrable F volume := hf.sub (hη.const_mul I)
  have hFc : HasCompactSupport F := hfc.sub (η.1.2.2.mul_left (f := fun _ : Plane => I))
  have hF₀ : ∫ u, F u = 0 := by
    change (∫ u, f u - I * η.1.1 u) = 0
    rw [integral_sub hf (hη.const_mul I), integral_const_mul, η.2, mul_one, sub_self]
  have hcoeff (h : Height) :
      HmsosRectangleSobolevField.coefficient
        ((pinnedHeightSobolevRealization μ k η s hs h).rectangle U) j =
      TiltedIsing.testPairing (μ : Measure Height) k F h := by
    rw [(pinnedHeightSobolevRealization_realizes μ k η s hs h).2 U j]
    rw [← integral_cellHeight_test μ k h F hF hFc,
      ← integral_cellHeight_test μ k h f hf hfc,
      ← integral_cellHeight_test μ k h η.1.1 hη η.1.2.2]
    have he (u : Plane) : cellHeight μ k h u * F u =
        cellHeight μ k h u * f u - I * (cellHeight μ k h u * η.1.1 u) := by
      dsimp [F, hmsosCenteredObservationTest, hmsosFieldObservationFunction, I, f]
      ring
    simp_rw [he]
    rw [integral_sub (integrable_cellHeight_test μ k h f hf hfc)
      ((integrable_cellHeight_test μ k h η.1.1 hη η.1.2.2).const_mul I),
      integral_const_mul]
  exact ⟨hF, hFc, hF₀, hcoeff⟩
private theorem logNormSq_integrableOn_ball (R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun z : Plane => (Real.log ‖z‖) ^ 2) (Metric.ball 0 R) := by
  have hinv : IntegrableOn (fun z : Plane => ‖z‖⁻¹) (Metric.ball 0 R) := by
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1)
      (by simp [HeightTestPlane]) (by simp [HeightTestPlane])
    · exact ae_of_all _ fun z => by simp [Real.rpow_neg_one]
    · exact (measurable_norm.inv).aestronglyMeasurable
  have hc : IntegrableOn (fun _ : Plane => R ^ 2) (Metric.ball 0 R) :=
    integrableOn_const (measure_ball_lt_top (μ := volume)).ne
  refine (hc.add (hinv.const_mul 4)).mono'
    ((Real.measurable_log.comp measurable_norm).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_ball (x := (0 : Plane)) (ε := R))]
    with z hz
  have hzR : ‖z‖ ≤ R := by
    simpa only [Metric.mem_ball, dist_zero_right] using (show dist z 0 < R from hz).le
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  rcases le_or_gt 0 (Real.log ‖z‖) with hlog | hlog
  · exact ((sq_le_sq₀ hlog hR.le).mpr ((Real.log_le_self (norm_nonneg z)).trans hzR)).trans
      (le_add_of_nonneg_right (by positivity))
  · have hp := Real.neg_rpow_div_le_log (norm_nonneg z) (show 0 < (1 / 2 : ℝ) by norm_num)
    have hbound : -Real.log ‖z‖ ≤ 2 * ‖z‖ ^ (-(1 / 2) : ℝ) := by linarith
    have hs := (sq_le_sq₀ (by linarith : 0 ≤ -Real.log ‖z‖)
      (by positivity : 0 ≤ 2 * ‖z‖ ^ (-(1 / 2) : ℝ))).mpr hbound
    rw [neg_sq, mul_pow, ← Real.rpow_mul_natCast (norm_nonneg z),
      show (-(1 / 2) : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one] at hs
    norm_num at hs
    exact hs.trans (le_add_of_nonneg_left (sq_nonneg R))

/-- The log-subtracted variogram also has a uniform square-integrable
row on bounded balls. The stronger estimate is available for an
energy argument at Sobolev order one. See the proof of Corollary 5.57 [`cor:height-covariance-limit`]. -/
theorem scaledHeightVariogram_squareRowBound_of_logHeightVariance
    (μ : ProbabilityMeasure Height) (aStar : ℝ) (ha : 0 ≤ aStar)
    (AD Ld : Plane ≃ₗ[ℝ] Plane) (hvar : CoefficientRgLogHeightVariance μ aStar AD Ld)
    (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ+, ∀ u ∈ Metric.ball (0 : Plane) R,
      let K (v : Plane) :=
        (∫ h, (coefficientRgCenteredHeight μ (heightSpectralCellSite k u -
          heightSpectralCellSite k v) h) ^ 2 ∂(μ : Measure Height)) -
        (aStar / (Real.pi * |LinearMap.det AD.toLinearMap|)) * Real.log ((k : ℕ) : ℝ)
      IntegrableOn (fun v => (K v) ^ 2) (Metric.ball 0 R) ∧
        (∫ v in Metric.ball 0 R, (K v) ^ 2) ≤ C := by
  obtain ⟨C, hC, hlog⟩ := scaledHeightVariogram_log_bound_of_logHeightVariance
    μ aStar ha AD Ld hvar (2 * R) (by positivity)
  let S := Metric.ball (0 : Plane) R
  let A := aStar / (Real.pi * |LinearMap.det AD.toLinearMap|)
  have hA : 0 ≤ A := by positivity
  let L := (Metric.ball (0 : Plane) (2 * R)).indicator (fun p => (Real.log ‖p‖) ^ 2)
  have hL : Integrable L :=
    (logNormSq_integrableOn_ball (2 * R) (by positivity)).integrable_indicator measurableSet_ball
  have hL₀ (p : Plane) : 0 ≤ L p := Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  refine ⟨(∫ _ in S, 2 * C ^ 2) + (2 * A ^ 2) * ∫ p, L p,
    add_nonneg (integral_nonneg (fun _ => by positivity))
      (mul_nonneg (by positivity) (integral_nonneg hL₀)), fun k u hu => ?_⟩
  dsimp only
  let K (v : Plane) :=
    (∫ h, (coefficientRgCenteredHeight μ (heightSpectralCellSite k u -
      heightSpectralCellSite k v) h) ^ 2 ∂(μ : Measure Height)) -
    A * Real.log ((k : ℕ) : ℝ)
  change IntegrableOn (fun v => (K v) ^ 2) S ∧ (∫ v in S, (K v) ^ 2) ≤ _
  have hK : Measurable K := by
    apply Measurable.sub _ measurable_const
    exact (measurable_of_countable (fun x : ℤ × ℤ =>
      ∫ h, (coefficientRgCenteredHeight μ x h) ^ 2 ∂(μ : Measure Height))).comp
      (measurable_const.sub (measurable_heightSpectralCellSite k))
  have hmp := (volume : Measure Plane).measurePreserving_sub_left u
  have hshift : Integrable (fun v => L (u - v)) := hmp.integrable_comp_of_integrable hL
  have hc : IntegrableOn (fun _ : Plane => 2 * C ^ 2) S :=
    integrableOn_const (measure_ball_lt_top (μ := volume)).ne
  have hupr := hc.add (hshift.const_mul (2 * A ^ 2)).integrableOn
  have hne : ∀ᵐ v : Plane ∂volume.restrict S, v ≠ u := ae_restrict_of_ae (by simp [ae_iff])
  have hmajor : ∀ᵐ v ∂volume.restrict S, (K v) ^ 2 ≤ 2 * C ^ 2 + 2 * A ^ 2 * L (u - v) := by
    filter_upwards [ae_restrict_mem measurableSet_ball, hne] with v hv hne
    have hd : ‖u - v‖ < 2 * R := by
      have huR : ‖u‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hu
      have hvR : ‖v‖ < R := by simpa [S, Metric.mem_ball, dist_zero_right] using hv
      exact (norm_sub_le _ _).trans_lt (by linarith)
    have hm : u - v ∈ Metric.ball (0 : Plane) (2 * R) := by
      simpa [Metric.mem_ball, dist_zero_right] using hd
    rw [show L (u - v) = (Real.log ‖u - v‖) ^ 2 from Set.indicator_of_mem hm _]
    have hh : |K v| ≤ C + A * |Real.log ‖u - v‖| := hlog k u v hne.symm hd.le
    have hs := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ C + A * |Real.log ‖u - v‖|)).mpr hh
    rw [sq_abs] at hs
    nlinarith only [hs, sq_nonneg (C - A * |Real.log ‖u - v‖|), sq_abs (Real.log ‖u - v‖)]
  have hi : IntegrableOn (fun v => (K v) ^ 2) S := hupr.mono'
    (hK.pow_const 2).aestronglyMeasurable
    (hmajor.mono fun v hv => by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨hi, (integral_mono_ae hi hupr hmajor).trans ?_⟩
  change (∫ v in S, 2 * C ^ 2 + (2 * A ^ 2) * L (u - v)) ≤ _
  rw [integral_add hc (hshift.const_mul _).integrableOn]
  apply add_le_add_right
  rw [integral_const_mul (2 * A ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hchange : (∫ v, L (u - v)) = ∫ p, L p :=
    hmp.integral_comp ((MeasurableEquiv.neg Plane).trans
      (MeasurableEquiv.addLeft u)).measurableEmbedding L
  rw [← hchange]
  exact setIntegral_le_integral hshift (ae_of_all _ fun v => hL₀ _)

/-- Schur row bound for the variogram after subtracting the common logarithm. -/
theorem scaledHeightVariogram_rowBound_of_logHeightVariance
    (μ : ProbabilityMeasure Height) (aStar : ℝ) (ha : 0 ≤ aStar)
    (AD Ld : Plane ≃ₗ[ℝ] Plane) (hvar : CoefficientRgLogHeightVariance μ aStar AD Ld)
    (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ+, ∀ u ∈ Metric.ball (0 : Plane) R,
      let K (v : Plane) :=
        (∫ h, (coefficientRgCenteredHeight μ (heightSpectralCellSite k u -
          heightSpectralCellSite k v) h) ^ 2 ∂(μ : Measure Height)) -
        (aStar / (Real.pi * |LinearMap.det AD.toLinearMap|)) * Real.log ((k : ℕ) : ℝ)
      IntegrableOn K (Metric.ball 0 R) ∧
        (∫ v in Metric.ball 0 R, ‖K v‖) ≤ C := by
  obtain ⟨B, hB, hsq⟩ :=
    scaledHeightVariogram_squareRowBound_of_logHeightVariance μ aStar ha AD Ld hvar R hR
  let S := Metric.ball (0 : Plane) R
  let ν := (volume : Measure Plane).restrict S
  let : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  refine ⟨ν.real Set.univ + B, add_nonneg ENNReal.toReal_nonneg hB, fun k u hu => ?_⟩
  let K (v : Plane) := (∫ f, (coefficientRgCenteredHeight μ
    (heightSpectralCellSite k u - heightSpectralCellSite k v) f) ^ 2 ∂(μ : Measure Height)) -
      aStar / (Real.pi * |LinearMap.det AD.toLinearMap|) * Real.log ((k : ℕ) : ℝ)
  have hm : Measurable K := (measurable_of_countable (fun x : ℤ × ℤ => ∫ f,
    (coefficientRgCenteredHeight μ x f) ^ 2 ∂(μ : Measure Height))).comp
      (measurable_const.sub (measurable_heightSpectralCellSite k)) |>.sub measurable_const
  obtain ⟨hi, hB'⟩ := hsq k u hu
  have h₁ : Integrable (fun v => 1 + K v ^ 2) ν := (integrable_const _).add hi
  have hb (v : Plane) : ‖K v‖ ≤ 1 + K v ^ 2 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (K v - 1 / 2), sq_nonneg (K v + 1 / 2)]
  have hKi : Integrable K ν := h₁.mono' hm.aestronglyMeasurable (ae_of_all _ hb)
  refine ⟨hKi, (integral_mono_ae hKi.norm h₁ (ae_of_all _ hb)).trans ?_⟩
  rw [integral_add (integrable_const _) hi, integral_const, smul_eq_mul, mul_one]
  exact add_le_add (le_refl _) hB'

/-- The square-integrable rows give a square-integrable kernel on the ball. -/
theorem scaledHeightVariogram_squareKernelBound_of_logHeightVariance
    (μ : ProbabilityMeasure Height) (aStar : ℝ) (ha : 0 ≤ aStar)
    (AD Ld : Plane ≃ₗ[ℝ] Plane) (hvar : CoefficientRgLogHeightVariance μ aStar AD Ld)
    (R : ℝ) (hR : 0 < R) :
    let ν := (volume : Measure Plane).restrict (Metric.ball 0 R)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ+,
      let K (uv : Plane × Plane) :=
        (∫ h, (coefficientRgCenteredHeight μ (heightSpectralCellSite k uv.1 -
          heightSpectralCellSite k uv.2) h) ^ 2 ∂(μ : Measure Height)) -
        (aStar / (Real.pi * |LinearMap.det AD.toLinearMap|)) * Real.log ((k : ℕ) : ℝ)
      Integrable (fun uv => (K uv) ^ 2) (ν.prod ν) ∧
        (∫ uv, (K uv) ^ 2 ∂(ν.prod ν)) ≤ C := by
  let S := Metric.ball (0 : Plane) R
  let ν := (volume : Measure Plane).restrict S
  let : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  dsimp only
  obtain ⟨B, hB, hrow⟩ :=
    scaledHeightVariogram_squareRowBound_of_logHeightVariance μ aStar ha AD Ld hvar R hR
  refine ⟨∫ _ : Plane, B ∂ν, integral_nonneg (fun _ => hB), fun k => ?_⟩
  let K (uv : Plane × Plane) :=
    (∫ h, (coefficientRgCenteredHeight μ (heightSpectralCellSite k uv.1 -
      heightSpectralCellSite k uv.2) h) ^ 2 ∂(μ : Measure Height)) -
    (aStar / (Real.pi * |LinearMap.det AD.toLinearMap|)) * Real.log ((k : ℕ) : ℝ)
  change Integrable (fun uv => (K uv) ^ 2) (ν.prod ν) ∧
    (∫ uv, (K uv) ^ 2 ∂(ν.prod ν)) ≤ _
  have hm : Measurable K := by
    apply Measurable.sub _ measurable_const
    exact (measurable_of_countable (fun x : ℤ × ℤ =>
      ∫ h, (coefficientRgCenteredHeight μ x h) ^ 2 ∂(μ : Measure Height))).comp
      (((measurable_heightSpectralCellSite k).comp measurable_fst).sub
        ((measurable_heightSpectralCellSite k).comp measurable_snd))
  have hbound : ∀ᵐ u ∂ν, ‖∫ v, (K (u, v)) ^ 2 ∂ν‖ ≤ B := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := S) measurableSet_ball] with u hu
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact (hrow k u hu).2
  have houter : Integrable (fun u => ∫ v, (K (u, v)) ^ 2 ∂ν) ν :=
    (integrable_const B).mono' (hm.pow_const 2).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable hbound
  have hi : Integrable (fun uv => (K uv) ^ 2) (ν.prod ν) := by
    apply (integrable_prod_iff (hm.pow_const 2).aestronglyMeasurable).2
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    exact ⟨(ae_restrict_mem (μ := volume) (s := S) measurableSet_ball).mono
      (fun u hu => (hrow k u hu).1), houter⟩
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  exact integral_mono_ae houter (integrable_const B)
    (hbound.mono fun _ h => (le_abs_self _).trans h)

/-- The Schur row and column bounds control both pinning subtractions in L². -/
theorem pinnedKernel_squareBound_of_rowBounds {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsFiniteMeasure ν] (K : α × α → ℝ) (hK : Measurable K)
    (ψ : α → ℝ) (hψ : Measurable ψ) (M B : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hψM : ∀ x, ‖ψ x‖ ≤ M) (hK₂ : Integrable (fun z => K z ^ 2) (ν.prod ν))
    (hrow : ∀ᵐ x ∂ν, Integrable (fun y => K (x, y)) ν ∧ ∫ y, ‖K (x, y)‖ ∂ν ≤ B)
    (hcol : ∀ᵐ y ∂ν, Integrable (fun x => K (x, y)) ν ∧ ∫ x, ‖K (x, y)‖ ∂ν ≤ B) :
    let a x := ∫ y, ψ y * K (x, y) ∂ν
    let b y := ∫ x, ψ x * K (x, y) ∂ν
    let c := ∫ x, ψ x * a x ∂ν
    let P (z : α × α) := K z - a z.1 - b z.2 + c
    let D := 2 * (M * B) + ν.real Set.univ * (M * (M * B))
    Integrable (fun z => P z ^ 2) (ν.prod ν) ∧
      (∫ z, P z ^ 2 ∂(ν.prod ν)) ≤
        2 * (∫ z, K z ^ 2 ∂(ν.prod ν)) + ν.real Set.univ * ν.real Set.univ * (2 * D ^ 2) := by
  intro a b c P D
  have hm (L : α × α → ℝ) (hL : Measurable L) :
      Measurable (fun x => ∫ y, ψ y * L (x, y) ∂ν) :=
    (((hψ.comp measurable_snd).mul hL).stronglyMeasurable.integral_prod_right').measurable
  have ha : ∀ᵐ x ∂ν, ‖a x‖ ≤ M * B := norm_integral_weightedRow_le ν K hK ψ hψ M B hM hψM hrow
  have hb : ∀ᵐ y ∂ν, ‖b y‖ ≤ M * B :=
    norm_integral_weightedRow_le ν (K ∘ Prod.swap) (hK.comp measurable_swap) ψ hψ M B hM hψM hcol
  have hc : ‖c‖ ≤ ν.real Set.univ * (M * (M * B)) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hh : ∀ᵐ x ∂ν, ‖ψ x * a x‖ ≤ M * (M * B) := ha.mono fun x hx => by
      rw [norm_mul]
      exact mul_le_mul (hψM x) hx (norm_nonneg _) hM
    have hi : Integrable (fun x => ψ x * a x) ν :=
      (integrable_const _).mono' ((hψ.mul (hm K hK)).aestronglyMeasurable) hh
    exact (integral_mono_ae hi.norm (integrable_const _) hh).trans_eq (integral_const _)
  have hPm : Measurable P :=
    ((hK.sub ((hm K hK).comp measurable_fst)).sub
      ((hm _ (hK.comp measurable_swap)).comp measurable_snd)).add measurable_const
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hdom : ∀ᵐ z ∂(ν.prod ν), P z ^ 2 ≤ 2 * K z ^ 2 + 2 * D ^ 2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha,
      Measure.quasiMeasurePreserving_snd.ae hb] with z hz₁ hz₂
    have hz : ‖P z‖ ≤ ‖K z‖ + D := calc
      ‖P z‖ ≤ ‖K z - a z.1 - b z.2‖ + ‖c‖ := norm_add_le _ _
      _ ≤ ‖K z‖ + ‖a z.1‖ + ‖b z.2‖ + ‖c‖ :=
        add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (le_refl _))) (le_refl _)
      _ ≤ _ := by
        change _ ≤ ‖K z‖ + (2 * (M * B) + ν.real Set.univ * (M * (M * B)))
        linarith only [hz₁, hz₂, hc]
    have hz' := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) hD)).2 hz
    rw [show ‖P z‖ ^ 2 = P z ^ 2 by simp [Real.norm_eq_abs]] at hz'
    nlinarith only [hz', sq_nonneg (‖K z‖ - D), show ‖K z‖ ^ 2 = K z ^ 2 by simp [Real.norm_eq_abs]]
  have hi : Integrable (fun z => 2 * K z ^ 2 + 2 * D ^ 2) (ν.prod ν) :=
    (hK₂.const_mul 2).add (integrable_const (2 * D ^ 2))
  have hP := hi.mono' (hPm.pow_const 2).aestronglyMeasurable
    (hdom.mono fun z hz => by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨hP, (integral_mono_ae hP hi hdom).trans_eq ?_⟩
  have hvol := measureReal_prod_prod (μ := ν) (ν := ν) Set.univ Set.univ
  rw [Set.univ_prod_univ] at hvol
  rw [integral_add (hK₂.const_mul 2) (integrable_const _), integral_const_mul, integral_const,
    hvol, smul_eq_mul]

/-- The logarithmic constant cancels on zero-integral tests. The kernel
in the remaining integral uses the actual two cell locations. -/
theorem cellTestVariance_eq_integral_variogram_of_stationaryIncrements
    (μ : ProbabilityMeasure Height)
    (hpin : ∀ᵐ f ∂(μ : Measure Height), coefficientRgCenteredHeight μ 0 f = 0)
    (k : ℕ+) (F : Plane → ℝ) (hF : Integrable F) (hFc : HasCompactSupport F)
    (hF₀ : ∫ u, F u = 0)
    (hinc : ∀ x y, Integrable (fun h => (coefficientRgCenteredHeight μ x h -
      coefficientRgCenteredHeight μ y h) ^ 2) (μ : Measure Height))
    (hstat : ∀ x y, (∫ h, (coefficientRgCenteredHeight μ x h -
      coefficientRgCenteredHeight μ y h) ^ 2 ∂(μ : Measure Height)) =
      (∫ h, (coefficientRgCenteredHeight μ (x - y) h -
        coefficientRgCenteredHeight μ 0 h) ^ 2 ∂(μ : Measure Height))) (c : ℝ) :
    (∫ f, (TiltedIsing.testPairing (μ : Measure Height) k F f) ^ 2 ∂(μ : Measure Height)) =
      -(1 / 2 : ℝ) * ∫ z : Plane × Plane, F z.1 * F z.2 *
        ((∫ f, (coefficientRgCenteredHeight μ
          (heightSpectralCellSite k z.1 - heightSpectralCellSite k z.2) f) ^ 2
          ∂(μ : Measure Height)) - c) ∂((volume : Measure Plane).prod volume) := by
  classical
  obtain ⟨A, hA, hsum, hfield⟩ := cellTest_weight_sums μ k F hF hFc
  have hw := hsum.trans hF₀
  have hv :
      (∫ f, (TiltedIsing.testPairing (μ : Measure Height) k F f) ^ 2 ∂(μ : Measure Height)) =
        -(1 / 2 : ℝ) * ∑ x ∈ A, ∑ y ∈ A, (heightTestWeight k F x * heightTestWeight k F y) *
          ∫ f, (coefficientRgCenteredHeight μ (x - y) f - coefficientRgCenteredHeight μ 0 f) ^ 2
            ∂(μ : Measure Height) := by
    simp_rw [hfield]
    rw [centeredHeightTestVariance_eq_incrementKernel_of_zeroSum _ _ A _ hw hinc]
    apply congrArg (-(1 / 2 : ℝ) * ·)
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      congrArg ((heightTestWeight k F x * heightTestWeight k F y) * ·) (hstat x y)
  obtain ⟨T, hT⟩ := finite_cellSites_on_compact k _ hFc.isCompact
  let B := A ∪ T
  let V (x : ℤ × ℤ) := ∫ f, (coefficientRgCenteredHeight μ x f) ^ 2 ∂(μ : Measure Height)
  have hB (u : Plane) (hu : F u ≠ 0) : heightSpectralCellSite k u ∈ B :=
    Finset.mem_union_right _ (hT u (subset_closure hu))
  rw [integral_heightSpectralCellKernel k F F hF hF B B hB hB (fun x y => V (x - y) - c),
    hv]
  congr 1
  have hsum : (∑ x ∈ A, ∑ y ∈ A, (heightTestWeight k F x * heightTestWeight k F y) *
      (V (x - y) - c)) = ∑ x ∈ B, ∑ y ∈ B,
        (heightTestWeight k F x * heightTestWeight k F y) * (V (x - y) - c) := by
    calc
      _ = ∑ x ∈ A, ∑ y ∈ B, (heightTestWeight k F x * heightTestWeight k F y) *
          (V (x - y) - c) := by
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_subset Finset.subset_union_left (fun y _ hy => by simp [hA y hy])
      _ = _ := Finset.sum_subset Finset.subset_union_left
        (fun x _ hx => by simp [hA x hx])
  rw [← hsum]
  have hV (x : ℤ × ℤ) :
      (∫ f, (coefficientRgCenteredHeight μ x f - coefficientRgCenteredHeight μ 0 f) ^ 2
        ∂(μ : Measure Height)) = V x := by
    apply integral_congr_ae
    filter_upwards [hpin] with f hf
    rw [hf, sub_zero]
  have hz : (∑ x ∈ A, ∑ y ∈ A, (heightTestWeight k F x * heightTestWeight k F y) * c) = 0 := by
    simp only [← Finset.sum_mul, sum_mul_sum_kernel, hw, zero_mul]
  simp only [hV, mul_sub, Finset.sum_sub_distrib, hz, sub_zero]

/-- Translating the two-site test multiplies its Fourier transform by a unit phase. -/
theorem centeredHeightIncrementSecondMoment_stationary_of_scalarSpectralDensity
    {μ : ProbabilityMeasure Height} {density : Plane → ℝ}
    (hspectral : CenteredHeightScalarSpectralIdentity μ density) (x y : ℤ × ℤ) :
    Integrable (fun h => (coefficientRgCenteredHeight μ x h -
      coefficientRgCenteredHeight μ y h) ^ 2) (μ : Measure Height) ∧
    (∫ h, (coefficientRgCenteredHeight μ x h -
      coefficientRgCenteredHeight μ y h) ^ 2 ∂(μ : Measure Height)) =
    (∫ h, (coefficientRgCenteredHeight μ (x - y) h -
      coefficientRgCenteredHeight μ 0 h) ^ 2 ∂(μ : Measure Height)) := by
  classical
  have hs (a b : ℤ × ℤ) (hab : a ≠ b) :
      Integrable (fun h => (coefficientRgCenteredHeight μ a h -
        coefficientRgCenteredHeight μ b h) ^ 2) (μ : Measure Height) ∧
      (∫ h, (coefficientRgCenteredHeight μ a h -
        coefficientRgCenteredHeight μ b h) ^ 2 ∂(μ : Measure Height)) =
      (∫ p in heightSpectralSquare, ‖heightTestPhase p a - heightTestPhase p b‖ ^ 2 * density p) /
        (2 * Real.pi) ^ 2 := by
    let w (z : ℤ × ℤ) : ℝ := if z = a then 1 else -1
    have hsum (g : (ℤ × ℤ) → ℝ) :
        ∑ z ∈ ({a, b} : Finset (ℤ × ℤ)), w z * g z = g a - g b := by
      rw [Finset.sum_insert (by simpa using hab), Finset.sum_singleton]
      simp [w, Ne.symm hab, sub_eq_add_neg]
    have hz : (∑ z ∈ ({a, b} : Finset (ℤ × ℤ)), w z) = 0 := by simpa using hsum (fun _ => 1)
    have hp (p : Plane) :
        ∑ z ∈ ({a, b} : Finset (ℤ × ℤ)), (w z : ℂ) * heightTestPhase p z =
          heightTestPhase p a - heightTestPhase p b := by
      rw [Finset.sum_insert (by simpa using hab), Finset.sum_singleton]
      simp [w, Ne.symm hab, sub_eq_add_neg]
    obtain ⟨hi, _, he⟩ := hspectral {a, b} w hz
    exact ⟨by simpa only [hsum] using hi, by simpa only [hsum, hp] using he⟩
  by_cases hxy : x = y
  · subst y
    simp
  obtain ⟨hi, hx⟩ := hs x y hxy
  obtain ⟨_, hd⟩ := hs (x - y) 0 (sub_ne_zero.mpr hxy)
  refine ⟨hi, ?_⟩
  rw [hx, hd]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  have hphase : heightTestPhase p x = heightTestPhase p (x - y) * heightTestPhase p y := by
    unfold heightTestPhase
    rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
    have ha : heightTestAngle p (x - y) + heightTestAngle p y = heightTestAngle p x := by
      simp [heightTestAngle, Int.cast_sub]
      ring
    rw [ha]
  have hunit : ‖heightTestPhase p y‖ = 1 := by
    simp [heightTestPhase, Complex.norm_exp, Complex.mul_re]
  have hzero : heightTestPhase p 0 = 1 := by simp [heightTestPhase, heightTestAngle]
  have he : heightTestPhase p x - heightTestPhase p y =
      (heightTestPhase p (x - y) - 1) * heightTestPhase p y := by rw [hphase, sub_mul, one_mul]
  rw [he, norm_mul, hunit, mul_one, hzero]

/-- The doubly pinned variogram integral is the exact second moment of
the rectangle coordinate of the pinned cell realization (the proof of Corollary 5.57 [`cor:height-covariance-limit`]). -/
theorem pinnedHeightRectangleCoefficientVariance_eq_integral_variogram_of_scalarSpectralDensity
    {μ : ProbabilityMeasure Height} {density : Plane → ℝ}
    (h : CenteredHeightScalarSpectralIdentity μ density)
    (hpin : ∀ᵐ f ∂(μ : Measure Height), coefficientRgCenteredHeight μ 0 f = 0)
    (k : ℕ+) (η : HmsosUnitTest) (s : ℝ) (hs : 0 ≤ s) (U : CorrectionRectangle)
    (j : ℕ × ℕ) (c : ℝ) :
    let F := hmsosCenteredObservationTest η (.inr (U, j))
    (∫ f, (HmsosRectangleSobolevField.coefficient
      ((pinnedHeightSobolevRealization μ k η s hs f).rectangle U) j) ^ 2
      ∂(μ : Measure Height)) =
      -(1 / 2 : ℝ) * ∫ z : Plane × Plane, F z.1 * F z.2 *
        ((∫ f, (coefficientRgCenteredHeight μ
          (heightSpectralCellSite k z.1 - heightSpectralCellSite k z.2) f) ^ 2
          ∂(μ : Measure Height)) - c) ∂((volume : Measure Plane).prod volume) := by
  obtain ⟨hi, hc, hz, hp⟩ := pinnedHeightRectangleCenteredTest μ k η s hs U j
  simp only [hp]
  exact cellTestVariance_eq_integral_variogram_of_stationaryIncrements μ hpin k _ hi hc hz
    (fun x y => (centeredHeightIncrementSecondMoment_stationary_of_scalarSpectralDensity h x y).1)
    (fun x y => (centeredHeightIncrementSecondMoment_stationary_of_scalarSpectralDensity h x y).2) c

private theorem sobolev_weight_summable (U : CorrectionRectangle) (t : ℝ) (ht : 1 < t) :
    Summable (fun j : ℕ × ℕ => (1 + U.eigenvalue j) ^ (-t)) := by
  have h := coordinateChangeRectangle_eigenvalue_power_summable U (t + 1) (by linarith)
  rw [show 1 - (t + 1) = -t by ring] at h
  refine h.of_nonneg_of_le (fun j => Real.rpow_nonneg (by linarith [U.eigenvalue_pos j]) _) ?_
  intro j
  exact Real.rpow_le_rpow_of_nonpos (U.eigenvalue_pos j) (by linarith) (by linarith)

/-- A square-sum bound on the diagonal of a covariance kernel controls
the rectangle energy already for orders greater than one half. -/
theorem rectangleVarianceEnergy_le_of_squareSum
    (U : CorrectionRectangle) (t : ℝ) (ht : 1 / 2 < t) (v : ℕ × ℕ → ℝ)
    (hv : ∀ j, 0 ≤ v j) (D : ℝ)
    (hdiag : ∀ J : Finset (ℕ × ℕ), ∑ j ∈ J, (v j) ^ 2 ≤ D) :
    Summable (fun j => (1 + U.eigenvalue j) ^ (-t) * v j) ∧
      (∑' j, (1 + U.eigenvalue j) ^ (-t) * v j) ≤
        Real.sqrt (∑' j, (1 + U.eigenvalue j) ^ (-(2 * t))) * Real.sqrt D := by
  let w (j : ℕ × ℕ) := (1 + U.eigenvalue j) ^ (-t)
  have hw (j : ℕ × ℕ) : 0 ≤ w j := Real.rpow_nonneg (by linarith [U.eigenvalue_pos j]) _
  have hsq (j : ℕ × ℕ) : (w j) ^ 2 = (1 + U.eigenvalue j) ^ (-(2 * t)) := by
    dsimp [w]
    rw [← Real.rpow_mul_natCast (by linarith [U.eigenvalue_pos j])]
    congr 1
    push_cast
    ring
  have hsum := sobolev_weight_summable U (2 * t) (by linarith)
  have hfinite (J : Finset (ℕ × ℕ)) : ∑ j ∈ J, w j * v j ≤
      Real.sqrt (∑' j, (1 + U.eigenvalue j) ^ (-(2 * t))) * Real.sqrt D :=
    (Real.sum_mul_le_sqrt_mul_sqrt J w v).trans
      (mul_le_mul (Real.sqrt_le_sqrt (by
        simp_rw [hsq]
        exact hsum.sum_le_tsum J (fun j _ => hsq j ▸ sq_nonneg (w j))))
        (Real.sqrt_le_sqrt (hdiag J)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hs := summable_of_sum_le (fun j => mul_nonneg (hw j) (hv j)) hfinite
  exact ⟨hs, hs.tsum_le_of_sum_le hfinite⟩

private theorem rectangleWeightRatio_cofinite (U : CorrectionRectangle) {s t : ℝ} (hst : t < s) :
    Tendsto (fun j => hmsosSobolevWeight U s j / hmsosSobolevWeight U t j)
      cofinite (𝓝 0) := by
  have h := (sobolev_weight_summable U 2 (by norm_num)).tendsto_cofinite_zero
  have hp : 0 < (s - t) / 4 := by linarith
  have hc := (Real.continuousAt_rpow_const 0 ((s - t) / 4) (Or.inr hp.le)).tendsto.comp h
  rw [Real.zero_rpow hp.ne'] at hc
  apply hc.congr
  intro j
  dsimp [hmsosSobolevWeight]
  have hpos : 0 < 1 + U.eigenvalue j := by linarith [U.eigenvalue_pos j]
  rw [← Real.rpow_mul hpos.le, ← Real.rpow_sub hpos]
  congr 1
  ring

private theorem isCompact_weightedLpBall (w : (ℕ × ℕ) → ℝ)
    (hw : ∀ j, ‖w j‖ ≤ 1) (hwzero : Tendsto w cofinite (𝓝 0)) (R : ℝ) (hR : 0 ≤ R) :
    IsCompact (closure {z : lp (fun _ : ℕ × ℕ => ℝ) 2 |
      ∃ v : lp (fun _ : ℕ × ℕ => ℝ) 2, ‖v‖ ≤ R ∧ ∀ j, z j = w j * v j}) := by
  classical
  apply TotallyBounded.isCompact_of_isClosed _ isClosed_closure
  apply TotallyBounded.closure
  rw [Metric.totallyBounded_iff]
  intro ε hε
  let δ := ε / (2 * (R + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hn : Tendsto (fun j => ‖w j‖) cofinite (𝓝 0) := by simpa only [norm_zero] using hwzero.norm
  have he := hn.eventually_le_const hδ
  have hfin : {j | ¬ ‖w j‖ ≤ δ}.Finite := eventually_cofinite.mp he
  let A := hfin.toFinset
  have hA (j : ℕ × ℕ) (hj : j ∉ A) : ‖w j‖ ≤ δ :=
    not_not.mp (fun hn => hj (hfin.mem_toFinset.mpr hn))
  let E := lp (fun _ : ℕ × ℕ => ℝ) 2
  let P (a : ℕ × ℕ → ℝ) : E := ∑ i ∈ A, lp.single 2 i (a i)
  let Q (a : A → ℝ) : E := ∑ i : A, lp.single 2 i.1 (a i)
  have hP (a : ℕ × ℕ → ℝ) (j : ℕ × ℕ) :
      P a j = if j ∈ A then a j else 0 := by
    change (↑(∑ i ∈ A, lp.single 2 i (a i) : lp (fun _ : ℕ × ℕ => ℝ) 2) :
      (ℕ × ℕ) → ℝ) j = if j ∈ A then a j else 0
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single, Finset.sum_pi_single]
  have hQ (a : ℕ × ℕ → ℝ) : Q (fun i => a i.1) = P a := by
    exact Finset.sum_attach A (fun i => lp.single 2 i (a i))
  let Box : Set (A → ℝ) := Set.univ.pi (fun _ => Set.Icc (-R) R)
  have hBox : IsCompact Box := isCompact_univ_pi fun _ => isCompact_Icc
  have hcont : Continuous Q := by
    unfold Q
    apply continuous_finsetSum
    intro i _
    exact (lp.singleContinuousLinearMap ℝ (fun _ : ℕ × ℕ => ℝ) 2 i.1).continuous.comp (continuous_apply i)
  obtain ⟨F, hF, hcover⟩ := Metric.totallyBounded_iff.mp (hBox.image hcont).totallyBounded
    (ε / 2) (by positivity)
  refine ⟨F, hF, ?_⟩
  rintro z ⟨v, hv, hz⟩
  have hp : P z ∈ Q '' Box := by
    refine ⟨fun i => z i.1, ?_, hQ z⟩
    apply Set.mem_pi.mpr
    intro i _
    apply abs_le.mp
    rw [← Real.norm_eq_abs, hz, norm_mul]
    have hb := (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) v i.1).trans hv
    exact (mul_le_mul_of_nonneg_right (hw _) (norm_nonneg _)).trans (by simpa using hb)
  have hdist : dist z (P z) ≤ δ * R := by
    rw [dist_eq_norm]
    refine (lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (y := δ • v) (fun j => ?_)).trans ?_
    · simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, hP]
      by_cases hj : j ∈ A
      · rw [ite_eq_left hj, sub_self, norm_zero]
        exact norm_nonneg _
      · rw [ite_eq_right hj, sub_zero, hz, smul_eq_mul, norm_mul, norm_mul,
          Real.norm_of_nonneg hδ.le]
        exact mul_le_mul_of_nonneg_right (hA j hj) (norm_nonneg _)
    · rw [norm_smul, Real.norm_of_nonneg hδ.le]
      exact mul_le_mul_of_nonneg_left hv hδ.le
  rcases Set.mem_iUnion₂.mp (hcover hp) with ⟨p, hpF, hball⟩
  rw [Metric.mem_ball] at hball
  apply Set.mem_iUnion₂.mpr
  refine ⟨p, hpF, Metric.mem_ball.mpr ?_⟩
  have hδR : δ * R ≤ ε / 2 := by
    dsimp [δ]
    have heq : ε / (2 * (R + 1)) * R = (ε / 2) * (R / (R + 1)) := by
      field_simp [show R + 1 ≠ 0 by positivity]
    rw [heq]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  linarith [dist_triangle z (P z) p]

/-- Bounded sets of the stronger rectangle space have relatively
compact images under the coefficient-preserving inclusion. -/
theorem isCompact_rectangleSobolevEmbedding_closure (U : CorrectionRectangle) {s t : ℝ}
    (hst : t < s) (R : ℝ) (hR : 0 ≤ R) :
    IsCompact (closure {z : HmsosRectangleSobolevField U s |
      ∃ v : HmsosRectangleSobolevField U t, ‖v‖ ≤ R ∧
      ∀ j, HmsosRectangleSobolevField.coefficient z j =
        HmsosRectangleSobolevField.coefficient v j}) := by
  let w (j : ℕ × ℕ) := hmsosSobolevWeight U s j / hmsosSobolevWeight U t j
  have hw (j : ℕ × ℕ) : ‖w j‖ ≤ 1 := by
    have hpos : 0 < 1 + U.eigenvalue j := by linarith [U.eigenvalue_pos j]
    have h : w j = (1 + U.eigenvalue j) ^ (-(s - t) / 2) := by
      dsimp [w, hmsosSobolevWeight]
      rw [← Real.rpow_sub hpos]
      congr 1
      ring
    rw [h, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [U.eigenvalue_pos j]) (by linarith)
  have hk := isCompact_weightedLpBall w hw (rectangleWeightRatio_cofinite U hst) R hR
  convert hk using 2
  ext z
  constructor <;> rintro ⟨v, hv, hz⟩ <;> refine ⟨v, hv, fun j => ?_⟩
  · have he := (div_eq_iff (hmsosSobolevWeight_pos U s j).ne').mp (hz j)
    simpa [w, HmsosRectangleSobolevField.coefficient, div_eq_mul_inv, mul_comm, mul_left_comm,
      mul_assoc] using he
  · apply (div_eq_iff (hmsosSobolevWeight_pos U s j).ne').2
    simpa [w, HmsosRectangleSobolevField.coefficient, div_eq_mul_inv, mul_comm, mul_left_comm,
      mul_assoc] using hz j

private theorem rectangleSobolev_lintegral_sq_eq {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (U : CorrectionRectangle) (t : ℝ)
    (X : α → HmsosRectangleSobolevField U t)
    (hcoeff : ∀ j : ℕ × ℕ, Integrable (fun h =>
      (HmsosRectangleSobolevField.coefficient (X h) j) ^ 2) ν) :
    (∫⁻ h, ENNReal.ofReal (‖X h‖ ^ 2) ∂ν) =
      ∑' j : ℕ × ℕ, ENNReal.ofReal ((1 + U.eigenvalue j) ^ (-t) *
        ∫ h, (HmsosRectangleSobolevField.coefficient (X h) j) ^ 2 ∂ν) := by
  let c (j : ℕ × ℕ) (h : α) := HmsosRectangleSobolevField.coefficient (X h) j
  let w (j : ℕ × ℕ) := (1 + U.eigenvalue j) ^ (-t)
  have hnon (h : α) (j : ℕ × ℕ) : 0 ≤ w j * (c j h) ^ 2 :=
    mul_nonneg (Real.rpow_nonneg (by linarith [U.eigenvalue_pos j]) _) (sq_nonneg _)
  have he (h : α) : ENNReal.ofReal (‖X h‖ ^ 2) =
      ∑' j, ENNReal.ofReal (w j * (c j h) ^ 2) := by
    rw [hmsosRectangleSobolevField_norm_sq U t]
    exact ENNReal.ofReal_tsum_of_nonneg (hnon h) (hmsosRectangleSobolevField_summable U t (X h))
  simp_rw [he]
  rw [lintegral_tsum (fun j =>
    (((hcoeff j).const_mul (w j)).aestronglyMeasurable.aemeasurable).ennreal_ofReal)]
  congr 1
  funext j
  rw [← ofReal_integral_eq_lintegral_ofReal ((hcoeff j).const_mul (w j))
    (ae_of_all _ fun h => hnon h j), integral_const_mul]
/-- A square-integrable pinned covariance kernel gives an energy bound
below order one for the actual pinned rectangle coefficients. -/
theorem pinnedHeightRectangleSobolev_lintegral_sq_of_pinnedKernel
    (μ : ProbabilityMeasure Height) (η : HmsosUnitTest) (U : CorrectionRectangle)
    (k : ℕ+) (t : ℝ) (ht : 1 / 2 < t) (ht₀ : 0 ≤ t)
    {density : Plane → ℝ} (hspectral : CenteredHeightScalarSpectralIdentity μ density)
    (K : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (hK : MemLp K 2 (U.measure.prod U.measure))
    (hEq : ∀ j : ℕ × ℕ,
      (∫ h, (HmsosRectangleSobolevField.coefficient
        ((pinnedHeightSobolevRealization μ k η t ht₀ h).rectangle U) j) ^ 2
        ∂(μ : Measure Height)) =
        ∫ z, U.sineMode j z.1 * U.sineMode j z.2 * K z ∂(U.measure.prod U.measure)) :
    (∫⁻ h, ENNReal.ofReal (‖(pinnedHeightSobolevRealization μ k η t ht₀ h).rectangle U‖ ^ 2)
      ∂(μ : Measure Height)) ≤
      ENNReal.ofReal (Real.sqrt (∑' j : ℕ × ℕ, (1 + U.eigenvalue j) ^ (-(2 * t))) *
        Real.sqrt (∫ z, (K z) ^ 2 ∂(U.measure.prod U.measure))) := by
  let X h := (pinnedHeightSobolevRealization μ k η t ht₀ h).rectangle U
  let v (j : ℕ × ℕ) := ∫ h, (HmsosRectangleSobolevField.coefficient (X h) j) ^ 2 ∂(μ : Measure Height)
  have hv (j : ℕ × ℕ) : 0 ≤ v j := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨hS, hE⟩ := rectangleVarianceEnergy_le_of_squareSum U t ht v hv _
    (fun J => by simpa only [v, X, hEq] using rectangleKernel_sineDiagonal_squareSum U K hK J)
  rw [rectangleSobolev_lintegral_sq_eq (μ : Measure Height) U t X
    (fun j => by
      obtain ⟨hi, hc, hz, hp⟩ := pinnedHeightRectangleCenteredTest μ k η t ht₀ U j
      simpa only [X, hp] using (cellTestVariance_of_scalarSpectralDensity hspectral k _ hi hc hz).1)]
  have hw (j : ℕ × ℕ) : 0 ≤ (1 + U.eigenvalue j) ^ (-t) :=
    Real.rpow_nonneg (by linarith [U.eigenvalue_pos j]) _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (hw j) (hv j)) hS]
  exact ENNReal.ofReal_le_ofReal hE

/-- Moving the pinning of a bounded test onto a symmetric integrable kernel
gives the integral against the actual twice-subtracted kernel. -/
private theorem integral_centeredTest_eq_pinnedKernel {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsFiniteMeasure ν] (K : α × α → ℝ)
    (hi : Integrable K (ν.prod ν))
    (hsym : ∀ x y, K (x, y) = K (y, x))
    (f ψ : α → ℝ) (hf : Measurable f) (hψ : Measurable ψ)
    (F M : ℝ) (hF : ∀ x, ‖f x‖ ≤ F) (hM : ∀ x, ‖ψ x‖ ≤ M) :
    let c := ∫ x, f x ∂ν
    let a x := ∫ y, ψ y * K (x, y) ∂ν
    let d := ∫ x, ψ x * a x ∂ν
    (∫ z, ((f z.1 - c * ψ z.1) * (f z.2 - c * ψ z.2)) * K z ∂(ν.prod ν)) =
      ∫ z, (f z.1 * f z.2) * (K z - a z.1 - a z.2 + d) ∂(ν.prod ν) := by
  intro c a d
  have i (g h : α → ℝ) (hg : Measurable g) (hh : Measurable h)
      (G H : ℝ) (hG : ∀ x, ‖g x‖ ≤ G) (hH : ∀ x, ‖h x‖ ≤ H) :
      Integrable (fun z : α × α => (g z.1 * h z.2) * K z) (ν.prod ν) :=
    hi.bdd_mul ((hg.comp measurable_fst).mul (hh.comp measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [norm_mul]
        exact mul_le_mul (hG _) (hH _) (norm_nonneg _) ((norm_nonneg _).trans (hG z.1)))
  have iff' := i f f hf hf F F hF hF
  have ifψ := i f ψ hf hψ F M hF hM
  have iψf := i ψ f hψ hf M F hM hF
  have iψψ := i ψ ψ hψ hψ M M hM hM
  have hfa :
      (∫ z : α × α, (f z.1 * ψ z.2) * K z ∂(ν.prod ν)) = ∫ x, f x * a x ∂ν := by
    rw [integral_prod _ ifψ]
    congr 1
    funext x
    simp only [mul_assoc, integral_const_mul, a]
  have hψa : (∫ z : α × α, (ψ z.1 * ψ z.2) * K z ∂(ν.prod ν)) = d := by
    rw [integral_prod _ iψψ]
    simp only [mul_assoc, integral_const_mul, a, d]
  have hswap : (∫ z : α × α, (ψ z.1 * f z.2) * K z ∂(ν.prod ν)) =
      ∫ z : α × α, (f z.1 * ψ z.2) * K z ∂(ν.prod ν) := by
    rw [← integral_prod_swap]
    congr 1
    funext z
    change ψ z.2 * f z.1 * K (z.2, z.1) = f z.1 * ψ z.2 * K (z.1, z.2)
    rw [hsym z.2 z.1, mul_comm (ψ z.2)]
  have hj : Integrable (fun x => f x * a x) ν := by
    convert ifψ.integral_prod_left using 1
    funext x
    simp only [mul_assoc, integral_const_mul, a]
  have hfi : Integrable f ν :=
    (integrable_const F).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun x => hF x)
  have h₁ :
      (∫ z : α × α, (f z.1 * f z.2) * a z.1 ∂(ν.prod ν)) = (∫ x, f x * a x ∂ν) * c := by
    simpa only [mul_right_comm (f _) (a _) (f _), c] using
      (integral_prod_mul (μ := ν) (ν := ν) (fun x => f x * a x) f)
  have h₂ :
      (∫ z : α × α, (f z.1 * f z.2) * a z.2 ∂(ν.prod ν)) = c * (∫ x, f x * a x ∂ν) := by
    simpa only [mul_assoc, c] using
      (integral_prod_mul (μ := ν) (ν := ν) f (fun x => f x * a x))
  have h₃ :
      (∫ z : α × α, (f z.1 * f z.2) * d ∂(ν.prod ν)) = c * c * d := by
    rw [integral_mul_const, integral_prod_mul]
  have hleft (z : α × α) :
      ((f z.1 - c * ψ z.1) * (f z.2 - c * ψ z.2)) * K z =
      (f z.1 * f z.2) * K z - c * ((f z.1 * ψ z.2) * K z) -
        c * ((ψ z.1 * f z.2) * K z) + c ^ 2 * ((ψ z.1 * ψ z.2) * K z) := by ring
  have hright (z : α × α) :
      (f z.1 * f z.2) * (K z - a z.1 - a z.2 + d) =
        (f z.1 * f z.2) * K z - (f z.1 * f z.2) * a z.1 -
          (f z.1 * f z.2) * a z.2 + (f z.1 * f z.2) * d := by ring
  have ia : Integrable (fun z : α × α => (f z.1 * f z.2) * a z.1) (ν.prod ν) := by
    simpa only [mul_right_comm (f _) (a _) (f _)] using hj.mul_prod hfi
  have ib : Integrable (fun z : α × α => (f z.1 * f z.2) * a z.2) (ν.prod ν) := by
    simpa only [mul_assoc] using hfi.mul_prod hj
  simp_rw [hleft, hright]
  have hl₁ := integral_add ((iff'.sub (ifψ.const_mul c)).sub (iψf.const_mul c))
    (iψψ.const_mul (c ^ 2))
  have hl₂ := integral_sub (iff'.sub (ifψ.const_mul c)) (iψf.const_mul c)
  have hl₃ := integral_sub iff' (ifψ.const_mul c)
  have hr₁ := integral_add ((iff'.sub ia).sub ib) ((hfi.mul_prod hfi).mul_const d)
  have hr₂ := integral_sub (iff'.sub ia) ib
  have hr₃ := integral_sub iff' ia
  simp only [Pi.sub_apply] at hl₁ hl₂ hl₃ hr₁ hr₂ hr₃
  rw [hl₁, hl₂, hl₃, hr₁, hr₂, hr₃]
  simp only [integral_const_mul, hswap, hfa, hψa, h₁, h₂, h₃]
  ring
/-- The doubly pinned variogram represents the actual sine-coordinate
second moments and has a uniform square integral on each rectangle. -/
theorem pinnedHeightRectangleKernel_of_scalarSpectralDensity
    {μ : ProbabilityMeasure Height} {density : Plane → ℝ} {aStar : ℝ}
    {AD Ld : Plane ≃ₗ[ℝ] Plane} (hspectral : CenteredHeightScalarSpectralDensity μ density aStar AD)
    (hm : Measurable density) (hLd : HmsosInverseTranspose AD Ld)
    (hpin : ∀ᵐ h ∂(μ : Measure Height), coefficientRgCenteredHeight μ 0 h = 0)
    (η : HmsosUnitTest) (U : CorrectionRectangle) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ+,
      ∃ K : (ℝ × ℝ) × (ℝ × ℝ) → ℝ, MemLp K 2 (U.measure.prod U.measure) ∧
      (∫ z, (K z) ^ 2 ∂(U.measure.prod U.measure)) ≤ C ∧
      ∀ (t : ℝ) (ht : 0 ≤ t) (j : ℕ × ℕ),
        (∫ h, (HmsosRectangleSobolevField.coefficient
          ((pinnedHeightSobolevRealization μ k η t ht h).rectangle U) j) ^ 2
          ∂(μ : Measure Height)) =
          ∫ z, U.sineMode j z.1 * U.sineMode j z.2 * K z ∂(U.measure.prod U.measure) := by
  let e := coordinateChangeEuclideanProductMeasurableEquiv
  let W := e ⁻¹' U.window
  let L := Set.Icc U.lower.1 U.upper.1 ×ˢ Set.Icc U.lower.2 U.upper.2
  let S := (fromProduct '' L) ∪ tsupport η.1.1
  have hW : MeasurableSet W := U.measurableSet_window.preimage e.measurable
  have hS : IsCompact S := ((isCompact_Icc.prod isCompact_Icc).image continuous_fromProduct).union
    η.1.2.2.isCompact
  obtain ⟨R, hR, hbound⟩ := hS.isBounded.exists_pos_norm_lt
  let D := Metric.ball (0 : Plane) R
  let ν := (volume : Measure Plane).restrict D
  let rectMeasure := (volume : Measure Plane).restrict W
  let : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hWD : W ⊆ D := by
    intro u hu
    have hz : e u ∈ U.window := hu
    have h := hbound u (Or.inl ⟨e u, ⟨⟨hz.1.1.le, hz.1.2⟩, ⟨hz.2.1.le, hz.2.2⟩⟩,
      e.symm_apply_apply u⟩)
    simpa only [D, Metric.mem_ball, dist_zero_right] using h
  have hηD : Function.support η.1.1 ⊆ D := fun u hu => by
    simpa only [D, Metric.mem_ball, dist_zero_right] using hbound u (Or.inr (subset_closure hu))
  have hmp : MeasurePreserving e rectMeasure U.measure :=
    coordinateChangeEuclideanProduct_measurePreserving.restrict_preimage U.measurableSet_window
  let ψ := η.1.1
  have hmψ : Measurable ψ := η.1.2.1.continuous.measurable
  obtain ⟨Q, hQ⟩ := η.1.2.2.isCompact.bddAbove_image η.1.2.1.continuous.norm.continuousOn
  let M := max Q 0
  have hM (u : Plane) : ‖ψ u‖ ≤ M := by
    by_cases hu : u ∈ tsupport ψ
    · exact (hQ (Set.mem_image_of_mem _ hu)).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hu, norm_zero]
      exact le_max_right _ _
  have hvar := coefficientRgLogHeightVariance_of_measurable_scalarSpectralDensity hspectral hm hLd hpin
  obtain ⟨B, hB, hrows⟩ := scaledHeightVariogram_rowBound_of_logHeightVariance μ aStar
    hspectral.amplitude_pos.le AD Ld hvar R hR
  obtain ⟨C₀, hC₀, hsq⟩ := scaledHeightVariogram_squareKernelBound_of_logHeightVariance μ aStar
    hspectral.amplitude_pos.le AD Ld hvar R hR
  let E := 2 * (M * B) + ν.real Set.univ * (M * (M * B))
  refine ⟨(1 / 2)^2 * (2 * C₀ + ν.real Set.univ * ν.real Set.univ * (2 * E^2)),
    by positivity, fun k => ?_⟩
  let c := aStar / (Real.pi * |LinearMap.det AD.toLinearMap|) * Real.log ((k : ℕ) : ℝ)
  let V (x : ℤ × ℤ) := ∫ f, (coefficientRgCenteredHeight μ x f) ^ 2 ∂(μ : Measure Height)
  let J (z : Plane × Plane) := V (heightSpectralCellSite k z.1 - heightSpectralCellSite k z.2) - c
  have hmJ : Measurable J :=
    ((measurable_of_countable V).comp (((measurable_heightSpectralCellSite k).comp measurable_fst).sub
      ((measurable_heightSpectralCellSite k).comp measurable_snd))).sub measurable_const
  have hsym (x y : Plane) : J (x, y) = J (y, x) := by
    have hv (u v : ℤ × ℤ) :
        V (u - v) = ∫ f, (coefficientRgCenteredHeight μ u f -
          coefficientRgCenteredHeight μ v f) ^ 2 ∂(μ : Measure Height) := by
      rw [(centeredHeightIncrementSecondMoment_stationary_of_scalarSpectralDensity
        hspectral.identity u v).2]
      apply integral_congr_ae
      filter_upwards [hpin] with f hf
      rw [hf, sub_zero]
    change V (_ - _) - c = V (_ - _) - c
    rw [hv, hv]
    congr 1
    apply integral_congr_ae
    filter_upwards with f
    ring
  have hrow : ∀ᵐ u ∂ν, Integrable (fun v => J (u, v)) ν ∧ ∫ v, ‖J (u, v)‖ ∂ν ≤ B :=
    (ae_restrict_mem (μ := volume) (s := D) measurableSet_ball).mono (fun u hu => hrows k u hu)
  have hcol : ∀ᵐ v ∂ν, Integrable (fun u => J (u, v)) ν ∧ ∫ u, ‖J (u, v)‖ ∂ν ≤ B := by
    filter_upwards [hrow] with v hv
    have he : (fun u => J (u, v)) = fun u => J (v, u) := funext fun u => hsym u v
    exact ⟨he.symm ▸ hv.1, by
      simpa only [show (fun u => ‖J (u, v)‖) = fun u => ‖J (v, u)‖ from
        funext fun u => congrArg norm (hsym u v)] using hv.2⟩
  let a u := ∫ v, ψ v * J (u, v) ∂ν
  let d := ∫ u, ψ u * a u ∂ν
  let P (z : Plane × Plane) := J z - a z.1 - a z.2 + d
  have hmA : Measurable a :=
    (((hmψ.comp measurable_snd).mul hmJ).stronglyMeasurable.integral_prod_right').measurable
  have hmP : Measurable P :=
    ((hmJ.sub (hmA.comp measurable_fst)).sub (hmA.comp measurable_snd)).add measurable_const
  have hP : Integrable (fun z => (P z)^2) (ν.prod ν) ∧
      (∫ z, (P z)^2 ∂(ν.prod ν)) ≤
        2 * (∫ z, (J z)^2 ∂(ν.prod ν)) + ν.real Set.univ * ν.real Set.univ * (2 * E^2) := by
    have hpinK := pinnedKernel_squareBound_of_rowBounds ν J hmJ ψ hmψ M B
      (le_max_right _ _) hB hM (hsq k).1 hrow hcol
    dsimp only at hpinK
    have he (v : Plane) : (fun u => ψ u * J (u, v)) = fun u => ψ u * J (v, u) :=
      funext fun u => congrArg (ψ u * ·) (hsym u v)
    simpa only [P, a, d, E, he] using hpinK
  let ep := e.prodCongr e
  let K z := -(1 / 2 : ℝ) * P (ep.symm z)
  have hmp' : MeasurePreserving ep (rectMeasure.prod rectMeasure) (U.measure.prod U.measure) := hmp.prod hmp
  have hrectMeasure : rectMeasure.prod rectMeasure ≤ ν.prod ν :=
    Measure.prod_mono (Measure.restrict_mono hWD le_rfl) (Measure.restrict_mono hWD le_rfl)
  have hPi := hP.1.mono_measure hrectMeasure
  have hKi : Integrable (fun z => (K z)^2) (U.measure.prod U.measure) := by
    have hi := (hmp'.symm ep).integrable_comp_of_integrable (hPi.const_mul ((-(1 / 2 : ℝ))^2))
    change Integrable (fun z => ((-(1 / 2 : ℝ)) * P (ep.symm z))^2) _
    simp_rw [mul_pow]
    exact hi
  refine ⟨K, (memLp_two_iff_integrable_sq
    ((hmP.comp ep.symm.measurable).const_mul _).aestronglyMeasurable).2 hKi, ?_, ?_⟩
  · calc
      _ = ∫ z, ((-(1 / 2 : ℝ)) * P z)^2 ∂(rectMeasure.prod rectMeasure) :=
        (hmp'.symm ep).integral_comp ep.symm.measurableEmbedding _
      _ = (1 / 2)^2 * ∫ z, (P z)^2 ∂(rectMeasure.prod rectMeasure) := by
        simp only [mul_pow, neg_sq, integral_const_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        refine (integral_mono_measure hrectMeasure (ae_of_all _ fun _ => sq_nonneg _) hP.1).trans
          (hP.2.trans ?_)
        exact add_le_add_left (mul_le_mul_of_nonneg_left (hsq k).2 (by norm_num : (0 : ℝ) ≤ 2)) _
  intro t ht j
  let f := hmsosRectangleSineTest U j
  let I := ∫ u, f u
  have hfm : Measurable f :=
    ((U.continuous_sineMode j).measurable.comp e.measurable).indicator hW
  have hfU (u : Plane) (hu : u ∈ W) : f u = U.sineMode j (e u) :=
    Set.indicator_of_mem (show (u 0, u 1) ∈ U.window from hu) (U.sineMode j)
  have hf0 (u : Plane) (hu : u ∉ W) : f u = 0 :=
    Set.indicator_of_notMem (show (u 0, u 1) ∉ U.window from hu) (U.sineMode j)
  have hI : (∫ u, f u ∂ν) = I :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => hf0 u (fun hh => hu (hWD hh)))
  let F := hmsosCenteredObservationTest η (.inr (U, j))
  have hF (u : Plane) : F u = f u - I * ψ u := rfl
  have hFD (u : Plane) (hu : u ∉ D) : F u = 0 := by
    rw [hF, hf0 u (fun hh => hu (hWD hh)), (show ψ u = 0 from Function.notMem_support.mp (fun hh => hu (hηD hh))),
      mul_zero, sub_zero]
  let N := √(2 / (U.upper.1 - U.lower.1)) * √(2 / (U.upper.2 - U.lower.2))
  have hN (u : Plane) : ‖f u‖ ≤ N := by
    by_cases hu : u ∈ W
    · rw [hfU u hu]
      exact U.sineMode_bound j (e u)
    · rw [hf0 u hu, norm_zero]
      positivity
  rw [pinnedHeightRectangleCoefficientVariance_eq_integral_variogram_of_scalarSpectralDensity
    hspectral.identity hpin k η t ht U j c]
  change -(1 / 2 : ℝ) * (∫ z, (F z.1 * F z.2) * J z ∂((volume : Measure Plane).prod volume)) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D ×ˢ D) (fun z hz => by
    by_contra hne
    exact hz ⟨Classical.byContradiction fun h => hne (by rw [hFD _ h, zero_mul, zero_mul]),
      Classical.byContradiction fun h => hne (by rw [hFD _ h, mul_zero, zero_mul])⟩), ← Measure.prod_restrict]
  simp_rw [hF, ← hI]
  rw [integral_centeredTest_eq_pinnedKernel ν J
    (((memLp_two_iff_integrable_sq hmJ.aestronglyMeasurable).2 (hsq k).1).integrable (by norm_num))
    hsym f ψ hfm hmψ N M hN hM]
  have hrestrict : (∫ z, (f z.1 * f z.2) * P z ∂(ν.prod ν)) =
      ∫ z, (U.sineMode j (e z.1) * U.sineMode j (e z.2)) * P z ∂(rectMeasure.prod rectMeasure) := by
    have he (z : Plane × Plane) : (f z.1 * f z.2) * P z =
        (W ×ˢ W).indicator (fun z : Plane × Plane =>
          (U.sineMode j (e z.1) * U.sineMode j (e z.2)) * P z) z := by
      by_cases hz : z ∈ W ×ˢ W
      · rw [Set.indicator_of_mem hz,
          hfU z.1 hz.1, hfU z.2 hz.2]
      · rw [Set.indicator_of_notMem hz]
        by_cases h₁ : z.1 ∈ W
        · rw [hf0 z.2 (fun h₂ => hz ⟨h₁, h₂⟩), mul_zero, zero_mul]
        · rw [hf0 z.1 h₁, zero_mul, zero_mul]
    simp_rw [he]
    rw [integral_indicator (hW.prod hW), Measure.prod_restrict,
      Measure.restrict_restrict (hW.prod hW),
      Set.inter_eq_left.mpr (Set.prod_mono hWD hWD), Measure.prod_restrict]
  rw [hrestrict, ← hmp'.integral_comp ep.measurableEmbedding]
  rw [← integral_const_mul]
  congr 1
  funext z
  change -(1 / 2 : ℝ) * ((U.sineMode j (e z.1) * U.sineMode j (e z.2)) * P z) =
    U.sineMode j (e z.1) * U.sineMode j (e z.2) * (-(1 / 2 : ℝ) * P (ep.symm (ep z)))
  rw [ep.symm_apply_apply]
  ring

/-- Tightness at every (s>1/2) on a fixed rectangle, for the same pinned
fields as the exact cell-test covariance. -/
theorem pinnedHeightRectangleTightness_of_scalarSpectralDensity
    {μ : ProbabilityMeasure Height} {density : Plane → ℝ} {aStar : ℝ}
    {AD Ld : Plane ≃ₗ[ℝ] Plane} (hspectral : CenteredHeightScalarSpectralDensity μ density aStar AD)
    (hm : Measurable density) (hLd : HmsosInverseTranspose AD Ld)
    (hpin : ∀ᵐ h ∂(μ : Measure Height), coefficientRgCenteredHeight μ 0 h = 0)
    (η : HmsosUnitTest) (s : ℝ) (hs : 1 / 2 < s) (U : CorrectionRectangle) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : Set (HmsosRectangleSobolevField U s), IsCompact K ∧
      ∀ k : ℕ+,
        ((μ : Measure Height).map (fun h =>
          (pinnedHeightSobolevRealization μ k η s (by linarith) h).rectangle U)) Kᶜ ≤
          ENNReal.ofReal ε := by
  let t := (1 / 2 + s) / 2
  have ht : 1 / 2 < t := by dsimp [t]; linarith
  have ht₀ : 0 ≤ t := by linarith
  have hst : t < s := by dsimp [t]; linarith
  obtain ⟨C, hC, hkernel⟩ :=
    pinnedHeightRectangleKernel_of_scalarSpectralDensity hspectral hm hLd hpin η U
  let W := Real.sqrt (∑' j : ℕ × ℕ, (1 + U.eigenvalue j) ^ (-(2 * t))) * Real.sqrt C
  have hW : 0 ≤ W := by dsimp [W]; positivity
  let R := Real.sqrt (1 + W / ε)
  have hR : 0 < R := Real.sqrt_pos_of_pos (by dsimp [W]; positivity)
  have hR2 : R ^ 2 = 1 + W / ε := Real.sq_sqrt (by positivity)
  let K : Set (HmsosRectangleSobolevField U s) := closure {z |
    ∃ v : HmsosRectangleSobolevField U t, ‖v‖ ≤ R ∧
      ∀ j, HmsosRectangleSobolevField.coefficient z j =
        HmsosRectangleSobolevField.coefficient v j}
  have hK : IsCompact K := isCompact_rectangleSobolevEmbedding_closure U hst R hR.le
  refine ⟨K, hK, fun k => ?_⟩
  let Xs (h : Height) := (pinnedHeightSobolevRealization μ k η s (by linarith) h).rectangle U
  let Xt (h : Height) := (pinnedHeightSobolevRealization μ k η t ht₀ h).rectangle U
  have hmS : Measurable Xs :=
    (continuous_hmsosLocalSobolevRectangle s η U).measurable.comp
      (measurable_pinnedHeightSobolevRealization μ k η s (by linarith))
  have hmT : Measurable Xt :=
    (continuous_hmsosLocalSobolevRectangle t η U).measurable.comp
      (measurable_pinnedHeightSobolevRealization μ k η t ht₀)
  have hsub : Xs ⁻¹' Kᶜ ⊆ {h | ENNReal.ofReal (R ^ 2) ≤ ENNReal.ofReal (‖Xt h‖ ^ 2)} := by
    intro h hh
    have hR' : R < ‖Xt h‖ := by
      by_contra! hle
      apply hh
      apply subset_closure
      refine ⟨Xt h, hle, fun j => ?_⟩
      rw [(pinnedHeightSobolevRealization_realizes μ k η s (by linarith) h).2 U j,
        (pinnedHeightSobolevRealization_realizes μ k η t ht₀ h).2 U j]
    exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ hR.le (norm_nonneg _)).2 hR'.le)
  change Measure.map Xs (μ : Measure Height) Kᶜ ≤ _
  rw [Measure.map_apply hmS hK.isClosed.measurableSet.compl]
  apply (measure_mono hsub).trans
  obtain ⟨P, hP, hPC, hEq⟩ := hkernel k
  have hw := (pinnedHeightRectangleSobolev_lintegral_sq_of_pinnedKernel μ η U k t ht ht₀
    hspectral.identity P hP (hEq t ht₀)).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hPC) (Real.sqrt_nonneg _)))
  have hmeas : AEMeasurable (fun h => ENNReal.ofReal (‖Xt h‖ ^ 2)) (μ : Measure Height) :=
    (hmT.norm.pow_const 2).ennreal_ofReal.aemeasurable
  have hRtwo : ENNReal.ofReal (R ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hR)).ne'
  apply (meas_ge_le_lintegral_div hmeas hRtwo ENNReal.ofReal_ne_top).trans
  apply (ENNReal.div_le_div_right hw _).trans
  rw [← ENNReal.ofReal_div_of_pos (sq_pos_of_pos hR)]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ (sq_pos_of_pos hR)).mpr
  rw [hR2, mul_add, mul_div_cancel₀ _ hε.ne']
  linarith

/-- Statement (the proof of Corollary 5.57 [`cor:height-covariance-limit`]). For the same scalar density and inverse
transpose, each unit test gives tightness of the actual rectangle projections in the product
 norm topologies. The square-integrable kernel allows every order s > 1/2. -/
theorem pinnedHeightRectangleExhaustionTightness_of_measurable_scalarSpectralDensity
    {μ : ProbabilityMeasure Height} {density : Plane → ℝ} {aStar : ℝ}
    {AD Ld : Plane ≃ₗ[ℝ] Plane} (hspectral : CenteredHeightScalarSpectralDensity μ density aStar AD)
    (hm : Measurable density) (hLd : HmsosInverseTranspose AD Ld)
    (hpin : ∀ᵐ h ∂(μ : Measure Height), coefficientRgCenteredHeight μ 0 h = 0)
    (η : HmsosUnitTest) (s : ℝ) (hs : 1 / 2 < s)
    (U : ℕ → CorrectionRectangle) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : Set (∀ n : ℕ, HmsosRectangleSobolevField (U n) s), IsCompact K ∧
      ∀ k : ℕ+,
        ((μ : Measure Height).map (fun h n =>
          (pinnedHeightSobolevRealization μ k η s (by linarith) h).rectangle (U n))) Kᶜ ≤
          ENNReal.ofReal ε := by
  let δ (n : ℕ) := (ε / 2) * (1 / 2 : ℝ) ^ n
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hs₀ : 0 ≤ s := by linarith
  let X (k : ℕ+) (h : Height) (n : ℕ) :=
    (pinnedHeightSobolevRealization μ k η s hs₀ h).rectangle (U n)
  have hK (n : ℕ) :=
    pinnedHeightRectangleTightness_of_scalarSpectralDensity hspectral hm hLd hpin
      η s hs (U n) (δ n) (hδ n)
  choose K hcompact hmass using hK
  let L := Set.univ.pi K
  have hL : IsCompact L := isCompact_univ_pi hcompact
  refine ⟨L, hL, fun k => ?_⟩
  have hXm (n : ℕ) : Measurable (fun h => X k h n) :=
    (continuous_hmsosLocalSobolevRectangle s η (U n)).measurable.comp
      (measurable_pinnedHeightSobolevRealization μ k η s hs₀)
  have hmX : Measurable (X k) := measurable_pi_iff.mpr hXm
  change Measure.map (X k) (μ : Measure Height) Lᶜ ≤ _
  have hLm : MeasurableSet L :=
    MeasurableSet.univ_pi fun n => (hcompact n).isClosed.measurableSet
  rw [Measure.map_apply hmX hLm.compl]
  have heq : (X k) ⁻¹' Lᶜ = ⋃ n, (fun h => X k h n) ⁻¹' (K n)ᶜ := by
    ext h
    simp [L, Set.mem_pi]
  rw [heq]
  refine (measure_iUnion_le _).trans ?_
  calc
    _ ≤ ∑' n, ENNReal.ofReal (δ n) := by
      apply ENNReal.tsum_le_tsum
      intro n
      rw [← Measure.map_apply (hXm n) (hcompact n).isClosed.measurableSet.compl]
      exact hmass n k
    _ = ENNReal.ofReal ε := by
      have hsum := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (hδ n).le) (hsum.mul_left _)]
      congr 1
      simp only [δ, tsum_mul_left]
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring

/-- The moment limits and countable-rectangle tightness of one pinned height law. -/
@[expose] def PinnedHeightMomentsAndExhaustionTightness
    (μ : ProbabilityMeasure Height) (aStar : ℝ) (AD : Plane ≃ₗ[ℝ] Plane) : Prop :=
    ∃ Ld : Plane ≃ₗ[ℝ] Plane, HmsosInverseTranspose AD Ld ∧
      CoefficientRgLogHeightVariance μ aStar AD Ld ∧
      HmsosDiagonalCovarianceParameters μ aStar AD Ld ∧
      ∀ (s : ℝ), 1 < s → ∀ η : HmsosUnitTest,
        ∃ X : ℕ+ → Height → HmsosLocalSobolevField s η,
          (∀ k, Measurable (X k)) ∧
          (∀ k f, HmsosRealizesTestPairing (μ : Measure Height) k f (X k f)) ∧
          ∀ (U : ℕ → CorrectionRectangle) (ε : ℝ), 0 < ε →
            ∃ K : Set (∀ n : ℕ, HmsosRectangleSobolevField (U n) s), IsCompact K ∧
              ∀ k : ℕ+, ((μ : Measure Height).map (fun f n => (X k f).rectangle (U n))) Kᶜ ≤
                ENNReal.ofReal ε

/-- The moment and rectangle tightness conclusions for one dispersion and amplitude. -/
theorem pinnedHeightMomentsAndExhaustionTightness_of_scalarSpectralDensity
    {μ : ProbabilityMeasure Height} {density : Plane → ℝ} {aStar : ℝ}
    {AD : Plane ≃ₗ[ℝ] Plane} (h : CenteredHeightScalarSpectralDensity μ density aStar AD)
    (hm : Measurable density)
    (hpin : ∀ᵐ f ∂(μ : Measure Height), coefficientRgCenteredHeight μ 0 f = 0) :
    PinnedHeightMomentsAndExhaustionTightness μ aStar AD := by
  obtain ⟨Ld, hLd, hvar, hcov⟩ := coefficientRgHeightMoments_of_measurable_scalarSpectralDensity h hm hpin
  refine ⟨Ld, hLd, hvar, hcov, fun s hs η => ?_⟩
  have hs₀ : 0 ≤ s := by linarith
  refine ⟨fun k => pinnedHeightSobolevRealization μ k η s hs₀,
    fun k => measurable_pinnedHeightSobolevRealization μ k η s hs₀,
    fun k f => pinnedHeightSobolevRealization_realizes μ k η s hs₀ f, ?_⟩
  exact pinnedHeightRectangleExhaustionTightness_of_measurable_scalarSpectralDensity h hm hLd hpin η s (by linarith)

/-- The HMSOS height law is the pushforward of the matching law by its
origin-rooted height. Centering at the sitewise mean preserves that root. -/
theorem hmsosDiagonalHeightLaw_centered_root (L : StationaryErgodicLozengeLaw) :
    ∀ᵐ h ∂(hmsosDiagonalHeightLaw L : Measure Height),
      coefficientRgCenteredHeight (hmsosDiagonalHeightLaw L) 0 h = 0 := by
  have hmap : (hmsosDiagonalHeightLaw L : Measure Height) =
      L.measure.map (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
        matchingHeight M) := ProbabilityMeasure.toMeasure_map _
  have hheight : Measurable (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
      matchingHeight M) :=
    (continuous_pi fun x => hmsosMatchingHeight_continuous x).measurable
  have hroot : ∀ᵐ h ∂(hmsosDiagonalHeightLaw L : Measure Height), h 0 = 0 := by
    have hs : MeasurableSet {h : Height | h 0 = 0} :=
      (measurableSet_singleton (0 : ℤ)).preimage (measurable_pi_apply 0)
    rw [hmap, ae_map_iff hheight.aemeasurable hs]
    exact ae_of_all _ matchingHeight_zero
  have hcast := hroot.mono (fun h hh => show (h 0 : ℝ) = 0 by exact_mod_cast hh)
  have hmean : (∫ h : Height, (h 0 : ℝ) ∂(hmsosDiagonalHeightLaw L : Measure Height)) = 0 := by
    rw [integral_congr_ae hcast, integral_zero]
  filter_upwards [hroot] with h hh
  rw [coefficientRgCenteredHeight, hh, Int.cast_zero, hmean, sub_zero]

/-- The scalar-spectral consequences on the actual HMSOS diagonal height law
(eq. (5.76) [`eq:height-spectral-test`]; Corollary 5.57 [`cor:height-covariance-limit`]; the proof of Corollary 5.57 [`cor:height-covariance-limit`]). -/
theorem hmsosDiagonalHeightMomentsAndExhaustionTightness_of_measurable_scalarSpectralDensity
    (L : StationaryErgodicLozengeLaw) {density : Plane → ℝ} {aStar : ℝ}
    {AD : Plane ≃ₗ[ℝ] Plane}
    (h : CenteredHeightScalarSpectralDensity (hmsosDiagonalHeightLaw L) density aStar AD)
    (hm : Measurable density) :
    PinnedHeightMomentsAndExhaustionTightness (hmsosDiagonalHeightLaw L) aStar AD :=
  pinnedHeightMomentsAndExhaustionTightness_of_scalarSpectralDensity h hm
    (hmsosDiagonalHeightLaw_centered_root L)
end
end TiltedIsing.Impl.Height
