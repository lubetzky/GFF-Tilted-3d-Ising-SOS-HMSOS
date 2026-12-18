-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosLeafScalarBorel
public import TiltedIsing.Impl.Transfer.HmsosLeafSpectralTightness
import TiltedIsing.Impl.Transfer.HmsosLeafRectangleDirichletEnergy
import Mathlib.Tactic

/-! # Compactness of the pinned height in the full field topology

See the proof of Corollary 5.57 [`cor:height-covariance-limit`]. Restriction at order one controls the modes on every
rectangle, including the zero-extended boundary tests. The product closure
then reconstructs a field because each smooth compatibility equation is
closed at that order.
-/

public section

namespace TiltedIsing.Impl.Height

open MeasureTheory Filter Topology Set
open TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped BigOperators ENNReal

noncomputable section

local notation "Plane" => HeightTestPlane
local notation "Height" => (ℤ × ℤ → ℤ)

/-- The concentric square exhaustion used for the pinned fields. -/
@[expose] def pinnedHeightExhaustionRectangle (n : ℕ) : CorrectionRectangle := by
  let r : ℝ := (n : ℝ) + 1
  have hr : 0 < r := by dsimp [r]; positivity
  exact ⟨(-r, -r), (r, r), neg_lt_self hr, neg_lt_self hr⟩

private theorem isCompact_subset_exhaustion {S : Set (ℝ × ℝ)} (hS : IsCompact S) :
    ∃ n, S ⊆ interior (pinnedHeightExhaustionRectangle n).window := by
  obtain ⟨R, _, hR⟩ := hS.isBounded.exists_pos_norm_lt
  obtain ⟨n, hn⟩ := exists_nat_gt R
  refine ⟨n, fun z hz => ?_⟩
  have hx := (norm_fst_le z).trans_lt ((hR z hz).trans hn)
  have hy := (norm_snd_le z).trans_lt ((hR z hz).trans hn)
  rw [Real.norm_eq_abs, abs_lt] at hx hy
  rw [CorrectionRectangle.window, interior_prod_eq, interior_Ioc, interior_Ioc]
  exact ⟨⟨by change -((n : ℝ) + 1) < z.1; linarith [hx.1],
    by change z.1 < (n : ℝ) + 1; linarith [hx.2]⟩,
    ⟨by change -((n : ℝ) + 1) < z.2; linarith [hy.1],
    by change z.2 < (n : ℝ) + 1; linarith [hy.2]⟩⟩

private theorem rectangle_subset_exhaustion (U : CorrectionRectangle) :
    ∃ n, U.window ⊆ (pinnedHeightExhaustionRectangle n).window := by
  obtain ⟨n, hn⟩ := isCompact_subset_exhaustion
    (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc U.lower.1 U.upper.1 ×ˢ Icc U.lower.2 U.upper.2))
  exact ⟨n, fun _ hz => interior_subset (hn ⟨⟨hz.1.1.le, hz.1.2⟩, ⟨hz.2.1.le, hz.2.2⟩⟩)⟩

private theorem smoothSupport_subset_exhaustion (f : HmsosSmoothTest) :
    ∃ n, tsupport (hmsosTestOnProduct f) ⊆ interior (pinnedHeightExhaustionRectangle n).window :=
  isCompact_subset_exhaustion
    (f.2.2.comp_homeomorph (((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans
      (LinearEquiv.finTwoArrow ℝ ℝ)).toContinuousLinearEquiv.toHomeomorph.symm)).isCompact

private theorem pinnedRectangle_restrictOne (μ : ProbabilityMeasure Height) (η : HmsosUnitTest)
    (k : ℕ+) (h : Height) {U W : CorrectionRectangle}
    (hUW : U.window ⊆ W.window) :
    rectangleSobolevRestrictOne hUW ((pinnedHeightSobolevRealization μ k η 1 zero_le_one h).rectangle W) =
      (pinnedHeightSobolevRealization μ k η 1 zero_le_one h).rectangle U := by
  obtain ⟨g, hg⟩ := pinnedHeightSobolevRealization_asL2 μ k η h
  obtain ⟨hU, hUeq⟩ := hg U
  obtain ⟨hW, hWeq⟩ := hg W
  rw [hUeq 1 zero_le_one, hWeq 1 zero_le_one]
  exact rectangleSobolevRestrictOne_ofL2 hUW g hW hU

private theorem pairing_eq_smoothPairingOne {η : HmsosUnitTest}
    (g : HmsosLocalSobolevField 1 η) (U : CorrectionRectangle) (f : HmsosSmoothTest)
    (hf : tsupport (hmsosTestOnProduct f) ⊆ interior U.window) :
    g.pairing f = rectangleSobolevSmoothPairingOne (Subset.rfl : U.window ⊆ U.window)
      f hf (g.rectangle U) :=
  (g.compatible U f hf).2.trans (hasSum_rectangleSobolevSmoothPairingOne U f hf _).tsum_eq

private theorem isClosed_range_localSobolevObservation_one (η : HmsosUnitTest) :
    IsClosed (range (@hmsosLocalSobolevObservation 1 η)) := by
  let Obs := (HmsosSmoothTest → ℝ) ×
    (∀ U : CorrectionRectangle, HmsosRectangleSobolevField U 1)
  let Z : Set Obs := {x | x.1 η.1 = 0}
  let C (U : CorrectionRectangle) (f : HmsosSmoothTest) : Set Obs :=
    ⋂ (hf : tsupport (hmsosTestOnProduct f) ⊆ interior U.window),
      {x | x.1 f = rectangleSobolevSmoothPairingOne (Subset.rfl : U.window ⊆ U.window) f hf (x.2 U)}
  have hZ : IsClosed Z := isClosed_eq ((continuous_apply _).comp continuous_fst) continuous_const
  have hC (U : CorrectionRectangle) (f : HmsosSmoothTest) : IsClosed (C U f) := by
    apply isClosed_iInter
    intro hf
    exact isClosed_eq ((continuous_apply f).comp continuous_fst)
      ((rectangleSobolevSmoothPairingOne (Subset.rfl : U.window ⊆ U.window) f hf).continuous.comp
        ((continuous_apply U).comp continuous_snd))
  have hEq : range (@hmsosLocalSobolevObservation 1 η) = Z ∩ ⋂ U, ⋂ f, C U f := by
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨g.normalized, mem_iInter.mpr fun U => mem_iInter.mpr fun f => mem_iInter.mpr fun hf => ?_⟩
      exact pairing_eq_smoothPairingOne g U f hf
    · rintro ⟨hz, hc⟩
      refine ⟨⟨x.1, x.2, hz, fun U f hf => ?_⟩, rfl⟩
      have h := hasSum_rectangleSobolevSmoothPairingOne U f hf (x.2 U)
      have he := mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hc U) f) hf
      exact ⟨h.summable, he.trans h.tsum_eq.symm⟩
  rw [hEq]
  exact hZ.inter (isClosed_iInter fun U => isClosed_iInter fun f => hC U f)

/-- Compactness reconstruction for the actual pinned samples. The
exhaustion compact set controls all rectangle restrictions and smooth tests.
Closure in the complete product still satisfies the field equations. -/
theorem exists_compact_pinnedHeightFullField_of_exhaustion
    (μ : ProbabilityMeasure Height) (η : HmsosUnitTest)
    (B : Set (∀ n : ℕ, HmsosRectangleSobolevField (pinnedHeightExhaustionRectangle n) 1))
    (hB : IsCompact B) :
    ∃ K : Set (HmsosLocalSobolevField 1 η), IsCompact K ∧
      ∀ (k : ℕ+) (h : Height),
        (fun n => (pinnedHeightSobolevRealization μ k η 1 zero_le_one h).rectangle
          (pinnedHeightExhaustionRectangle n)) ∈ B →
        pinnedHeightSobolevRealization μ k η 1 zero_le_one h ∈ K := by
  classical
  let F := HmsosLocalSobolevField 1 η
  let obs := @hmsosLocalSobolevObservation 1 η
  let X := fun k h => pinnedHeightSobolevRealization μ k η 1 zero_le_one h
  let A : Set F := {g | ∃ (k : ℕ+) (h : Height),
    g = X k h ∧ (fun n => (X k h).rectangle (pinnedHeightExhaustionRectangle n)) ∈ B}
  have hrect (U : CorrectionRectangle) :
      ∃ K : Set (HmsosRectangleSobolevField U 1), IsCompact K ∧ ∀ g ∈ A, g.rectangle U ∈ K := by
    obtain ⟨n, hn⟩ := rectangle_subset_exhaustion U
    let r := rectangleSobolevRestrictOne hn
    refine ⟨(fun b : ∀ n, HmsosRectangleSobolevField (pinnedHeightExhaustionRectangle n) 1 => r (b n)) '' B,
      hB.image (r.continuous.comp (continuous_apply n)), ?_⟩
    rintro _ ⟨k, h, rfl, hb⟩
    exact ⟨_, hb, pinnedRectangle_restrictOne μ η k h hn⟩
  have hsmooth (f : HmsosSmoothTest) :
      ∃ K : Set ℝ, IsCompact K ∧ ∀ g ∈ A, g.pairing f ∈ K := by
    obtain ⟨n, hn⟩ := smoothSupport_subset_exhaustion f
    let p := rectangleSobolevSmoothPairingOne (Subset.rfl :
      (pinnedHeightExhaustionRectangle n).window ⊆ (pinnedHeightExhaustionRectangle n).window) f hn
    refine ⟨(fun b : ∀ n, HmsosRectangleSobolevField (pinnedHeightExhaustionRectangle n) 1 => p (b n)) '' B,
      hB.image (p.continuous.comp (continuous_apply n)), ?_⟩
    rintro _ ⟨k, h, rfl, hb⟩
    exact ⟨_, hb, (pairing_eq_smoothPairingOne (X k h) _ f hn).symm⟩
  choose R hR hAR using hrect
  choose S hS hAS using hsmooth
  let P := (univ.pi S) ×ˢ (univ.pi R)
  have hP : IsCompact P := (isCompact_univ_pi hS).prod (isCompact_univ_pi hR)
  have hsub : obs '' A ⊆ P := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨fun f _ => hAS f g hg, fun U _ => hAR U g hg⟩
  let C := closure (obs '' A)
  have hC : IsCompact C := hP.of_isClosed_subset isClosed_closure
    (closure_minimal hsub hP.isClosed)
  have hC' : C ⊆ range obs := closure_minimal (image_subset_range _ _)
    (isClosed_range_localSobolevObservation_one η)
  have hind : IsInducing obs := ⟨rfl⟩
  refine ⟨obs ⁻¹' C, hind.isCompact_iff.mpr ?_, ?_⟩
  · rwa [image_preimage_eq_of_subset hC']
  · intro k h hb
    exact subset_closure ⟨X k h, ⟨k, h, rfl, hb⟩, rfl⟩

private theorem localSobolevField_t2 (s : ℝ) (η : HmsosUnitTest) :
    T2Space (HmsosLocalSobolevField s η) := by
  have h : IsEmbedding (@hmsosLocalSobolevObservation s η) := ⟨⟨rfl⟩, by
    rintro ⟨p, r, _, _⟩ ⟨p', r', _, _⟩ he
    change (p, r) = (p', r') at he
    cases (Prod.mk.inj he).1
    cases (Prod.mk.inj he).2
    rfl⟩
  exact h.t2Space

private def lowerRectangleOrder (U : CorrectionRectangle) (s : ℝ) (hs : 1 ≤ s)
    (v : HmsosRectangleSobolevField U 1) : HmsosRectangleSobolevField U s := by
  refine ⟨fun j => (hmsosSobolevWeight U s j / hmsosSobolevWeight U 1 j) * v j,
    (lp.memℓp v).mono' fun j => ?_⟩
  have h : hmsosSobolevWeight U s j ≤ hmsosSobolevWeight U 1 j :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [U.eigenvalue_pos j]) (by linarith)
  rw [norm_mul, Real.norm_of_nonneg (div_nonneg (hmsosSobolevWeight_pos U s j).le
    (hmsosSobolevWeight_pos U 1 j).le)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (hmsosSobolevWeight_pos U 1 j)).mpr h)

private theorem lowerRectangleOrder_coefficient (U : CorrectionRectangle) (s : ℝ) (hs : 1 ≤ s)
    (v : HmsosRectangleSobolevField U 1) (j : ℕ × ℕ) :
    HmsosRectangleSobolevField.coefficient (lowerRectangleOrder U s hs v) j =
      HmsosRectangleSobolevField.coefficient v j := by
  change (_ / _ * v j) / _ = _
  field_simp [(hmsosSobolevWeight_pos U 1 j).ne', (hmsosSobolevWeight_pos U s j).ne']

private theorem continuous_lowerRectangleOrder (U : CorrectionRectangle) (s : ℝ) (hs : 1 ≤ s) :
    Continuous (lowerRectangleOrder U s hs) := by
  apply (show LipschitzWith 1 (lowerRectangleOrder U s hs) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro v w
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro j
  let r := hmsosSobolevWeight U s j / hmsosSobolevWeight U 1 j
  change ‖r * v j - r * w j‖ ≤ ‖v j - w j‖
  have h : hmsosSobolevWeight U s j ≤ hmsosSobolevWeight U 1 j :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [U.eigenvalue_pos j]) (by linarith)
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg (div_nonneg
    (hmsosSobolevWeight_pos U s j).le (hmsosSobolevWeight_pos U 1 j).le)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (hmsosSobolevWeight_pos U 1 j)).mpr h)

private def lowerLocalFieldOrder {η : HmsosUnitTest} (s : ℝ) (hs : 1 ≤ s)
    (g : HmsosLocalSobolevField 1 η) : HmsosLocalSobolevField s η :=
  ⟨g.pairing, fun U => lowerRectangleOrder U s hs (g.rectangle U), g.normalized,
    fun U f hf => by simpa only [lowerRectangleOrder_coefficient] using g.compatible U f hf⟩

private theorem continuous_lowerLocalFieldOrder (η : HmsosUnitTest) (s : ℝ) (hs : 1 ≤ s) :
    Continuous (lowerLocalFieldOrder (η := η) s hs) := by
  apply continuous_induced_rng.mpr
  exact (continuous_pi (continuous_hmsosLocalSobolevPairing 1 η)).prodMk
    (continuous_pi fun U => (continuous_lowerRectangleOrder U s hs).comp
      (continuous_hmsosLocalSobolevRectangle 1 η U))

/-- Countable-rectangle tightness from the scalar spectrum of eq. (5.76) [`eq:height-spectral-test`] with no regularity premise on the supplied density. -/
theorem pinnedHeightRectangleExhaustionTightness_of_scalarSpectralDensity
    {μ : ProbabilityMeasure Height} {density : Plane → ℝ} {aStar : ℝ}
    {AD Ld : Plane ≃ₗ[ℝ] Plane} (hspectral : CenteredHeightScalarSpectralDensity μ density aStar AD)
    (hLd : HmsosInverseTranspose AD Ld)
    (hpin : ∀ᵐ h ∂(μ : Measure Height), coefficientRgCenteredHeight μ 0 h = 0)
    (η : HmsosUnitTest) (s : ℝ) (hs : 1 / 2 < s)
    (U : ℕ → CorrectionRectangle) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : Set (∀ n : ℕ, HmsosRectangleSobolevField (U n) s), IsCompact K ∧
      ∀ k : ℕ+,
        ((μ : Measure Height).map (fun h n =>
          (pinnedHeightSobolevRealization μ k η s (by linarith) h).rectangle (U n))) Kᶜ ≤
          ENNReal.ofReal ε := by
  obtain ⟨_, hm, _, hd⟩ := exists_borel_scalarSpectralDensity_of_scalarSpectralDensity hspectral
  exact pinnedHeightRectangleExhaustionTightness_of_measurable_scalarSpectralDensity
    hd hm hLd hpin η s hs U ε hε

/-- Full local tightness from the actual finite-support spectral
identity and its asymptotic (Corollary 5.57 [`cor:height-covariance-limit`]; the proof of Corollary 5.57 [`cor:height-covariance-limit`]). -/
theorem coefficientRgCenteredHeightTightness_of_scalarSpectralDensity
    {μ : ProbabilityMeasure Height} {density : Plane → ℝ} {aStar : ℝ}
    {AD Ld : Plane ≃ₗ[ℝ] Plane} (hspectral : CenteredHeightScalarSpectralDensity μ density aStar AD)
    (hLd : HmsosInverseTranspose AD Ld)
    (hpin : ∀ᵐ h ∂(μ : Measure Height), coefficientRgCenteredHeight μ 0 h = 0) :
    CoefficientRgCenteredHeightTightness μ := by
  intro s hs η
  let _ : T2Space (HmsosLocalSobolevField s η) := localSobolevField_t2 s η
  let X := fun k h => pinnedHeightSobolevRealization μ k η 1 zero_le_one h
  let J := lowerLocalFieldOrder (η := η) s hs.le
  have hmX (k : ℕ+) : Measurable (X k) := measurable_pinnedHeightSobolevRealization μ k η 1 zero_le_one
  have hJ := continuous_lowerLocalFieldOrder η s hs.le
  refine ⟨fun k => J ∘ X k, fun k h => ?_, fun ε hε => ?_⟩
  · have hh := pinnedHeightSobolevRealization_realizes μ k η 1 zero_le_one h
    exact ⟨hh.1, fun U j => (lowerRectangleOrder_coefficient U s hs.le _ j).trans (hh.2 U j)⟩
  · obtain ⟨B, hB, hmass⟩ := pinnedHeightRectangleExhaustionTightness_of_scalarSpectralDensity
      hspectral hLd hpin η 1 (by norm_num) pinnedHeightExhaustionRectangle ε hε
    obtain ⟨K, hK, hmem⟩ := exists_compact_pinnedHeightFullField_of_exhaustion μ η B hB
    refine ⟨J '' K, hK.image hJ, fun k => ?_⟩
    have hm (k : ℕ+) :
        Measurable (fun h n => (X k h).rectangle (pinnedHeightExhaustionRectangle n)) :=
      measurable_pi_iff.mpr fun n =>
        (continuous_hmsosLocalSobolevRectangle 1 η (pinnedHeightExhaustionRectangle n)).measurable.comp (hmX k)
    rw [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_apply (hJ.measurable.comp (hmX k)) (hK.image hJ).isClosed.measurableSet.compl]
    have hsub : (J ∘ X k) ⁻¹' (J '' K)ᶜ ⊆
        (fun h n => (X k h).rectangle (pinnedHeightExhaustionRectangle n)) ⁻¹' Bᶜ := by
      intro h hh he
      exact hh ⟨X k h, hmem k h he, rfl⟩
    apply (measure_mono hsub).trans
    exact (Measure.le_map_apply (hm k).aemeasurable Bᶜ).trans (hmass k)

/-- The log variance, smooth covariance and full local tightness at the
same actual HMSOS diagonal height law, amplitude and inverse transpose.
eq. (5.76) [`eq:height-spectral-test`]; Corollary 5.57 [`cor:height-covariance-limit`]; the proof of Corollary 5.57 [`cor:height-covariance-limit`]. -/
theorem hmsosDiagonalHeightMomentsAndExhaustionTightness_of_scalarSpectralDensity
    (L : StationaryErgodicLozengeLaw) {density : Plane → ℝ} {aStar : ℝ}
    {AD : Plane ≃ₗ[ℝ] Plane}
    (h : CenteredHeightScalarSpectralDensity (hmsosDiagonalHeightLaw L) density aStar AD) :
    ∃ Ld : Plane ≃ₗ[ℝ] Plane, HmsosInverseTranspose AD Ld ∧
      CoefficientRgLogHeightVariance (hmsosDiagonalHeightLaw L) aStar AD Ld ∧
      HmsosDiagonalCovarianceParameters (hmsosDiagonalHeightLaw L) aStar AD Ld ∧
      CoefficientRgCenteredHeightTightness (hmsosDiagonalHeightLaw L) := by
  have hpin := hmsosDiagonalHeightLaw_centered_root L
  obtain ⟨Ld, hLd, hvar, hcov⟩ := coefficientRgHeightMoments_of_scalarSpectralDensity h hpin
  exact ⟨Ld, hLd, hvar, hcov, coefficientRgCenteredHeightTightness_of_scalarSpectralDensity h hLd hpin⟩

end
end TiltedIsing.Impl.Height
end
