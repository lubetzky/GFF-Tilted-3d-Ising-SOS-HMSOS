-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosLeafMatchedSector
public import TiltedIsing.Impl.Transfer.HmsosLeafSpectralVariance
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgCovariance
import TiltedIsing.Impl.Transfer.HmsosTheoremConditional

/-! # Finite-dimensional HMSOS reduction at a common matched member -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Height
open MeasureTheory Filter Topology

noncomputable section

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Height" => (ℤ × ℤ → ℤ)

/-- The scalar spectral-density body at a single matched setup (Theorem 5.54 [`thm:height-spectral-density`]). -/
def HmsosScalarSpectralDensityAt
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (MP : CoefficientRgMatchedFlowParameters) : Prop :=
  ∃ ε r C β₀ : ℝ, 0 < ε ∧ 0 < r ∧ 0 ≤ C ∧ 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → (hβ : β ∈ ((FH K hK).slice β).betaRange) →
      ∀ θ₁ θ₂ : ℝ, (hθ : (θ₁, θ₂) ∈ K) →
        ∀ (ν : StationaryErgodicLozengeLaw) (w : LiquidHoneycombWeights)
          (D : AdaptedInfraredCutoffData) (O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ),
          HmsosCanonicalMatchedSectorAt K hK hβ hθ MP ν w D O →
          ∃ aStar : ℝ, ∃ density : Plane → ℝ, Measurable density ∧
            CenteredHeightScalarSpectralDensity (hmsosDiagonalHeightLaw ν) density
              aStar O.dispersion.AD ∧
            ∀ p ∈ heightSpectralSquare, 0 < ‖p‖ → ‖p‖ < r →
              |density p - aStar / ‖O.dispersion.AD p‖ ^ 2| ≤ C * ‖p‖ ^ (-2 + ε)

/-- Scalar part of `thm:height-spectral-density` (Theorem 5.54 [`thm:height-spectral-density`]).
It evaluates the centered height of the actual canonical prescribed-sector
law at the dispersion of the supplied matched member. The scalar witness
supplies positivity, the punctured asymptotic and the exact finite-test
variance identity. The asymptotic constants and temperature threshold
are uniform on the compact slope set, with `MP` fixed before both. -/
def HmsosScalarSpectralDensityLeaf : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (MP : CoefficientRgMatchedFlowParameters),
    HmsosScalarSpectralDensityAt K hK MP

/-- The joint finite-test GFF limit at a single matched setup (Theorem 5.58 [`thm:dimer-height-gff`]). -/
def HmsosDimerHeightFidiAt
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (MP : CoefficientRgMatchedFlowParameters) : Prop :=
  ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → (hβ : β ∈ ((FH K hK).slice β).betaRange) →
      ∀ θ₁ θ₂ : ℝ, (hθ : (θ₁, θ₂) ∈ K) →
        ∀ (ν : StationaryErgodicLozengeLaw) (w : LiquidHoneycombWeights)
          (D : AdaptedInfraredCutoffData) (O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ),
          HmsosCanonicalMatchedSectorAt K hK hβ hθ MP ν w D O →
          ∀ (aStar : ℝ) (density : Plane → ℝ) (Ld : Plane ≃ₗ[ℝ] Plane),
            CenteredHeightScalarSpectralDensity (hmsosDiagonalHeightLaw ν) density
              aStar O.dispersion.AD →
            HmsosInverseTranspose O.dispersion.AD Ld →
            HasGFFScalingLimit (hmsosDiagonalHeightLaw ν)
              (Real.sqrt (aStar / |LinearMap.det O.dispersion.AD.toLinearMap|)) Ld

/-- Finite-test part of `thm:dimer-height-gff` (Theorem 5.58 [`thm:dimer-height-gff`]).
Use the same law, weight, matched flow, positive spectral coefficient and
inverse transpose as the scalar spectral result. The threshold is
uniform in prescribed slopes, with parameters fixed first. -/
def HmsosDimerHeightFidiLeaf : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (MP : CoefficientRgMatchedFlowParameters),
    HmsosDimerHeightFidiAt K hK MP

/-- Height inputs on a compact slope and liquid weight domain.
The producer selects the shared `MP` before temperature. The inputs give
matched members throughout the weight set, and give the scalar spectrum and
finite-test GFF limit for every eligible member at that setup
(Theorem 5.29 [`thm:matched-bulk-flow`]; Theorem 5.54 [`thm:height-spectral-density`]; Theorem 5.58 [`thm:dimer-height-gff`]). -/
def HmsosHeightInputs : Prop :=
  ∀ K (hK : CompactPositiveSlopes K) (W : CoefficientRgCompactLiquidWeightSet),
    ∃ (MP : CoefficientRgMatchedFlowParameters) (e r C β₀ : ℝ),
      0 < e ∧ 0 < r ∧ 0 ≤ C ∧ 0 < β₀ ∧
      ∀ (β : ℝ), β₀ ≤ β → ∀ (hb : β ∈ ((FH K hK).slice β).betaRange)
        (x y : ℝ) (hθ : (x, y) ∈ K),
        (∀ w ∈ W.weights, ∃ D, ∃ O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ,
          ∃ _ : LinearOrder FieldOccurrence, O.IsMatchedFlowMember MP ((FH K hK).slice β)
            β hb (x, y) (coefficientRgSlopeMemSlice (rangeH K hK) hθ β) w) ∧
        ∀ ν w D (O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ),
          HmsosCanonicalMatchedSectorAt K hK hb hθ MP ν w D O →
          (∃ a, ∃ d : Plane → ℝ, Measurable d ∧
            CenteredHeightScalarSpectralDensity (hmsosDiagonalHeightLaw ν) d a O.dispersion.AD ∧
            ∀ p ∈ heightSpectralSquare, 0 < ‖p‖ → ‖p‖ < r →
              |d p - a / ‖O.dispersion.AD p‖ ^ 2| ≤ C * ‖p‖ ^ (-2 + e)) ∧
          ∀ a (d : Plane → ℝ) (L : Plane ≃ₗ[ℝ] Plane),
            CenteredHeightScalarSpectralDensity (hmsosDiagonalHeightLaw ν) d a O.dispersion.AD →
            HmsosInverseTranspose O.dispersion.AD L →
            HasGFFScalingLimit (hmsosDiagonalHeightLaw ν)
              (Real.sqrt (a / |LinearMap.det O.dispersion.AD.toLinearMap|)) L

/-- The three original height bodies at one producer-selected `MP`. -/
def HeightTriple : Prop :=
  ∀ K (hK : CompactPositiveSlopes K) (W : CoefficientRgCompactLiquidWeightSet),
    ∃ MP : CoefficientRgMatchedFlowParameters,
      HmsosMatchedBulkFlowAt K hK W MP ∧
        HmsosScalarSpectralDensityAt K hK MP ∧ HmsosDimerHeightFidiAt K hK MP

/-- A common threshold is obtained by taking the maximum of the three
thresholds at the shared matched setup. -/
theorem hmsosHeightInputs_iff_heightTriple : HmsosHeightInputs ↔ HeightTriple := by
  constructor
  · intro h K hK W
    obtain ⟨MP, e, r, C, β₀, he, hr, hC, h₀, hdata⟩ := h K hK W
    refine ⟨MP, ⟨β₀, h₀, fun β hβ hb x y hθ => (hdata β hβ hb x y hθ).1⟩,
      ⟨e, r, C, β₀, he, hr, hC, h₀, ?_⟩, ⟨β₀, h₀, ?_⟩⟩
    · intro β hβ hb x y hθ ν w D O hO
      exact ((hdata β hβ hb x y hθ).2 ν w D O hO).1
    · intro β hβ hb x y hθ ν w D O hO
      exact ((hdata β hβ hb x y hθ).2 ν w D O hO).2
  · intro h K hK W
    obtain ⟨MP, ⟨βM, hβM, hM⟩, ⟨e, r, C, βS, he, hr, hC, _, hS⟩, ⟨βG, _, hG⟩⟩ :=
      h K hK W
    refine ⟨MP, e, r, C, max βM (max βS βG), he, hr, hC,
      hβM.trans_le (le_max_left _ _), fun β hβ hb x y hθ => ?_⟩
    have hge := (le_max_right βM (max βS βG)).trans hβ
    refine ⟨hM β ((le_max_left _ _).trans hβ) hb x y hθ, ?_⟩
    intro ν w D O hO
    exact ⟨hS β ((le_max_left _ _).trans hge) hb x y hθ ν w D O hO,
      hG β ((le_max_right _ _).trans hge) hb x y hθ ν w D O hO⟩

/-- The original three leaves provide the inputs by using the parameters
selected by the bulk-flow leaf for both height conclusions. -/
theorem hmsosHeightInputs_of_rgLeaves
    (hflow : HmsosMatchedBulkFlowLeaf) (hspectral : HmsosScalarSpectralDensityLeaf)
    (hfidi : HmsosDimerHeightFidiLeaf) : HmsosHeightInputs :=
  hmsosHeightInputs_iff_heightTriple.mpr fun K hK W => by
    obtain ⟨MP, hMP⟩ := hflow K hK W
    exact ⟨MP, hMP, hspectral K hK MP, hfidi K hK MP⟩

/-- Canonical matched members with the spectrum and finite-dimensional
limits at the same producer-selected parameters. -/
theorem hmsosCanonicalMatchedSector_of_fixedSector_and_heightInputs
    (hsector : HmsosFixedSectorLeaf) (hheight : HmsosHeightInputs)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ Cr s₀ : ℝ, 0 < Cr ∧ 0 < s₀ ∧
      ∃ MP : CoefficientRgMatchedFlowParameters,
        (HmsosScalarSpectralDensityAt K hK MP ∧ HmsosDimerHeightFidiAt K hK MP) ∧
        ∃ β₀ : ℝ, 0 < β₀ ∧
          ∀ β : ℝ, β₀ ≤ β → (hβ : β ∈ ((FH K hK).slice β).betaRange) →
            ∀ θ₁ θ₂ : ℝ, (hθ : (θ₁, θ₂) ∈ K) →
              ∃ (ν : StationaryErgodicLozengeLaw) (w : LiquidHoneycombWeights)
                (D : AdaptedInfraredCutoffData) (O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ),
                HmsosCanonicalMatchedSectorAt K hK hβ hθ MP ν w D O ∧
                (∀ i : Fin 3, lozengeOrientationDensity ν i = coefficientRgDensity θ₁ θ₂ i) ∧
                ∃ response : CoefficientRgBulkSourceResponseData ν,
                  response.C ≤ Cr ∧ s₀ ≤ response.s₀ :=
  hmsosCanonicalMatchedSector_of_fixedSector_and_flowWith hsector K hK
    (fun MP => HmsosScalarSpectralDensityAt K hK MP ∧ HmsosDimerHeightFidiAt K hK MP)
    (hmsosHeightInputs_iff_heightTriple.mp hheight K hK)

/-- Finite-test covariance and log variance for each fixed-zero eligible member at `MP`. -/
def HmsosEveryMatchedCovarianceFidiAt
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (MP : CoefficientRgMatchedFlowParameters) : Prop :=
  ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → (hβ : β ∈ ((FH K hK).slice β).betaRange) →
      ∀ θ₁ θ₂ : ℝ, (hθ : (θ₁, θ₂) ∈ K) →
        ∀ (ν : StationaryErgodicLozengeLaw), HmsosMixingLozengeLaw ν →
          CoefficientRgPrescribedSectorLocalLimit ((FH K hK).slice β) hβ θ₁ θ₂
            (coefficientRgSlopeMemSlice (rangeH K hK) hθ β) ν →
          ∀ w : LiquidHoneycombWeights,
            CoefficientRgCanonicalInfiniteVolumeLaw ((FH K hK).slice β) hβ
              (coefficientRgSlopeMemSlice (rangeH K hK) hθ β) w ν →
            ∀ dispersion : CoefficientRgMatchedLinearDispersion,
              CoefficientRgMatchedDispersionAt ((FH K hK).slice β) β hβ θ₁ θ₂
                (coefficientRgSlopeMemSlice (rangeH K hK) hθ β) MP w dispersion →
              ∃ (aStar : ℝ) (Ld : Plane ≃ₗ[ℝ] Plane),
                HmsosDiagonalCovarianceParameters (hmsosDiagonalHeightLaw ν) aStar dispersion.AD Ld ∧
                CoefficientRgLogHeightVariance (hmsosDiagonalHeightLaw ν) aStar dispersion.AD Ld

/-- Covariance and logarithmic variance on the HMSOS families for every
dispersion satisfying the production eligibility predicate (Corollary 5.57 [`cor:height-covariance-limit`]).
The finite-dimensional interface drops the Sobolev tightness clause. -/
def HmsosEveryMatchedCovarianceFidiStatement : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (MP : CoefficientRgMatchedFlowParameters),
    HmsosEveryMatchedCovarianceFidiAt K hK MP

/-- The HMSOS height law is the pushforward of the matching law by its
origin-rooted height. Centering at the sitewise mean preserves that root. -/
private theorem diagonalHeightLaw_centeredRoot (L : StationaryErgodicLozengeLaw) :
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

/-- The scalar spectrum at `MP` gives finite-test covariance and log
variance for every eligible fixed-zero dispersion at those parameters. -/
theorem hmsosEveryMatchedCovarianceFidiAt_of_spectrum
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {MP : CoefficientRgMatchedFlowParameters}
    (h : HmsosScalarSpectralDensityAt K hK MP) : HmsosEveryMatchedCovarianceFidiAt K hK MP := by
  obtain ⟨_, _, _, β₀, _, _, _, h₀, hs⟩ := h
  refine ⟨β₀, h₀, fun β hge hb θ₁ θ₂ hθ ν hm hp w hc dispersion hmatched => ?_⟩
  obtain ⟨D, O, rfl, _, hO⟩ := hmatched
  obtain ⟨aStar, density, hmeas, hspec, _⟩ :=
    hs β hge hb θ₁ θ₂ hθ ν w D O ⟨hm, hp, hc, hO⟩
  obtain ⟨Ld, _, hlog, hcov⟩ := coefficientRgHeightMoments_of_measurable_scalarSpectralDensity
    hspec hmeas (diagonalHeightLaw_centeredRoot ν)
  exact ⟨aStar, Ld, hcov, hlog⟩

/-- The universal scalar leaf gives covariance and log variance
at each caller-selected matched setup. -/
theorem hmsosEveryMatchedCovarianceFidi_of_spectrum
    (h : HmsosScalarSpectralDensityLeaf) : HmsosEveryMatchedCovarianceFidiStatement :=
  fun K hK MP => hmsosEveryMatchedCovarianceFidiAt_of_spectrum (h K hK MP)

private def planeProductEquiv : Plane ≃L[ℝ] DiagonalPoint :=
  ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans
    (LinearEquiv.finTwoArrow ℝ ℝ)).toContinuousLinearEquiv

private theorem log_norm_difference_le (e : Plane ≃L[ℝ] DiagonalPoint) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y : Plane,
      |Real.log (2 + ‖y‖) - Real.log (2 + ‖e y‖)| ≤ D := by
  let K : ℝ := max 1 (max ‖(e : Plane →L[ℝ] DiagonalPoint)‖
    ‖(e.symm : DiagonalPoint →L[ℝ] Plane)‖)
  have hK : 1 ≤ K := le_max_left _ _
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  refine ⟨Real.log K, Real.log_nonneg hK, fun y => ?_⟩
  have hforward : ‖e y‖ ≤ K * ‖y‖ :=
    (e : Plane →L[ℝ] DiagonalPoint).le_opNorm y |>.trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))
  have hbackward : ‖y‖ ≤ K * ‖e y‖ := by
    calc
      ‖y‖ = ‖e.symm (e y)‖ := by rw [e.symm_apply_apply]
      _ ≤ _ := (e.symm : DiagonalPoint →L[ℝ] Plane).le_opNorm (e y) |>.trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))
  have hlog (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ K * b) :
      Real.log (2 + a) ≤ Real.log K + Real.log (2 + b) := by
    rw [← Real.log_mul hKpos.ne' (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  exact abs_le.mpr ⟨by linarith [hlog _ _ (norm_nonneg (e y)) (norm_nonneg y) hforward],
    by linarith [hlog _ _ (norm_nonneg y) (norm_nonneg (e y)) hbackward]⟩

/-- The variance clause supplies the existing moment input. The equivalence
between the product and Euclidean norms changes only the uniform error. -/
theorem hmsosLogarithmicVarianceInput_of_logVariance
    (L : StationaryErgodicLozengeLaw) (aStar : ℝ) (AD Ld : Plane ≃ₗ[ℝ] Plane)
    (ha : 0 < aStar) (h : CoefficientRgLogHeightVariance (hmsosDiagonalHeightLaw L) aStar AD Ld) :
    LogarithmicHeightVarianceInput L := by
  obtain ⟨B, hB, hv⟩ := hmsosDiagonalHeightVariance_of_coefficientRgLogHeightVariance L aStar AD Ld h
  obtain ⟨D, hD, hnorm⟩ := log_norm_difference_le planeProductEquiv
  let d := |LinearMap.det AD.toLinearMap|
  have hdet : LinearMap.det AD.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have hd : 0 < d := abs_pos.mpr hdet
  let A := aStar / (Real.pi * d)
  let T := (planeProductEquiv.symm.trans Ld.toContinuousLinearEquiv).trans planeProductEquiv
  refine ⟨aStar, d, T, B + |A| * D, ha, hd, by positivity, fun x => ?_⟩
  let y : Plane := Ld (WithLp.toLp 2 ![(x.1 : ℝ), (x.2 : ℝ)])
  have hx : T (diagonalPointOfHexCoord x) = planeProductEquiv y := by
    change planeProductEquiv (Ld (planeProductEquiv.symm (diagonalPointOfHexCoord x))) = _
    congr 1
  rw [hx]
  calc
    _ = |(coordinateChangeGSecondMoment L (diagonalPointOfHexCoord x) -
        A * Real.log (2 + ‖y‖)) +
        A * (Real.log (2 + ‖y‖) - Real.log (2 + ‖planeProductEquiv y‖))| := by
          congr 1
          change _ - A * _ = _
          ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hv x)
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hnorm y) (abs_nonneg _)))

/-- The finite-dimensional diagonal data actually consumed in the
physical transfer (§6.3.1 [`sec:hmsos-reconstruction`]; §6.1 [`sec:quantitative-coordinate-change`]).
All components use the same law, spectral coefficient and dispersion. -/
def HmsosDiagonalFidiStatement : Prop :=
  ∀ θ₁ θ₂ : ℝ, 0 < θ₁ → 0 < θ₂ →
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∃ ν : StationaryErgodicLozengeLaw,
        HmsosDiagonalReferenceLimit β θ₁ θ₂ ν ∧
        ∃ (aStar : ℝ) (AD Ld : Plane ≃ₗ[ℝ] Plane),
          0 < aStar ∧
          CoefficientRgLogHeightVariance (hmsosDiagonalHeightLaw ν) aStar AD Ld ∧
          HasGFFScalingLimit (hmsosDiagonalHeightLaw ν)
            (Real.sqrt (aStar / |LinearMap.det AD.toLinearMap|)) Ld

/-- The actual canonical law and the same matched member enter both
the scalar spectral calculation and the finite-test limit. -/
theorem hmsosDiagonalFidi_of_fixedSector_and_heightInputs
    (hsector : HmsosFixedSectorLeaf) (hheight : HmsosHeightInputs) :
    HmsosDiagonalFidiStatement := by
  intro θ₁ θ₂ hθ₁ hθ₂
  let K : Set (ℝ × ℝ) := {(θ₁, θ₂)}
  have hK : CompactPositiveSlopes K := by
    refine ⟨isCompact_singleton, ?_⟩
    rintro _ rfl
    exact ⟨hθ₁, hθ₂⟩
  have hθ : (θ₁, θ₂) ∈ K := Set.mem_singleton _
  have hi := (interfaceLiftFirst_positiveSlopeNeighborhood K hK).choose_spec.2 hθ
  obtain ⟨_, _, _, _, _, ⟨hspectral, hfidi⟩, βM, hβM, hM⟩ :=
    hmsosCanonicalMatchedSector_of_fixedSector_and_heightInputs hsector hheight K hK
  obtain ⟨_, _, _, βS, _, _, _, _, hS⟩ := hspectral
  obtain ⟨βG, _, hG⟩ := hfidi
  let βF := (hmsosRgVerifiedCore (expandedSlopes K hK)
    (expandedSlopes_positive K hK)).betaThreshold
  refine ⟨max (max βM βS) (max βG βF),
    hβM.trans_le ((le_max_left βM βS).trans (le_max_left _ _)), fun β hge => ?_⟩
  have hMS := (le_max_left (max βM βS) (max βG βF)).trans hge
  have hGF := (le_max_right (max βM βS) (max βG βF)).trans hge
  have hb : β ∈ ((FH K hK).slice β).betaRange := (le_max_right _ _).trans hGF
  obtain ⟨ν, w, D, O, hO, _, _⟩ := hM β ((le_max_left _ _).trans hMS) hb θ₁ θ₂ hθ
  obtain ⟨aStar, density, hm, hs, _⟩ := hS β ((le_max_right _ _).trans hMS) hb θ₁ θ₂ hθ ν w D O hO
  obtain ⟨Ld, hLd, hlog, _⟩ := coefficientRgHeightMoments_of_measurable_scalarSpectralDensity
    hs hm (diagonalHeightLaw_centeredRoot ν)
  exact ⟨ν, hmsosDiagonalReferenceLimit_of_prescribedSector
      (expandedSlopes_positive K hK) hb hi ν hO.2.1,
    aStar, O.dispersion.AD, Ld, hs.amplitude_pos, hlog,
    hG β ((le_max_left _ _).trans hGF) hb θ₁ θ₂ hθ ν w D O hO aStar density Ld hs hLd⟩

/-- The original leaves also give the physical diagonal finite-test limit. -/
theorem hmsosDiagonalFidi_of_rgLeaves
    (hsector : HmsosFixedSectorLeaf) (hflow : HmsosMatchedBulkFlowLeaf)
    (hspectral : HmsosScalarSpectralDensityLeaf) (hfidi : HmsosDimerHeightFidiLeaf) :
    HmsosDiagonalFidiStatement :=
  hmsosDiagonalFidi_of_fixedSector_and_heightInputs hsector
    (hmsosHeightInputs_of_rgLeaves hflow hspectral hfidi)

/-- The named open leaves for the physical finite-dimensional theorem. -/
structure HmsosMilestoneBLeaves : Prop where
  localLeaves : HmsosMilestoneALeaves
  heightInputs : HmsosHeightInputs

/-- Frozen HMSOS conclusion (Theorem 1 [`thm:gff-limits`]), from the local and
finite-dimensional diagonal results and the physical witness tail. -/
theorem hmsos_gff_limits_of_local_tail_and_diagonalFidi
    (hloc : HmsosDiagonalLocalStatement) (htail : HmsosPhysicalReferenceWitnessTail)
    (hdiag : HmsosDiagonalFidiStatement)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (Θ : ℕ+ → ℕ+ × ℕ+) (hΘ : IsAdmissibleWinding θ₁ θ₂ Θ) :
    ∃ β₀ : ℝ, ∀ β : ℝ, 0 < β → β₀ ≤ β →
      ∃ μ : ProbabilityMeasure Height,
        ConvergesLocally (fun n ↦ hmsosLaw β n (Θ n).1 (Θ n).2) μ ∧
        (∀ x : ℤ × ℤ, Integrable (fun h : Height ↦ (h x : ℝ)) (μ : Measure Height)) ∧
        ∃ s : ℝ, 0 < s ∧ ∃ L : Plane ≃ₗ[ℝ] Plane, HasGFFScalingLimit μ s L := by
  obtain ⟨β₁, C, c, c', Cp, _, h₁⟩ :=
    hmsosPhysicalCoupling_of_local_and_tail hloc htail θ₁ θ₂ hθ₁ hθ₂
  obtain ⟨β₂, _, h₂⟩ := hdiag θ₁ θ₂ hθ₁ hθ₂
  refine ⟨max β₁ β₂, fun β hβ hge => ?_⟩
  obtain ⟨R, μ, hmix, hR, hρ, hl, hstat, herg, hroot, hPalm, hb⟩ :=
    h₁ β ((le_max_left _ _).trans hge)
  obtain ⟨ν, hν, aStar, AD, Ld, ha, hlog, hgff⟩ := h₂ β ((le_max_right _ _).trans hge)
  have he := hmsosDiagonalReferenceLimit_unique hβ hθ₁ hθ₂ hR hν
  subst ν
  have hs := hmsosRootedSiteIntegrable_of_coupling R β C c c' Cp μ hstat hPalm hb
  have hdisp : Integrable (fun p : Height × Height => (hmsosTransferDisplacement p 0 : ℝ))
      (μ : Measure (Height × Height)) := by
    have hi : Integrable (fun z : ℤ => (z : ℝ))
        (hmsosPhysicalCouplingDisplacementLaw μ : Measure ℤ) := by
      apply (integrable_norm_iff (measurable_of_countable _).aestronglyMeasurable).mp
      simpa only [Real.rpow_one, Real.norm_eq_abs] using (hb.2 1 (by norm_num)).1
    exact (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
      hmsosPhysicalPairDisplacement_continuous.measurable.aemeasurable).mp hi
  have h0 : Integrable (fun p : Height × Height => (p.2 0 : ℝ)) (μ : Measure (Height × Height)) := by
    apply hdisp.congr
    filter_upwards [hroot] with p hp
    simp [hmsosTransferDisplacement, hp]
  have hcommon (z : HexCoord) :
      Integrable (fun p : Height × Height => (p.2 z : ℝ)) (μ : Measure (Height × Height)) := by
    have hi : Integrable (fun p => (hmsosPhysicalRootedHeight p z : ℝ) + (p.2 0 : ℝ))
        (μ : Measure (Height × Height)) := (hs z).add h0
    simpa [hmsosPhysicalRootedHeight] using hi
  have hgrad (i : Fin 2) :
      Integrable (fun φ : Height => ((φ (physicalSlopeBaseStep i) - φ 0 : ℤ) : ℝ))
        (μ.map Prod.fst : Measure Height) ∧
      (∫ φ : Height, ((φ (physicalSlopeBaseStep i) - φ 0 : ℤ) : ℝ)
        ∂(μ.map Prod.fst : Measure Height)) =
          -lozengeOrientationDensity R i.castSucc / lozengeOrientationDensity R 2 := by
    have hPalmP : (μ.map Prod.fst : Measure Height) =
        (hmsosTransferPalmMeasure R).map physicalPalmReferenceHeight := hPalm
    rw [hPalmP]
    exact hmsosPalmReference_mean_slopes R i
  have hvariance := hmsosLogarithmicVarianceInput_of_logVariance R aStar AD Ld ha hlog
  have htransfer := hmsosPhysicalHeightTransferFidi R hmix
    (hmsosGffPhysicalTransfer_heightMoment_of_logarithmicVariance R hvariance)
    (hmsosDiagonalHeightLaw R) (μ.map Prod.fst) rfl hPalm hgrad
    _ Ld (hmsosPhysicalCoordinateEquiv R) (hmsosPhysicalCoordinateEquiv_formula R) hgff
  have hg := htransfer.2 μ rfl (hmsosPhysicalCoupling_stationaryErgodicDisplacement μ hstat herg)
    (hmsosPhysicalCoupling_square_integrable β μ C c c' Cp hb)
  have hdet : LinearMap.det AD.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have hρpos : 0 < lozengeOrientationDensity R 2 := by
    rw [hρ 2]
    exact (physical_coordinate_matrix θ₁ θ₂ hθ₁ hθ₂).2
  have hAmp := div_pos (Real.sqrt_pos_of_pos (div_pos ha (abs_pos.mpr hdet))) hρpos
  refine ⟨μ.map hmsosPhysicalRootedHeight,
    hmsosPhysicalRootedLocalLimit_convergesLocally β θ₁ θ₂ hβ Θ hΘ _
      (hmsosPhysicalJointLocalLimit_rootedMarginal β θ₁ θ₂ μ hl),
    ?_, _, hAmp, _,
    hmsosHasGFFScalingLimit_selfRoot μ hcommon _ _ hg⟩
  intro z
  rw [ProbabilityMeasure.toMeasure_map]
  have hm : Measurable (fun h : Height => (h z : ℝ)) :=
    (measurable_of_countable (fun k : ℤ => (k : ℝ))).comp (measurable_pi_apply z)
  exact (integrable_map_measure hm.aestronglyMeasurable
    hmsosPhysicalRootedHeight_continuous.measurable.aemeasurable).mpr (hs z)

/-- The full Theorem 1 conclusion at the actual HMSOS law (Theorem 1 [`thm:gff-limits`]). The leaves are the fields of `HmsosMilestoneBLeaves`. -/
theorem hmsos_gff_limits_of_milestoneBLeaves
    (h : HmsosMilestoneBLeaves)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (Θ : ℕ+ → ℕ+ × ℕ+) (hΘ : IsAdmissibleWinding θ₁ θ₂ Θ) :
    ∃ β₀ : ℝ, ∀ β : ℝ, 0 < β → β₀ ≤ β →
      ∃ μ : ProbabilityMeasure (ℤ × ℤ → ℤ),
        ConvergesLocally (fun n ↦ hmsosLaw β n (Θ n).1 (Θ n).2) μ ∧
        (∀ x : ℤ × ℤ, Integrable (fun h : ℤ × ℤ → ℤ ↦ (h x : ℝ)) (μ : Measure (ℤ × ℤ → ℤ))) ∧
        ∃ s : ℝ, 0 < s ∧
          ∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
            HasGFFScalingLimit μ s L :=
  hmsos_gff_limits_of_local_tail_and_diagonalFidi
    (hmsosDiagonalLocal_of_fixedSector h.localLeaves.fixedSector)
    (hmsosPhysicalReferenceWitnessTail_of_envelopeLeaf h.localLeaves.envelopeWitnessTail)
    (hmsosDiagonalFidi_of_fixedSector_and_heightInputs h.localLeaves.fixedSector h.heightInputs) θ₁ θ₂ hθ₁ hθ₂ Θ hΘ

end
end TiltedIsing.Impl.Transfer
end
