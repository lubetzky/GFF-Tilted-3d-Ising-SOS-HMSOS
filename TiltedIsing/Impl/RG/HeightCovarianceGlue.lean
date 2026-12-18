-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Height.HeightSpectralDensityFinal
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightPairSource
public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferDiagonalStatement
import TiltedIsing.Impl.Transfer.HmsosDiagonalInterpolationBridge
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmPatch
import Mathlib.Tactic

/-!
# glue: the height covariance of the actual law from the edge spectral density

The identification of the lattice increment `packet8HeightIncrement ν M x i` of the actual
density-centered height with the centered increment `centeredHeightIncrement μ x i (matchingHeight M)`
of the integer diagonal height law `μ = hmsosDiagonalHeightLaw ν`, the normalization and unit
increment bounds `hpin`, `hinc` for `μ`, the increment covariance `hcov` of
`centeredHeightScalarSpectralDensity_of_edgeExpansion` from the edge spectral density
(`EdgeSpectralDensity.fourier`) via `packet8HeightPair_fourier_of_edgeFourier`, and the composed
conditional theorem `hmsosDiagonalHeightScalarSpectralDensity_of_edgeExpansion`.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Lozenge Transfer TiltedIsing.Impl.Height MeasureTheory

noncomputable section

local notation "Plane" => HeightTestPlane

/-- The raw integer height field is measurable on the matching carrier. -/
theorem measurable_matchingHeightField :
    Measurable (fun M : PlaneHoneycombMatching => matchingHeight M) :=
  (continuous_pi fun z => hmsosMatchingHeight_continuous z).measurable

/-- The measure of the integer diagonal height law is the pushforward of the matching law. -/
theorem hmsosDiagonalHeightLaw_toMeasure (ν : StationaryErgodicLozengeLaw) :
    (hmsosDiagonalHeightLaw ν : Measure (ℤ × ℤ → ℤ)) =
      ν.measure.map (fun M : PlaneHoneycombMatching => matchingHeight M) :=
  ProbabilityMeasure.toMeasure_map _

/-- The height mean at a site under the diagonal height law is the matching mean. -/
theorem hmsosDiagonalHeightLaw_integral (ν : StationaryErgodicLozengeLaw) (y : ℤ × ℤ) :
    ∫ g, (g y : ℝ) ∂(hmsosDiagonalHeightLaw ν : Measure (ℤ × ℤ → ℤ)) =
      ∫ M, (matchingHeight M y : ℝ) ∂ν.measure := by
  rw [hmsosDiagonalHeightLaw_toMeasure]
  refine integral_map measurable_matchingHeightField.aemeasurable ?_
  exact (Measurable.of_discrete.comp (measurable_pi_apply y)).aestronglyMeasurable

/-- The actual density-centered height increment is the centered increment of the integer
diagonal height law, at every matching. -/
theorem packet8HeightIncrement_eq_centeredHeightIncrement (ν : StationaryErgodicLozengeLaw)
    (M : PlaneHoneycombMatching) (x : HexCoord) (i : Fin 2) :
    packet8HeightIncrement ν M x i =
      centeredHeightIncrement (hmsosDiagonalHeightLaw ν) x i (fun z => matchingHeight M z) := by
  have hstep : packet8HeightStep i = heightStep i := rfl
  unfold packet8HeightIncrement centeredHeightIncrement coefficientRgCenteredHeight
  rw [quantitativeCoordinateChangeG_lattice_centered, quantitativeCoordinateChangeG_lattice_centered,
    hmsosDiagonalHeightLaw_integral, hmsosDiagonalHeightLaw_integral, hstep]

/-- The diagonal height law is rooted. -/
theorem hmsosDiagonalHeightLaw_pin (ν : StationaryErgodicLozengeLaw) :
    ∀ᵐ h ∂(hmsosDiagonalHeightLaw ν : Measure (ℤ × ℤ → ℤ)), h 0 = 0 := by
  have hset : MeasurableSet {h : ℤ × ℤ → ℤ | h 0 = 0} :=
    measurableSet_eq_fun (measurable_pi_apply (0 : ℤ × ℤ)) measurable_const
  rw [hmsosDiagonalHeightLaw_toMeasure,
    ae_map_iff (p := fun h : ℤ × ℤ → ℤ => h 0 = 0) measurable_matchingHeightField.aemeasurable
      hset]
  exact ae_of_all _ fun M => matchingHeight_zero M

/-- Forward height increments of the diagonal height law are in `{0, -1}`, so of modulus at most
one. -/
theorem hmsosDiagonalHeightLaw_increment (ν : StationaryErgodicLozengeLaw) (x : ℤ × ℤ)
    (i : Fin 2) :
    ∀ᵐ h ∂(hmsosDiagonalHeightLaw ν : Measure (ℤ × ℤ → ℤ)),
      |((h (x + heightStep i) : ℤ) : ℝ) - (h x : ℝ)| ≤ 1 := by
  have hmeas : Measurable (fun h : ℤ × ℤ → ℤ =>
      |((h (x + heightStep i) : ℤ) : ℝ) - (h x : ℝ)|) :=
    ((Measurable.of_discrete.comp (measurable_pi_apply (x + heightStep i))).sub
      (Measurable.of_discrete.comp (measurable_pi_apply x))).abs
  rw [hmsosDiagonalHeightLaw_toMeasure,
    ae_map_iff measurable_matchingHeightField.aemeasurable (measurableSet_le hmeas measurable_const)]
  refine ae_of_all _ fun M => ?_
  fin_cases i
  · have h := matchingHeight_east M x
    change |((matchingHeight M (x + (1, 0)) : ℤ) : ℝ) - (matchingHeight M x : ℝ)| ≤ 1
    rw [h]
    simp only [matchingEastStep]
    split_ifs <;> norm_num
  · have h := matchingHeight_north M x
    change |((matchingHeight M (x + (0, 1)) : ℤ) : ℝ) - (matchingHeight M x : ℝ)| ≤ 1
    rw [h]
    simp only [matchingNorthStep]
    split_ifs <;> norm_num

/-- The edge Fourier input `hEdge` of `packet8HeightPair_fourier_of_edgeFourier`, from an edge
spectral density. -/
theorem packet8_hEdge_of_edgeSpectralDensity {ν : StationaryErgodicLozengeLaw}
    {F : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ} (hF : EdgeSpectralDensity ν F)
    (e f : CoefficientRgEdge) :
    Complex.ofReal (∫ M, packet8CenteredEdgePair ν e f M ∂ν.measure) =
      (∫ p in heightSpectralSquare, heightTestPhase p (e.1 - f.1) *
          (fun (p : HeightTestPlane) (r s : Fin 3) => F r s (momentumTorusPoint p)) p e.2 f.2) /
        (((2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
  rw [packet8CenteredEdgePair_integral_eq_cumulant]
  exact hF.fourier e f

/-- The increment covariance `hcov` of `centeredHeightScalarSpectralDensity_of_edgeExpansion` for
the integer diagonal height law of `ν`, from the edge spectral density of `ν`. -/
theorem hmsosDiagonalHeightLaw_incrementCovariance {ν : StationaryErgodicLozengeLaw}
    {F : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ} (hF : EdgeSpectralDensity ν F)
    (x y : ℤ × ℤ) (i j : Fin 2) :
    (((2 * Real.pi) ^ 2 : ℝ) : ℂ) *
      ((∫ h, centeredHeightIncrement (hmsosDiagonalHeightLaw ν) x i h *
          centeredHeightIncrement (hmsosDiagonalHeightLaw ν) y j h
          ∂(hmsosDiagonalHeightLaw ν : Measure (ℤ × ℤ → ℤ)) : ℝ) : ℂ) =
      ∫ p in heightSpectralSquare, heightTestPhase p (x - y) * incrementSpectralMatrix F p i j := by
  have hE := packet8HeightPair_fourier_of_edgeFourier ν
    (fun (p : HeightTestPlane) (r s : Fin 3) => F r s (momentumTorusPoint p))
    (packet8_hEdge_of_edgeSpectralDensity hF) x y i j
  have hint : (∫ h, centeredHeightIncrement (hmsosDiagonalHeightLaw ν) x i h *
        centeredHeightIncrement (hmsosDiagonalHeightLaw ν) y j h
        ∂(hmsosDiagonalHeightLaw ν : Measure (ℤ × ℤ → ℤ))) =
      ∫ M, packet8HeightIncrement ν M x i * packet8HeightIncrement ν M y j ∂ν.measure := by
    rw [hmsosDiagonalHeightLaw_toMeasure]
    have hm : Measurable (fun h : ℤ × ℤ → ℤ =>
        centeredHeightIncrement (hmsosDiagonalHeightLaw ν) x i h *
          centeredHeightIncrement (hmsosDiagonalHeightLaw ν) y j h) := by
      unfold centeredHeightIncrement coefficientRgCenteredHeight
      exact (((Measurable.of_discrete.comp (measurable_pi_apply _)).sub measurable_const).sub
        ((Measurable.of_discrete.comp (measurable_pi_apply _)).sub measurable_const)).mul
        (((Measurable.of_discrete.comp (measurable_pi_apply _)).sub measurable_const).sub
        ((Measurable.of_discrete.comp (measurable_pi_apply _)).sub measurable_const))
    rw [integral_map measurable_matchingHeightField.aemeasurable hm.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun M => ?_)
    simp only [packet8HeightIncrement_eq_centeredHeightIncrement]
  rw [hint]
  have hpi : (((2 * Real.pi) ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
    exact_mod_cast this.ne'
  rw [hE, mul_div_cancel₀ _ hpi]
  rfl

/-- The height spectral density of the integer diagonal height law of `ν` from an edge spectral
density of `ν` and its low-momentum expansion `EdgeSpectralExpansion` (the one named input, the
conclusion of `lem:low-momentum-density-comparison`). -/
theorem hmsosDiagonalHeightScalarSpectralDensity_of_edgeExpansion
    {ν : StationaryErgodicLozengeLaw} (B : CoefficientRgBulkSourceResponseData ν)
    {F : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ} (hF : EdgeSpectralDensity ν F)
    (AD : Plane ≃ₗ[ℝ] Plane)
    (hexp : EdgeSpectralExpansion (fun p r s => F r s (momentumTorusPoint p)) AD) :
    ∃ (density : Plane → ℝ) (a : ℝ),
      CenteredHeightScalarSpectralDensity (hmsosDiagonalHeightLaw ν) density a AD :=
  centeredHeightScalarSpectralDensity_of_edgeExpansion B hF (hmsosDiagonalHeightLaw ν)
    (hmsosDiagonalHeightLaw_pin ν) (hmsosDiagonalHeightLaw_increment ν)
    (hmsosDiagonalHeightLaw_incrementCovariance hF) AD hexp

end

end TiltedIsing.Impl.RG

end
