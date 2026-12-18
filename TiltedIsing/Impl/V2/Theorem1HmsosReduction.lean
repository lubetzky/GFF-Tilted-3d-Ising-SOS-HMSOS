-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Frozen.V2.Defs.ColdUniform
public import TiltedIsing.Frozen.V2.Defs.HmsosCase
public import TiltedIsing.Impl.V2.CoefficientRgProjection
public import TiltedIsing.Impl.V2.PhysicalLocalLimitStatement
public import TiltedIsing.Impl.Transfer.PhysicalRgApplicationClauses
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitRootedMarginal
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitStationarity
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgApplication
import TiltedIsing.Impl.V2.CoefficientRgCore
import all TiltedIsing.Impl.Transfer.HmsosLeafLocalTransfer
import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferCoupling
import TiltedIsing.Impl.Transfer.HmsosPhysicalHeightTransferFidiTheorem
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmSlopes
import TiltedIsing.Impl.Transfer.HmsosTheoremConditional

/-! # Consumer for the uniform HMSOS application and physical coupling -/

@[expose] public section

namespace TiltedIsing.V2

open MeasureTheory Filter
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51
  TiltedIsing.Impl.Transfer TiltedIsing.Impl.Transfer.PhysicalRg

local notation "Height" => (ℤ × ℤ → ℤ)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Sector" => (ℝ → ℝ → ℝ → StationaryErgodicLozengeLaw → Prop)

/-- The diagonal sector law with the variance and both field limits on the same parameters
(Theorem 5.1 [`thm:coefficient-rg`]; §6 [`sec:transfer`]). -/
def DiagonalHeightAt (sector : Sector) (β θ₁ θ₂ : ℝ) : Prop :=
  ∃ ν : StationaryErgodicLozengeLaw, sector β θ₁ θ₂ ν ∧ HmsosMixingLozengeLaw ν ∧
    HmsosDiagonalHeightSecondMoment ν ∧
    ∃ σ : ℝ, 0 < σ ∧ ∃ L : Plane ≃ₗ[ℝ] Plane,
      CoefficientRgLogHeightVariance (hmsosDiagonalHeightLaw ν) (σ ^ 2)
        (LinearEquiv.refl ℝ Plane) L ∧
      HasGFFScalingLimit (hmsosDiagonalHeightLaw ν) σ L ∧
      LocalGffLimit (hmsosDiagonalHeightLaw ν) σ L

/-- Apply coefficient RG to the model family on a compact positive slope window, retaining
the common diagonal parameters (Theorem 1 [`thm:gff-limits`]; Theorem 5.1 [`thm:coefficient-rg`]; §6 [`sec:transfer`]).
Instantiate with the physical sector for package C. -/
def UniformDiagonalApplicationStatement (sector : Sector) : Prop :=
  CoefficientRgTheoremV2 → ColdUniform (DiagonalHeightAt sector)

/-- Uniform physical HMSOS coupling and displacement moments, relative to the supplied
diagonal law. The joint local-limit predicate covers every admissible winding sequence
(Theorem 6.17 [`thm:hmsos-physical-local-limit`]). -/
def HmsosUniformPhysicalCouplingStatement : Prop :=
  HmsosPhysicalReferenceWitnessTail →
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ b : ℝ,
    ∀ θ₁ θ₂ : ℝ, θ₁ ∈ Set.Icc δ δ⁻¹ → θ₂ ∈ Set.Icc δ δ⁻¹ →
    ∃ (C c c' : ℝ) (Cp : ℝ → ℝ), 0 < C ∧ 0 < c ∧ 0 < c' ∧
      (∀ p : ℝ, 0 < p → 0 < Cp p) ∧
      ∀ β : ℝ, 0 < β → b ≤ β → ∀ R : StationaryErgodicLozengeLaw,
      HmsosDiagonalReferenceLimit β θ₁ θ₂ R → HmsosMixingLozengeLaw R →
      ∃ Q : ProbabilityMeasure (Height × Height),
        HmsosPhysicalJointLocalLimit β θ₁ θ₂ Q ∧
        (∀ v : ℤ × ℤ, MeasurePreserving (hmsosPhysicalPairShift v)
          (Q : Measure _) (Q : Measure _)) ∧
        (∀ E : Set (Height × Height), MeasurableSet E →
          (∀ v, hmsosPhysicalPairShift v ⁻¹' E = E) →
          (Q : Measure _) E = 0 ∨ (Q : Measure _) Eᶜ = 0) ∧
        (∀ᵐ p ∂(Q : Measure (Height × Height)), p.1 0 = 0) ∧
        (Q : Measure (Height × Height)).map Prod.fst =
          (hmsosTransferPalmMeasure R).map physicalPalmReferenceHeight ∧
        HmsosLimitingDisplacementBounds β (hmsosPhysicalCouplingDisplacementLaw Q)
          C c c' Cp

/-- Changing from the common reference root to the observed height root preserves the
local field limit modulo constants (§1 [`sec:intro`]; Theorem 6.17 [`thm:hmsos-physical-local-limit`]). -/
def LocalGffLimitSelfRootStatement : Prop :=
  ∀ (Q : ProbabilityMeasure (Height × Height)),
    (∀ z, Integrable (fun p : Height × Height ↦ (p.2 z : ℝ)) (Q : Measure _)) →
    ∀ (σ : ℝ) (L : Plane ≃ₗ[ℝ] Plane), LocalGffLimit (Q.map Prod.snd) σ L →
      LocalGffLimit (Q.map hmsosPhysicalRootedHeight) σ L

private theorem rootStationary_of_pairShift (Q : ProbabilityMeasure (Height × Height))
    (hstat : ∀ v : ℤ × ℤ, MeasurePreserving (hmsosPhysicalPairShift v)
      (Q : Measure _) (Q : Measure _)) :
    RootStationary (Q.map hmsosPhysicalRootedHeight) := by
  intro q k x y F hF
  have hcast : Measurable (fun z : ℤ ↦ (z : ℝ)) := measurable_of_countable _
  have htest (a b : Fin q → ℤ × ℤ) :
      Measurable (fun h : Height ↦ F (fun i ↦ (h (a i) : ℝ) - (h (b i) : ℝ))) := by
    apply hF.comp
    apply Measurable.of_eval
    intro i
    exact (hcast.comp (measurable_pi_apply (a i))).sub
      (hcast.comp (measurable_pi_apply (b i)))
  let G (p : Height × Height) := F (fun i ↦ (p.2 (x i) : ℝ) - (p.2 (y i) : ℝ))
  have hG : Measurable G := (htest x y).comp measurable_snd
  have hmap (a b : Fin q → ℤ × ℤ) :
      (∫ h : Height, F (fun i ↦ (h (a i) : ℝ) - (h (b i) : ℝ))
        ∂(Q.map hmsosPhysicalRootedHeight : Measure Height)) =
      ∫ p : Height × Height, F (fun i ↦ (p.2 (a i) : ℝ) - (p.2 (b i) : ℝ))
        ∂(Q : Measure (Height × Height)) := by
    rw [ProbabilityMeasure.toMeasure_map, integral_map
      hmsosPhysicalRootedHeight_continuous.measurable.aemeasurable
      (htest a b).aestronglyMeasurable]
    congr 1
    funext p
    congr 1
    funext i
    simp only [hmsosPhysicalRootedHeight, Int.cast_sub]
    ring
  rw [hmap, hmap]
  calc
    _ = ∫ p, G (hmsosPhysicalPairShift k p) ∂(Q : Measure (Height × Height)) := by
      apply integral_congr_ae
      filter_upwards with p
      dsimp [G, hmsosPhysicalPairShift]
      congr 1
      funext i
      simp only [Int.cast_sub]
      ring
    _ = ∫ p, G p ∂(Q : Measure (Height × Height)) := by
      rw [← integral_map (μ := (Q : Measure (Height × Height)))
        (hstat k).measurable.aemeasurable hG.aestronglyMeasurable, (hstat k).map_eq]

/-- The physical transfer at a single diagonal sector and its common-root coupling.
The test and local transfers use the same amplitude and chart (Proposition 6.6 [`prop:physical-height-transfer`]). -/
theorem rootedPhysicalHeightGff_of_v2Inputs
    (hH5 : HmsosPhysicalHeightTransferLocalStatement)
    (hroot : LocalGffLimitSelfRootStatement)
    (R : StationaryErgodicLozengeLaw) (hmix : HmsosMixingLozengeLaw R)
    (hmoment : HmsosDiagonalHeightSecondMoment R)
    (σ : ℝ) (hσ : 0 < σ) (Ld : Plane ≃ₗ[ℝ] Plane)
    (hv : CoefficientRgLogHeightVariance (hmsosDiagonalHeightLaw R) (σ ^ 2)
      (LinearEquiv.refl ℝ Plane) Ld)
    (hg : HasGFFScalingLimit (hmsosDiagonalHeightLaw R) σ Ld)
    (hl : LocalGffLimit (hmsosDiagonalHeightLaw R) σ Ld)
    (Q : ProbabilityMeasure (Height × Height))
    (hPalm : (Q : Measure (Height × Height)).map Prod.fst =
      (hmsosTransferPalmMeasure R).map physicalPalmReferenceHeight)
    (hstat : ∀ v : ℤ × ℤ, MeasurePreserving (hmsosPhysicalPairShift v)
      (Q : Measure _) (Q : Measure _))
    (hdisp : HmsosStationaryErgodicDisplacement
      ((Q : Measure (Height × Height)).map hmsosTransferDisplacement))
    (hsq : Integrable (fun p : Height × Height ↦ (hmsosTransferDisplacement p 0 : ℝ) ^ 2)
      (Q : Measure (Height × Height)))
    (hcommon : ∀ z, Integrable (fun p : Height × Height ↦ (p.2 z : ℝ))
      (Q : Measure (Height × Height))) :
    RootStationary (Q.map hmsosPhysicalRootedHeight) ∧
      (∀ x : ℤ × ℤ, Integrable (fun h : Height ↦ (h x : ℝ))
        (Q.map hmsosPhysicalRootedHeight : Measure Height)) ∧
      ∃ s : ℝ, 0 < s ∧ ∃ L : Plane ≃ₗ[ℝ] Plane,
        HasGFFScalingLimit (Q.map hmsosPhysicalRootedHeight) s L ∧
        LocalGffLimit (Q.map hmsosPhysicalRootedHeight) s L := by
  have hgrad (i : Fin 2) :
      Integrable (fun φ : Height ↦ ((φ (physicalSlopeBaseStep i) - φ 0 : ℤ) : ℝ))
        (Q.map Prod.fst : Measure Height) ∧
      (∫ φ : Height, ((φ (physicalSlopeBaseStep i) - φ 0 : ℤ) : ℝ)
        ∂(Q.map Prod.fst : Measure Height)) =
          -lozengeOrientationDensity R i.castSucc / lozengeOrientationDensity R 2 := by
    have hp : (Q.map Prod.fst : Measure Height) =
        (hmsosTransferPalmMeasure R).map physicalPalmReferenceHeight := hPalm
    rw [hp]
    exact hmsosPalmReference_mean_slopes R i
  have hcoord := hmsosPhysicalCoordinateEquiv_formula R
  have hg' := (hmsosPhysicalHeightTransferFidi R hmix hmoment
    (hmsosDiagonalHeightLaw R) (Q.map Prod.fst) rfl hPalm hgrad σ Ld
    (hmsosPhysicalCoordinateEquiv R) hcoord hg).2 Q rfl hdisp hsq
  have hl' := (hH5 R hmix hmoment
    (hmsosDiagonalHeightLaw R) (Q.map Prod.fst) rfl hPalm hgrad σ Ld
    (hmsosPhysicalCoordinateEquiv R) hcoord hg hl hv).2 Q rfl hdisp hsq
  refine ⟨rootStationary_of_pairShift Q hstat, ?_, _, div_pos hσ (R.density_positive 2), _,
    hmsosHasGFFScalingLimit_selfRoot Q hcommon _ _ hg', hroot Q hcommon _ _ hl'⟩
  intro z
  rw [ProbabilityMeasure.toMeasure_map]
  have hm : Measurable (fun h : Height ↦ (h z : ℝ)) :=
    (measurable_of_countable (fun k : ℤ ↦ (k : ℝ))).comp (measurable_pi_apply z)
  apply (integrable_map_measure hm.aestronglyMeasurable
    hmsosPhysicalRootedHeight_continuous.measurable.aemeasurable).mpr
  refine ((hcommon z).sub (hcommon 0)).congr ?_
  filter_upwards with p
  change (p.2 z : ℝ) - (p.2 0 : ℝ) = (hmsosPhysicalRootedHeight p z : ℝ)
  simp [hmsosPhysicalRootedHeight]

/-- HMSOS assembly from the uniform diagonal application, common physical coupling and
rerooting transfer (§1 [`sec:intro`]; Theorem 6.1 [`thm:hmsos-gff-complete`]). -/
theorem hmsosCase_of_v2Inputs (g : CoefficientRgTheoremV2)
    (hH5 : HmsosPhysicalHeightTransferLocalStatement)
    (hC : UniformDiagonalApplicationStatement HmsosDiagonalReferenceLimit)
    (hG : HmsosUniformPhysicalCouplingStatement)
    (hroot : LocalGffLimitSelfRootStatement) : ColdUniform HmsosCase := by
  intro δ hδ hδ₁
  have htail := (hmsosApplication_of_coefficientRgTheorem
    (coefficientRgTheorem_of_core (coefficientRgCoreV2_of_v2 g))).2
  obtain ⟨bD, hd⟩ := hC g δ hδ hδ₁
  obtain ⟨bP, hp⟩ := hG htail δ hδ hδ₁
  refine ⟨max bD bP, ?_⟩
  intro β hβ hb θ₁ θ₂ hx hy
  obtain ⟨R, hR, hmix, hm, σ, hσ, Ld, hv, hg, hl⟩ :=
    hd β hβ ((le_max_left _ _).trans hb) θ₁ θ₂ hx hy
  obtain ⟨C, c, c', Cp, _, _, _, _, hq⟩ := hp θ₁ θ₂ hx hy
  obtain ⟨Q, hlocal, hstat, herg, hzero, hPalm, hbound⟩ :=
    hq β hβ ((le_max_right _ _).trans hb) R hR hmix
  have hs := hmsosRootedSiteIntegrable_of_coupling R β C c c' Cp Q hstat hPalm hbound
  have hsq := hmsosPhysicalCoupling_square_integrable β Q C c c' Cp hbound
  have hdisp : Integrable (fun p : Height × Height ↦ (hmsosTransferDisplacement p 0 : ℝ))
      (Q : Measure (Height × Height)) := by
    have hi : Integrable (fun z : ℤ ↦ (z : ℝ))
        (hmsosPhysicalCouplingDisplacementLaw Q : Measure ℤ) := by
      apply (integrable_norm_iff (measurable_of_countable _).aestronglyMeasurable).mp
      simpa only [Real.rpow_one, Real.norm_eq_abs] using (hbound.2 1 (by norm_num)).1
    exact (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
      hmsosPhysicalPairDisplacement_continuous.measurable.aemeasurable).mp hi
  have h0 : Integrable (fun p : Height × Height ↦ (p.2 0 : ℝ))
      (Q : Measure (Height × Height)) := by
    apply hdisp.congr
    filter_upwards [hzero] with p hp
    simp [hmsosTransferDisplacement, hp]
  have hcommon (z : ℤ × ℤ) :
      Integrable (fun p : Height × Height ↦ (p.2 z : ℝ)) (Q : Measure (Height × Height)) := by
    refine ((hs z).add h0).congr ?_
    filter_upwards with p
    change (hmsosPhysicalRootedHeight p z : ℝ) + (p.2 0 : ℝ) = (p.2 z : ℝ)
    simp [hmsosPhysicalRootedHeight]
  obtain ⟨hstationary, hint, hfield⟩ := rootedPhysicalHeightGff_of_v2Inputs hH5 hroot R hmix hm
    σ hσ Ld hv hg hl Q hPalm hstat (hmsosPhysicalCoupling_stationaryErgodicDisplacement Q hstat herg)
    hsq hcommon
  exact ⟨Q.map hmsosPhysicalRootedHeight, hstationary, hint, hfield,
    fun Θ hΘ ↦ hmsosPhysicalRootedLocalLimit_convergesLocally β θ₁ θ₂ hβ Θ hΘ _
      (hmsosPhysicalJointLocalLimit_rootedMarginal β θ₁ θ₂ Q hlocal)⟩

end TiltedIsing.V2

end
