-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalLocalLimitMoments
public import TiltedIsing.Impl.Transfer.SosPhysicalDiagonalLaw
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmSlopes
public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferCoupling
public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferCoordinate

/-! # Field transfer from an SOS physical coupling

§6.4 [`sec:sos-physical-limit`]. These helpers retain the final and reference fields
of the same triple and apply the generic physical-height correction
criterion to that pair.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers
noncomputable section

/-- The coupled reference and final SOS fields, in the order of the
physical-height-transfer criterion. -/
def sosPhysicalReferenceFinal (p : SosPhysicalTriple) : (HexCoord → ℤ) × (HexCoord → ℤ) :=
  (p 2, p 0)

theorem sosPhysicalReferenceFinal_measurable : Measurable sosPhysicalReferenceFinal :=
  (measurable_pi_apply 2).prodMk (measurable_pi_apply 0)

/-- Projection of the stationary ergodic physical triple preserves the
stationary ergodic law of the total displacement. -/
theorem sosPhysicalReferenceFinal_stationaryErgodicDisplacement
    (μ : ProbabilityMeasure SosPhysicalTriple)
    (hstat : ∀ v : HexCoord, MeasurePreserving (sosPhysicalTripleShift v)
      (μ : Measure SosPhysicalTriple) (μ : Measure SosPhysicalTriple))
    (herg : ∀ E : Set SosPhysicalTriple, MeasurableSet E →
      (∀ v, sosPhysicalTripleShift v ⁻¹' E = E) →
      (μ : Measure SosPhysicalTriple) E = 0 ∨ (μ : Measure SosPhysicalTriple) Eᶜ = 0) :
    HmsosStationaryErgodicDisplacement
      ((μ.map sosPhysicalReferenceFinal : Measure _).map hmsosTransferDisplacement) := by
  let ν := μ.map sosPhysicalReferenceFinal
  have hmap : (ν : Measure _) = (μ : Measure _).map sosPhysicalReferenceFinal := rfl
  have hf := sosPhysicalReferenceFinal_measurable
  apply hmsosPhysicalCoupling_stationaryErgodicDisplacement ν
  · intro v
    have hv := (hmsosPhysicalPairShift_continuous v).measurable
    refine ⟨hv, ?_⟩
    rw [hmap, Measure.map_map hv hf]
    change (μ : Measure _).map (sosPhysicalReferenceFinal ∘ sosPhysicalTripleShift v) =
      (μ : Measure _).map sosPhysicalReferenceFinal
    rw [← Measure.map_map hf (hstat v).measurable, (hstat v).map_eq]
  · intro E hE hInv
    have hpre (v : HexCoord) :
        sosPhysicalTripleShift v ⁻¹' (sosPhysicalReferenceFinal ⁻¹' E) =
          sosPhysicalReferenceFinal ⁻¹' E := by
      change sosPhysicalReferenceFinal ⁻¹' (hmsosPhysicalPairShift v ⁻¹' E) = _
      rw [hInv v]
    have ht := herg _ (hf hE) hpre
    simpa only [hmap, Measure.map_apply hf hE, Measure.map_apply hf hE.compl,
      Set.preimage_compl] using ht

/-- The moment of the sum of the absolute stage displacements controls
the square moment of the signed final-minus-reference correction. -/
theorem sosPhysicalReferenceFinal_square_integrable
    (μ : ProbabilityMeasure SosPhysicalTriple)
    (hm : Integrable (fun p => (sosPhysicalDisplacementMagnitude p 0 : ℝ) ^ (2 : ℕ))
      (μ : Measure SosPhysicalTriple)) :
    Integrable (fun p => (hmsosTransferDisplacement p 0 : ℝ) ^ (2 : ℕ))
      (μ.map sosPhysicalReferenceFinal : Measure _) := by
  have hme : Measurable (fun p : (HexCoord → ℤ) × (HexCoord → ℤ) =>
      (hmsosTransferDisplacement p 0 : ℝ) ^ (2 : ℕ)) := by
    unfold hmsosTransferDisplacement
    fun_prop
  change Integrable _ ((μ : Measure SosPhysicalTriple).map sosPhysicalReferenceFinal)
  apply (integrable_map_measure hme.aestronglyMeasurable
    sosPhysicalReferenceFinal_measurable.aemeasurable).mpr
  refine hm.mono' (hme.comp sosPhysicalReferenceFinal_measurable).aestronglyMeasurable ?_
  filter_upwards with p
  change ‖((p 0 0 - p 2 0 : ℤ) : ℝ) ^ (2 : ℕ)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have he : p 0 0 - p 2 0 = (p 0 0 - p 1 0) + (p 1 0 - p 2 0) := by omega
  have hnat := Int.natAbs_add_le (p 0 0 - p 1 0) (p 1 0 - p 2 0)
  rw [← he, add_comm] at hnat
  have hmag : (|(↑(p 0 0 - p 2 0 : ℤ) : ℝ)|) ≤
      (sosPhysicalDisplacementMagnitude p 0 : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast hnat
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hmag 2

/-- Apply the exact physical-height-transfer criterion to the SOS
reference/final pair, given its identified Palm law and displacement
control. The SOS RG inputs and construction of the limiting triple
are needed upstream of this helper. -/
theorem sosPhysicalGffTransfer_of_physical_coupling
    (htransfer : HmsosPhysicalHeightTransferStatement)
    (L : StationaryErgodicLozengeLaw) (hmix : HmsosMixingLozengeLaw L)
    (hsecond : HmsosDiagonalHeightSecondMoment L) (μ : ProbabilityMeasure SosPhysicalTriple)
    (hPalm : (μ.map (fun p => p 2) : Measure (HexCoord → ℤ)) =
      (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight)
    (hstat : ∀ v : HexCoord, MeasurePreserving (sosPhysicalTripleShift v)
      (μ : Measure SosPhysicalTriple) (μ : Measure SosPhysicalTriple))
    (herg : ∀ E : Set SosPhysicalTriple, MeasurableSet E →
      (∀ v, sosPhysicalTripleShift v ⁻¹' E = E) →
      (μ : Measure SosPhysicalTriple) E = 0 ∨ (μ : Measure SosPhysicalTriple) Eᶜ = 0)
    (hm : Integrable (fun p => (sosPhysicalDisplacementMagnitude p 0 : ℝ) ^ (2 : ℕ))
      (μ : Measure SosPhysicalTriple))
    (σd : ℝ) (Ld : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hgff : HmsosHasLocalSobolevGffLimit (hmsosDiagonalHeightLaw L) σd Ld 1) :
    HmsosHasLocalSobolevGffLimit (μ.map (fun p => p 0))
      (σd / lozengeOrientationDensity L 2) ((hmsosPhysicalCoordinateEquiv L).symm.trans Ld) 2 := by
  let ν := μ.map sosPhysicalReferenceFinal
  let φ : ProbabilityMeasure (HexCoord → ℤ) := μ.map (fun p => p 2)
  have hgrad' : ∀ i : Fin 2,
    Integrable (fun h : HexCoord → ℤ => ((h (physicalSlopeBaseStep i) - h 0 : ℤ) : ℝ)) (φ : Measure (HexCoord → ℤ)) ∧
    (∫ h : HexCoord → ℤ, ((h (physicalSlopeBaseStep i) - h 0 : ℤ) : ℝ) ∂(φ : Measure (HexCoord → ℤ))) =
        -lozengeOrientationDensity L i.castSucc / lozengeOrientationDensity L 2 := by
    intro i
    rw [show (φ : Measure (HexCoord → ℤ)) = _ from hPalm]
    exact hmsosPalmReference_mean_slopes L i
  have hg := (htransfer L hmix hsecond (hmsosDiagonalHeightLaw L) φ rfl hPalm hgrad'
    σd Ld (hmsosPhysicalCoordinateEquiv L) (hmsosPhysicalCoordinateEquiv_formula L) hgff).2
  have hfst : (ν : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))).map Prod.fst = (φ : Measure (HexCoord → ℤ)) := by
    change ((μ : Measure SosPhysicalTriple).map sosPhysicalReferenceFinal).map Prod.fst = _
    rw [Measure.map_map measurable_fst sosPhysicalReferenceFinal_measurable]
    rfl
  have hsnd : ν.map Prod.snd = μ.map (fun p => p 0) := by
    apply Subtype.ext
    change ((μ : Measure SosPhysicalTriple).map sosPhysicalReferenceFinal).map Prod.snd = _
    rw [Measure.map_map measurable_snd sosPhysicalReferenceFinal_measurable]
    rfl
  rw [← hsnd]
  exact hg ν hfst (sosPhysicalReferenceFinal_stationaryErgodicDisplacement μ hstat herg)
    (sosPhysicalReferenceFinal_square_integrable μ hm)

end
end TiltedIsing.Impl.Transfer
end
