-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitJointConditional
public import TiltedIsing.Impl.Transfer.HmsosCoefficientRgPhysicalWitnessTail
public import TiltedIsing.Impl.Transfer.HmsosConditionalLocalityStatement
public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferDiagonalStatement

/-! # Actual reference marginal of the finite joint data -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory ProbabilityTheory
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Hmsos
open scoped Classical ENNReal Topology
noncomputable section

/-- Forgetting the marks by projection gives the same reference field
as forgetting them before taking the Gibbs sum (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosJointReferenceMarginal_eq_unmarked {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (hβ : 0 < β)
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration) :
    (physicalPalmDiagonalMeasure β observe).map Prod.fst =
      (physicalPalmDiagonalLaw β hβ
        (fun _ : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ => PUnit.unit) :
          Measure (PhysicalPalmDiagonalData PUnit.{1})).map Prod.fst := by
  change (physicalPalmDiagonalMeasure β observe).map Prod.fst =
    (physicalPalmDiagonalMeasure β
      (fun _ : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ => (PUnit.unit : PUnit.{1}))).map Prod.fst
  unfold physicalPalmDiagonalMeasure
  simp only [Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_sum measurable_fst.aemeasurable, Measure.map_dirac' measurable_fst]
  rfl

/-- The finite reference marginal is the physical sector law on its
actual tiling atoms. The same weights occur in the witness estimate. -/
theorem hmsosJointReferenceMarginal_eq_sector {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (hβ : 0 < β)
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration) :
    (physicalPalmDiagonalMeasure β observe).map Prod.fst =
      Measure.sum (fun M : RootingVolumeTorusTiling n Θ₁ Θ₂ =>
        ENNReal.ofReal (physicalHmsosSectorMass β M) •
          Measure.dirac (hmsosPhysicalReferenceEdgeField M)) := by
  rw [hmsosJointReferenceMarginal_eq_unmarked β hβ observe,
    hmsosPhysicalReferenceMarginal_eq β hβ n Θ₁ Θ₂, Measure.map_sum measurable_fst.aemeasurable]
  simp only [Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_dirac' measurable_fst, hmsosPhysicalReferenceEdgeField]

/-- The actual marked Gibbs family has the same base cylinder limit as
the fixed-sector reference law (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosJointReferenceMarginal_tendsto_of_diagonalReferenceLimit
    {β θ₁ θ₂ : ℝ} (hβ : 0 < β) (L : StationaryErgodicLozengeLaw)
    (hL : HmsosDiagonalReferenceLimit β θ₁ θ₂ L)
    (n Θ₁ Θ₂ : ℕ → ℕ+) (hw : HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂)
    (observe : ∀ k, PhysicalHmsosDiagonalOrbit (n k) (Θ₁ k) (Θ₂ k) → HmsosCommonDecoration) :
    Tendsto (fun k => (physicalPalmDiagonalLaw β hβ (observe k)).map Prod.fst)
      atTop (𝓝 (((hmsosLozengeProbabilityLaw L).map
        (hmsosDiagonalMatchingObservation : _ → PhysicalPalmDiagonalData PUnit.{1})).map Prod.fst)) := by
  have hcont : Continuous (Prod.fst : PhysicalPalmDiagonalData PUnit.{1} →
      ((HexVertex × HexVertex) → Bool)) := continuous_fst
  have hconv := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (hL hβ n Θ₁ Θ₂ hw) hcont
  apply hconv.congr'
  filter_upwards with k
  apply Subtype.ext
  change ((physicalPalmDiagonalLaw β hβ
    (fun _ : PhysicalHmsosDiagonalOrbit (n k) (Θ₁ k) (Θ₂ k) => PUnit.unit) :
      Measure (PhysicalPalmDiagonalData PUnit.{1})).map Prod.fst) =
    (physicalPalmDiagonalMeasure β (observe k)).map Prod.fst
  exact (hmsosJointReferenceMarginal_eq_unmarked β hβ (observe k)).symm

/-- Transfer a tiling-side annealed bound to the regular conditional of
the joint law. The bound is checked on every atom of the exact finite
reference marginal. No absolute-height stationarity is needed. -/
theorem hmsosJointLimitConditional_annealed_of_tilingError {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (hβ : 0 < β)
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (W : Finset (Finset HexVertex)) (o : HexVertex) (r : ℕ)
    (error : ((HexVertex × HexVertex) → Bool) → ℝ) (b : ℝ) :
    let μ := physicalPalmDiagonalMeasure β observe
    letI := physicalPalmDiagonalMeasure_probability β hβ observe
    let ν := μ.map Prod.swap
    letI : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
    let K := hmsosRawFiniteTilingJointKernel β W o r
    let B := hmsosRawRadiusPatchEdges o r
    Integrable error (μ.map Prod.fst) →
    (∫ x, error x ∂(μ.map Prod.fst)) ≤ b →
    (∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂, let x := hmsosPhysicalReferenceEdgeField M
      jointLimitTV (jointLimitConditional ν W x) (K (B.restrict x)) ≤ error x) →
    (∫ p, jointLimitTV (jointLimitConditional ν W p.2) (K (B.restrict p.2)) ∂ν) ≤ b := by
  dsimp only
  let μ := physicalPalmDiagonalMeasure β observe
  let : IsProbabilityMeasure μ := physicalPalmDiagonalMeasure_probability β hβ observe
  let ν := μ.map Prod.swap
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let K := hmsosRawFiniteTilingJointKernel β W o r
  let B := hmsosRawRadiusPatchEdges o r
  let tv x := jointLimitTV (jointLimitConditional ν W x) (K (B.restrict x))
  intro hint hb hpoint
  have htv : Measurable tv := by
    unfold tv jointLimitTV
    exact Measurable.tsum fun a =>
      (((Kernel.measurable_coe _ (measurableSet_singleton a)).ennreal_toReal).sub
        (((Kernel.measurable_coe K (measurableSet_singleton a)).comp
          (Finset.measurable_restrict B)).ennreal_toReal)).abs
  have hbase : ν.map Prod.snd = μ.map Prod.fst :=
    Measure.map_map measurable_snd measurable_swap
  change (∫ p, tv p.2 ∂ν) ≤ b
  rw [← integral_map_of_stronglyMeasurable measurable_snd htv.stronglyMeasurable, hbase]
  have hpoint_ae : ∀ᵐ x ∂μ.map Prod.fst, tv x ≤ error x := by
    dsimp [μ]
    rw [hmsosJointReferenceMarginal_eq_sector β hβ observe, Measure.ae_sum_iff]
    intro M
    apply Measure.ae_smul_measure
    rw [ae_dirac_eq]
    exact hpoint M
  exact (integral_mono_of_nonneg
    (Eventually.of_forall fun x => tsum_nonneg fun _ => abs_nonneg _)
    hint hpoint_ae).trans hb

end
end TiltedIsing.Impl.Transfer
end
