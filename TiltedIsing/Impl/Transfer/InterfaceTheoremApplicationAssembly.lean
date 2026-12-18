-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTheoremReconstructionSteps

/-! # The interface height limit from an actual-law RG application -/

public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Assemble the unperturbed interface height conclusion directly from the
coefficient RG application. Local decoding and the displacement
tails supply the reconstruction, then the common-lift height transfer and
the cutoff comparison give the self-rooted band height limit. -/
theorem interface_gff_limits_of_rgApplication
    (hRg : InterfaceCoefficientRgApplicationStatement interfaceJointLawFamily)
    (hTails : InterfaceDisplacementTailStatement)
    (hReconstruction : InterfaceReconstructionAfterDisplacementsStatement)
    (hCutoff : InterfaceHeightCutoffTVStatement)
    (hTransfer : InterfacePhysicalHeightTransferStatement)
    (hParity : TiltedIsing.Impl.Dimers.HoneycombTorusParitySignInput)
    (hBulk : TiltedIsing.Impl.Dimers.WeightedBulkLocalStatisticsInput)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (Θ : ℕ+ → ℕ+ × ℕ+) (hΘ : IsAdmissibleWinding θ₁ θ₂ Θ) :
    ∃ β₀ : ℝ, ∀ β : ℝ, 0 < β → β₀ ≤ β →
      ∀ M : ℕ+ → ℕ,
        Tendsto (fun n : ℕ+ ↦ (M n : ℝ) / ((n : ℕ) : ℝ) ^ 2) atTop atTop →
        ∃ μ : ProbabilityMeasure (ℤ × ℤ → ℤ),
          ConvergesLocally
            (fun n ↦ TiltedIsing.interfaceLaw β n (Θ n).1 (Θ n).2 (M n)) μ ∧
          (∀ x : ℤ × ℤ, Integrable (fun h : ℤ × ℤ → ℤ ↦ (h x : ℝ))
            (μ : Measure (ℤ × ℤ → ℤ))) ∧
          ∃ s : ℝ, 0 < s ∧
            ∃ L : Plane ≃ₗ[ℝ] Plane, TiltedIsing.HasGFFScalingLimit μ s L := by
  let U := TiltedIsing.Impl.Interface.emptyInterfacePerturbation
  let K : Set (ℝ × ℝ) := {(θ₁, θ₂)}
  have hK : CompactPositiveSlopes K := by
    refine ⟨isCompact_singleton, ?_⟩
    intro p hp
    have hpeq : p = (θ₁, θ₂) := Set.mem_singleton_iff.mp hp
    simpa [hpeq] using And.intro hθ₁ hθ₂
  let Kcut : Set (ℝ × ℝ) :=
    Set.Icc (θ₁ / 2) (2 * θ₁) ×ˢ Set.Icc (θ₂ / 2) (2 * θ₂)
  have hKcut : CompactPositiveSlopes Kcut := by
    refine ⟨isCompact_Icc.prod isCompact_Icc, ?_⟩
    intro p hp
    rcases Set.mem_prod.mp hp with ⟨hp₁, hp₂⟩
    exact ⟨lt_of_lt_of_le (by linarith) hp₁.1,
      lt_of_lt_of_le (by linarith) hp₂.1⟩
  have hθ₁open : Set.Ioo (θ₁ / 2) (2 * θ₁) ∈ 𝓝 θ₁ :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hθ₂open : Set.Ioo (θ₂ / 2) (2 * θ₂) ∈ 𝓝 θ₂ :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hSlopeEventually : ∀ᶠ n : ℕ+ in atTop,
      ((((Θ n).1 : ℕ) : ℝ) / ((n : ℕ) : ℝ),
        (((Θ n).2 : ℕ) : ℝ) / ((n : ℕ) : ℝ)) ∈ Kcut := by
    filter_upwards [hΘ.1 hθ₁open, hΘ.2 hθ₂open] with n h₁ h₂
    exact Set.mem_prod.mpr
      ⟨⟨le_of_lt h₁.1, le_of_lt h₁.2⟩,
        ⟨le_of_lt h₂.1, le_of_lt h₂.2⟩⟩
  obtain ⟨βRg, _, hRgK⟩ := hRg U hParity hBulk K hK
  obtain ⟨Ccut, βCut, hCcut, _, hCutoffAtBeta⟩ := hCutoff U Kcut hKcut
  obtain ⟨βDec, _, hDecK⟩ := interfaceLocalDecoding_of_jointLimit U K hK
  obtain ⟨C, c, _η, βTail, hC, hc, _hη, _hβTail, hTailK⟩ := hTails U K hK
  refine ⟨max (max βRg βCut) (max βDec βTail), fun β hβ hthreshold M hM => ?_⟩
  obtain ⟨hRgCut, hDecTail⟩ := max_le_iff.mp hthreshold
  obtain ⟨hβRgLe, hβCutLe⟩ := max_le_iff.mp hRgCut
  obtain ⟨hβDecLe, hβTailLe⟩ := max_le_iff.mp hDecTail
  have hCutoffAtChosenBeta := hCutoffAtBeta β hβCutLe
  let Mpositive : ℕ+ → ℕ+ := fun n => ⟨max 1 (M n), by omega⟩
  have hMpositiveEq : ∀ᶠ n : ℕ+ in atTop,
      ((Mpositive n : ℕ+) : ℕ) = M n := by
    have hMlarge : ∀ᶠ n : ℕ+ in atTop, 1 ≤ M n := by
      filter_upwards [hM.eventually_gt_atTop (1 : ℝ)] with n hn
      by_contra hnot
      have hzero : M n = 0 := by omega
      have hratio : 1 < (M n : ℝ) / ((n : ℕ) : ℝ) ^ 2 := by
        simpa only [Set.mem_preimage, Set.mem_Ioi] using hn
      rw [hzero] at hratio
      norm_num at hratio
    filter_upwards [hMlarge] with n hn
    simp [Mpositive, max_eq_right hn]
  have hNlarge : ∀ᶠ n : ℕ+ in atTop, 3 ≤ (n : ℕ) := by
    filter_upwards [eventually_atTop.2 ⟨3, fun n hn => hn⟩] with n hn
    exact hn
  have hCutTV : ∀ A : Finset (ℤ × ℤ), ∀ η : ℤ × ℤ → ℤ,
      ∀ᶠ n : ℕ+ in atTop,
        |((TiltedIsing.interfaceLaw β n (Θ n).1 (Θ n).2 (M n))
              (interfaceHeightCylinder A η)).toReal -
          ((interfaceRootedHeightLaw β n (Θ n).1 (Θ n).2)
              (interfaceHeightCylinder A η)).toReal| ≤
          interfaceHeightCutoffError Ccut Θ M n := by
    intro A η
    filter_upwards [hNlarge, hSlopeEventually, hMpositiveEq]
        with n hn hSlope hMpos
    let φ := interfaceCanonicalReference n (Θ n).1 (Θ n).2
    have hφ := interfaceCanonicalReference_compatible n (Θ n).1 (Θ n).2
    obtain ⟨_hBandProbability, _hRootProbability, hTV⟩ :=
      hCutoffAtChosenBeta n (Θ n).1 (Θ n).2 hSlope hn φ hφ (Mpositive n)
    have hCylinder := hTV (interfaceHeightCylinder A η)
      (interfaceHeightCylinder_measurable A η)
    rw [interfacePerturbedBandHeightLaw_empty_eq β hn φ hφ (Mpositive n),
      interfacePerturbedRootedHeightLaw_empty_eq β hn φ hφ] at hCylinder
    rw [hMpos] at hCylinder
    simpa [interfaceHeightCutoffError] using hCylinder
  have hε : Tendsto (interfaceHeightCutoffError Ccut Θ M) atTop (𝓝 0) :=
    interfaceHeightCutoffError_tendsto_zero Ccut θ₁ θ₂ hθ₁ hθ₂ Θ hΘ M hM
      (le_of_lt hCcut)
  obtain ⟨_hscale, hAtBeta⟩ := hRgK β hβRgLe
  obtain ⟨μJ, hJoint, _hUnique⟩ := hAtBeta θ₁ θ₂ (by simp [K]) Θ hΘ
  rcases hJoint with ⟨hJointLocal, hJointMixing, hHorizontalConditioning,
      hJointPlanar, _hJointDensity, L,
      hMix, _hDensity, hBase, hParams⟩
  rcases hParams with ⟨aU, AD, Ld, hDiag, _hBulkData, hCov, hD2, hDiagonalGff⟩
  have hθ : (θ₁, θ₂) ∈ K := by simp [K]
  have hDecoder := hDecK β hβDecLe θ₁ θ₂ hθ Θ hΘ μJ hJointLocal hJointMixing hJointPlanar
  have hTail := (hTailK β hβTailLe θ₁ θ₂ hθ Θ hΘ).2 μJ hJointLocal hJointMixing
    hJointPlanar hDecoder
  obtain ⟨μφ, hμφ, Q, _, hQfst, hSlopes, hDisplacement, hDisplacement2, hInt,
      hRootLocal, _, _⟩ :=
    hReconstruction U β θ₁ θ₂ hβ hθ₁ hθ₂ Θ hΘ μJ hJointLocal
      hJointMixing hJointPlanar hHorizontalConditioning hDecoder C c hC hc hTail L hMix hBase
  let μ : ProbabilityMeasure (ℤ × ℤ → ℤ) := Q.map hmsosPhysicalRootedHeight
  have hRootLocalUnperturbed :
      ConvergesLocally
        (fun n => interfaceRootedHeightLaw β n (Θ n).1 (Θ n).2) μ := by
    rw [interfaceCanonicalRootedHeightLawSequence_empty_eq β Θ] at hRootLocal
    exact hRootLocal
  have hCutLocal : ConvergesLocally
      (fun n => TiltedIsing.interfaceLaw β n (Θ n).1 (Θ n).2 (M n)) μ :=
    interfaceConvergesLocally_of_eventTV
      (fun n => TiltedIsing.interfaceLaw β n (Θ n).1 (Θ n).2 (M n))
      (fun n => interfaceRootedHeightLaw β n (Θ n).1 (Θ n).2) μ
      (interfaceHeightCutoffError Ccut Θ M)
      (fun n => TiltedIsing.interfaceLaw_isProbabilityMeasure β n
        (Θ n).1 (Θ n).2 (M n)) μ.property
      hRootLocalUnperturbed hCutTV hε
  let μd : ProbabilityMeasure (ℤ × ℤ → ℤ) := hmsosDiagonalHeightLaw L
  have hμd : (μd : Measure (ℤ × ℤ → ℤ)) = L.measure.map matchingHeight := rfl
  have hcoordinate : HmsosPhysicalCoordinateMap L (hmsosPhysicalCoordinateEquiv L) :=
    hmsosPhysicalCoordinateEquiv_formula L
  have hphysical := hTransfer L hMix hD2 μd μφ hμd hμφ hSlopes
    (Real.sqrt (aU / |LinearMap.det AD.toLinearMap|)) Ld
    (hmsosPhysicalCoordinateEquiv L) hcoordinate hDiagonalGff
  have hphysicalQ := hphysical.2 Q hQfst hDisplacement hDisplacement2
  have hφ0 : ∀ᵐ p ∂(Q : Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))), p.1 0 = 0 := by
    have hae := interfacePalmReferenceHeight_zero_ae L
    rw [← hμφ, ← hQfst, ae_map_iff measurable_fst.aemeasurable
      interfaceMeasurableSet_eval_zero] at hae
    exact hae
  have hcommon := interfaceCommonLiftHeight_integrable Q hφ0 hDisplacement2 hInt
  have hμGff : HasGFFScalingLimit μ
      (Real.sqrt (aU / |LinearMap.det AD.toLinearMap|) /
        lozengeOrientationDensity L 2)
      ((hmsosPhysicalCoordinateEquiv L).symm.trans Ld) :=
    interfaceHasGFFScalingLimit_selfRoot Q hcommon _ _ hphysicalQ.1
  have hμInt : ∀ x : ℤ × ℤ, Integrable (fun h : ℤ × ℤ → ℤ ↦ (h x : ℝ))
      (μ : Measure (ℤ × ℤ → ℤ)) := by
    intro x
    rw [ProbabilityMeasure.toMeasure_map]
    exact hInt x
  have hdet : LinearMap.det AD.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have hρ : 0 < lozengeOrientationDensity L 2 := (L.density_positive 2)
  have hσ : 0 < Real.sqrt (aU / |LinearMap.det AD.toLinearMap|) /
      lozengeOrientationDensity L 2 :=
    div_pos (Real.sqrt_pos_of_pos (div_pos hDiag.1 (abs_pos.mpr hdet))) hρ
  exact ⟨μ, hCutLocal, hμInt,
    Real.sqrt (aU / |LinearMap.det AD.toLinearMap|) /
        lozengeOrientationDensity L 2,
    hσ, (hmsosPhysicalCoordinateEquiv L).symm.trans Ld, hμGff⟩

end TiltedIsing.Impl.Transfer
