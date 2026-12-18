-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceDisplacementTails
public import TiltedIsing.Impl.Transfer.InterfaceSortingAfterReconstruction
import TiltedIsing.Impl.Transfer.HmsosPhysicalHeightTransferFidiTheorem

/-! # The K4 assembly in the order 

The actual decoder supplies the common-lift history. The displacement
tail is used as an input to physical reconstruction, which supplies
the planes for sorting. The original height rooting and the cutoff
limit are then handled at the level of the GFF theorem form.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open scoped ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Consequences of reconstruction for the full history in the reference-rooted lift. -/
def InterfaceReconstructedHistory
    (Qn : ℕ+ → Measure InterfacePhysicalHistory)
    (μJ : ProbabilityMeasure InterfaceJointLimitConfiguration) (θ₁ θ₂ : ℝ) : Prop :=
  ∃ μ : ProbabilityMeasure InterfacePhysicalHistory,
    (μ : Measure _) =
      (ProbabilityTheory.cond (μJ : Measure InterfaceJointLimitConfiguration)
        interfaceJointHorizontalFace).map interfaceDecode ∧
    InterfacePhysicalHistoryConvergesLocally Qn (μ : Measure _) ∧
    InterfacePhysicalHistoryStationaryErgodic μ ∧
    InterfacePhysicalHistoryMeanSlopes μ θ₁ θ₂ ∧
    HasLogarithmicPhysicalDisplacement (μ : Measure InterfacePhysicalHistory)
      (fun h z => (interfacePhysicalDisplacementOne h z : ℝ)) ∧
    HasLogarithmicPhysicalDisplacement (μ : Measure InterfacePhysicalHistory)
      (fun h z => (interfacePhysicalDisplacementTwo h z : ℝ))

/-- Physical reconstruction in the common lift, with the actual pair of
decoded heights and the three planes supplied to the sorting step
(Lemma 6.15 [`lem:physical-reconstruction`]; the proof of Theorem 6.3 [`thm:interface-gff-complete`]). -/
def InterfaceReconstructionAfterDisplacementsStatement : Prop :=
  ∀ {C₀ : ℕ} (U : TiltedIsing.Impl.Interface.InterfacePerturbation C₀)
    (β θ₁ θ₂ : ℝ), 0 < β → 0 < θ₁ → 0 < θ₂ →
    ∀ Θ : ℕ+ → ℕ+ × ℕ+, IsAdmissibleWinding θ₁ θ₂ Θ →
      ∀ μJ : ProbabilityMeasure InterfaceJointLimitConfiguration,
        InterfaceJointConvergesLocally
          (fun n => (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure _)) (μJ : Measure _) →
        InterfaceJointStationaryMixing μJ →
        InterfaceJointGroupsFinitePlanar μJ →
        InterfaceJointHorizontalConditioningStatement
          (fun n => interfaceJointLaw U β θ₁ θ₂ Θ n) μJ →
        InterfaceLocalDecoderData (fun n => interfaceJointLaw U β θ₁ θ₂ Θ n)
          (fun n => interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ n) μJ →
        ∀ C c : ℝ, 0 < C → 0 < c → InterfaceLimitDisplacementTails μJ β C c →
        ∀ L : StationaryErgodicLozengeLaw, HmsosMixingLozengeLaw L →
          interfaceJointBaseLaw μJ = interfaceLozengeBaseLaw L →
          ∃ μφ : ProbabilityMeasure (ℤ × ℤ → ℤ),
            (μφ : Measure _) =
              (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight ∧
            ∃ Q : ProbabilityMeasure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ)),
              (Q : Measure _) =
                (ProbabilityTheory.cond (μJ : Measure InterfaceJointLimitConfiguration)
                  interfaceJointHorizontalFace).map
                    (fun x => (interfacePhysicalHistoryHeight 2 (interfaceDecode x),
                      interfacePhysicalHistoryHeight 0 (interfaceDecode x))) ∧
              ((Q : Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))).map Prod.fst) =
                (μφ : Measure (ℤ × ℤ → ℤ)) ∧
              (∀ i : Fin 2,
                Integrable (fun φ : ℤ × ℤ → ℤ =>
                  ((φ (physicalSlopeBaseStep i) - φ 0 : ℤ) : ℝ))
                    (μφ : Measure _) ∧
                (∫ φ : ℤ × ℤ → ℤ, ((φ (physicalSlopeBaseStep i) - φ 0 : ℤ) : ℝ)
                    ∂(μφ : Measure _)) =
                  -lozengeOrientationDensity L i.castSucc /
                    lozengeOrientationDensity L 2) ∧
              HmsosStationaryErgodicDisplacement
                ((Q : Measure _).map hmsosTransferDisplacement) ∧
              Integrable
                (fun p => ((hmsosTransferDisplacement p 0 : ℤ) : ℝ) ^ 2)
                (Q : Measure _) ∧
              (∀ x : ℤ × ℤ,
                Integrable (fun h : ℤ × ℤ → ℤ => (h x : ℝ))
                  ((Q : Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))).map
                    hmsosPhysicalRootedHeight)) ∧
              ConvergesLocally
                (fun n => interfaceCanonicalRootedHeightLawSequence U β Θ n)
                (Q.map hmsosPhysicalRootedHeight) ∧
              InterfaceReconstructedPlanes μJ θ₁ θ₂ ∧
              InterfaceReconstructedHistory
                (interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ) μJ θ₁ θ₂

/-- The complete sorting-line and phase-path data for the actual limit laws. -/
def InterfaceSortingLineDataStatement : Prop :=
  ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ θ₁ θ₂ : ℝ, (θ₁, θ₂) ∈ K →
      ∀ Θ : ℕ+ → ℕ+ × ℕ+, IsAdmissibleWinding θ₁ θ₂ Θ →
      ∀ μJ : ProbabilityMeasure InterfaceJointLimitConfiguration,
        InterfaceJointConvergesLocally
          (fun n => (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure _)) (μJ : Measure _) →
        InterfaceJointStationaryMixing μJ →
        InterfaceJointGroupsFinitePlanar μJ →
        InterfaceLocalDecoderData (interfaceJointLaw U β θ₁ θ₂ Θ)
          (interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ) μJ →
        InterfaceReconstructedPlanes μJ θ₁ θ₂ →
        ∀ᵐ x ∂(ProbabilityTheory.cond (μJ : Measure InterfaceJointLimitConfiguration)
          interfaceJointHorizontalFace), InterfaceSortingLimitData (interfaceDecode x)

/-- The remaining contracts for the interface theorem-form assembly. -/
structure InterfaceK4PostDecodingInputs : Prop where
  rgApplication : InterfaceCoefficientRgApplicationStatement interfaceJointLawFamily
  displacementTails : InterfaceDisplacementTailStatement
  reconstruction : InterfaceReconstructionAfterDisplacementsStatement
  sortingLines : InterfaceSortingLineDataStatement
  cutoff : InterfaceHeightCutoffTVStatement

/-- Conditional K4 assembly with the sorting conclusion on the same joint limit. -/
theorem interface_gff_and_sorting_of_reconstructionSteps
    (inputs : InterfaceK4PostDecodingInputs)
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
          (∃ s : ℝ, 0 < s ∧
            ∃ L : Plane ≃ₗ[ℝ] Plane, TiltedIsing.HasGFFScalingLimit μ s L) ∧
          ∃ μJ : ProbabilityMeasure InterfaceJointLimitConfiguration,
            InterfaceJointConvergesLocally
              (fun n => (interfaceJointLaw emptyInterfacePerturbation β θ₁ θ₂ Θ n : Measure _))
              (μJ : Measure _) ∧
            InterfaceReconstructedPlanes μJ θ₁ θ₂ ∧
            InterfaceReconstructedHistory
              (interfaceReferenceRootedHistoryLawSequence emptyInterfacePerturbation β θ₁ θ₂ Θ)
              μJ θ₁ θ₂ ∧
            ∀ᵐ x ∂(ProbabilityTheory.cond (μJ : Measure InterfaceJointLimitConfiguration)
              interfaceJointHorizontalFace),
              InterfacePhysicalHistorySourceValid (interfaceDecode x) ∧
                InterfaceTwoPhaseInfiniteEnds (interfaceDecode x).interface := by
  let U := TiltedIsing.Impl.Interface.emptyInterfacePerturbation
  have hRg : InterfaceCoefficientRgApplicationStatement interfaceJointLawFamily :=
    inputs.rgApplication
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
  obtain ⟨βRg, hβRg, hRgK⟩ := hRg U hParity hBulk K hK
  obtain ⟨Ccut, βCut, hCcut, hβCut, hCutoffAtBeta⟩ := inputs.cutoff U Kcut hKcut
  obtain ⟨βDec, _hβDec, hDecK⟩ := interfaceLocalDecoding_of_jointLimit U K hK
  obtain ⟨C, c, _η, βTail, hC, hc, _hη, _hβTail, hTailK⟩ := inputs.displacementTails U K hK
  obtain ⟨βLines, _hβLines, hLinesK⟩ := inputs.sortingLines U K hK
  let β₀ := max (max βRg βCut) (max βDec (max βTail βLines))
  refine ⟨β₀, fun β _hβ hβ₀β M hM => ?_⟩
  have hLeft : max βRg βCut ≤ β := (le_max_left _ _).trans hβ₀β
  have hRight : max βDec (max βTail βLines) ≤ β := (le_max_right _ _).trans hβ₀β
  have hβRgLe : βRg ≤ β := (le_max_left _ _).trans hLeft
  have hβCutLe : βCut ≤ β := (le_max_right _ _).trans hLeft
  have hβDecLe : βDec ≤ β := (le_max_left _ _).trans hRight
  have hβTailLe : βTail ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hRight)
  have hβLinesLe : βLines ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hRight)
  have hβpos : 0 < β := lt_of_lt_of_le hβRg hβRgLe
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
  obtain ⟨μφ, hμφ, Q, _hQ, hQfst, hSlopes, hDisplacement, hDisplacement2, hInt,
      hRootLocal, hPlanes, hHistory⟩ :=
    inputs.reconstruction U β θ₁ θ₂ hβpos hθ₁ hθ₂ Θ hΘ μJ hJointLocal
      hJointMixing hJointPlanar hHorizontalConditioning hDecoder C c hC hc hTail L hMix hBase
  have hLines := hLinesK β hβLinesLe θ₁ θ₂ hθ Θ hΘ μJ hJointLocal hJointMixing
    hJointPlanar hDecoder hPlanes
  have hValid := interfaceSortingAfterReconstruction_of_lineData μJ θ₁ θ₂ hθ₁ hθ₂ hPlanes hLines
  -- The `S(0)=0`-rooted limit is the self-rooting of the second marginal of the common-lift
  -- coupling `Q` (eq. (6.19) [`eq:palm-reference-slopes`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]); it is NOT the second marginal itself.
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
  have hphysical := hmsosPhysicalHeightTransferFidi L hMix hD2 μd μφ hμd hμφ hSlopes
    (Real.sqrt (aU / |LinearMap.det AD.toLinearMap|)) Ld
    (hmsosPhysicalCoordinateEquiv L) hcoordinate hDiagonalGff.1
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
    interfaceHasGFFScalingLimit_selfRoot Q hcommon _ _ hphysicalQ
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
  exact ⟨μ, hCutLocal, hμInt, ⟨_, hσ, _, hμGff⟩, μJ, hJointLocal, hPlanes, hHistory, hValid⟩

/-- Project the theorem form from the K4 assembly. -/
theorem interface_gff_limits_of_reconstructionSteps
    (inputs : InterfaceK4PostDecodingInputs)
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
  obtain ⟨β₀, h⟩ := interface_gff_and_sorting_of_reconstructionSteps
    inputs hParity hBulk θ₁ θ₂ hθ₁ hθ₂ Θ hΘ
  refine ⟨β₀, fun β hβ hβ₀ M hM => ?_⟩
  obtain ⟨μ, hLocal, hInt, hGff, _hSort⟩ := h β hβ hβ₀ M hM
  exact ⟨μ, hLocal, hInt, hGff⟩

/-! ## Statement

See the proof of Theorem 6.3 [`thm:interface-gff-complete`]. The conditional assembly
`interface_gff_limits_of_reconstructionSteps` takes the common input
bundle and the two existing external hypotheses. It specializes to the
unperturbed law at positive slopes, fixes the temperature threshold
before the cutoff sequence, takes the limit in the physical height
rooting, and yields local convergence, height integrability and the
finite-dimensional GFF limit. The displacement statement supplies
the common-lift tail to the reconstruction statement. Its planes
supply the sorting theorem on the actual decoded history.
-/

end TiltedIsing.Impl.Transfer
end
