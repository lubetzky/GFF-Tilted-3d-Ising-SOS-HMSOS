-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosLeafPorts
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitNode
import TiltedIsing.Impl.Hmsos.ConditionalLocalityProposition
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitReferenceMixing
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitLimitingMoments
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPlanarKernelIdentification
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWindowRealization
import TiltedIsing.Impl.Transfer.HmsosTheoremConditional
import Mathlib.Algebra.Group.TypeTags.Finite

/-! # HMSOS local convergence and rooted integrability -/

public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.RG
open MeasureTheory Filter Topology
open scoped Classical TiltedIsing.Impl.Transfer

noncomputable section

local notation "Sites" => Finset HexVertex × HexCoord
local notation "Edges" => HexVertex × HexVertex
local notation "ShiftGroup" => Multiplicative HexCoord
local notation "Record" => (Sites → HmsosCommonMarkedList) × (Edges → Bool)

private theorem referenceFiber_eq_faithful :
    hmsosReferenceFiberObservationSystem = hmsosFaithfulObservationSystem :=
  hmsosCommonObservationSystemFaithful_eq _ hmsosReferenceFiberObservationSystem_faithful

private theorem sourceSiteLaw_stationary {n a b : ℕ+} (β : ℝ) (hβ : 0 < β)
    (z : ShiftGroup) :
    ((sourceJointLaw (n := n) (Θ₁ := a) (Θ₂ := b) β hβ :
        Measure HmsosCommonDiagonalData).map hmsosJointLimitSiteRecord).map
        (jointLimitTranslation z) =
      (sourceJointLaw (n := n) (Θ₁ := a) (Θ₂ := b) β hβ :
        Measure HmsosCommonDiagonalData).map hmsosJointLimitSiteRecord := by
  let τ : Record → Record := jointLimitTranslation z
  have ht : Measurable τ := jointLimitReindex_measurable _ _
  change ((physicalPalmDiagonalMeasure β (hmsosReferenceFiberObservationSystem n a b)).map
    hmsosJointLimitSiteRecord).map τ = _
  rw [Measure.map_map ht hmsosJointLimitSiteRecord_measurable,
    show τ ∘ hmsosJointLimitSiteRecord =
      hmsosJointLimitSiteRecord ∘ hmsosCommonDiagonalTranslate z.toAdd from
        funext (hmsosJointLimitSiteRecord_action z),
    ← Measure.map_map hmsosJointLimitSiteRecord_measurable
      (hmsosCommonDiagonalTranslate_measurable _)]
  change ((physicalPalmDiagonalMeasure β (hmsosReferenceFiberObservationSystem n a b)).map
      (hmsosCommonDiagonalTranslate z.toAdd)).map hmsosJointLimitSiteRecord =
    (physicalPalmDiagonalMeasure β (hmsosReferenceFiberObservationSystem n a b)).map
      hmsosJointLimitSiteRecord
  rw [referenceFiber_eq_faithful, hmsosFaithfulDiagonalMeasure_stationary]

/-- Assembly of cor:history-joint-diagonal#joint-diagonal-limit.
The exact fixed-sector limit and witness-tail outputs and the two source
locality statements supply the complete assertion, including mixing and
horizontal-face conditioning (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosJointDiagonalLimit_of_local_and_tail
    (hdiagonal : HmsosDiagonalLocalStatement)
    (htail : HmsosPhysicalReferenceWitnessTail)
    (hlocality : HmsosConditionalLocalityStatement)
    (hkernel : HmsosPlanarKernelIdentificationStatement) :
    HmsosJointDiagonalLimitStatement := by
  intro θ₁ θ₂ hθ₁ hθ₂
  obtain ⟨βg,hβg,hg⟩ := hdiagonal θ₁ θ₂ hθ₁ hθ₂
  obtain ⟨βl,hβl,hl⟩ := hmsosJointEstimates_of_source_statements
    hlocality hkernel htail hθ₁ hθ₂
  refine ⟨max βg βl, hβg.trans_le (le_max_left _ _), fun β hb => ?_⟩
  have hbl := (le_max_right βg βl).trans hb
  have hβ := hβl.trans_le hbl
  obtain ⟨L, hmix, hL, _⟩ := hg β ((le_max_left _ _).trans hb)
  obtain ⟨hex, hcov⟩ := hl β hbl
  have hD := hex L hL
  obtain ⟨Q, hQ, hu⟩ := hmsosCommonDiagonalConverges_of_jointLimitHypotheses
    hβ hθ₁ hθ₂ hmsosReferenceFiberObservationSystem (by
      intro n a b h
      obtain ⟨D, hD, _⟩ := hD n a b h
      refine ⟨D, hD.trans ?_⟩
      funext k
      exact ProbabilityMeasure.toMeasure_map _)
  refine ⟨hmsosReferenceFiberObservationSystem, hmsosReferenceFiberObservationSystem_faithful,
    Q, ⟨?_, hQ⟩, fun R hR => hu R hR.2⟩
  have hQ' : HmsosCommonDiagonalConverges β θ₁ θ₂ hmsosFaithfulObservationSystem Q :=
    referenceFiber_eq_faithful ▸ hQ
  apply hmsosStationaryMixingDiagonalLaw_of_faithfulConvergence_and_siteMixing hβ hθ₁ hθ₂ Q hQ'
  obtain ⟨n,a,b,hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂ hθ₁ hθ₂
  obtain ⟨D,hP,hbase⟩ := hD n a b hw
  let Ds := hmsosJointSiteHypotheses D
  let R := (Q : Measure HmsosCommonDiagonalData).map hmsosJointLimitSiteRecord
  let : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff
    hmsosJointLimitSiteRecord_measurable.aemeasurable).2 inferInstance
  let P (k : ℕ) :=
    sourceJointLaw (n := n k) (Θ₁ := a k) (Θ₂ := b k) β hβ
  have hDs (k : ℕ) : Ds.P k = (P k : Measure _).map hmsosJointLimitSiteRecord := by
    rw [hmsosJointSiteHypotheses_map, congrFun hP k]
    change (((P k : Measure _).map Prod.swap).map
      (hmsosJointLimitSiteRecord ∘ Prod.swap)) = _
    rw [Measure.map_map (hmsosJointLimitSiteRecord_measurable.comp measurable_swap) measurable_swap]
    rfl
  have hlocal : jointLimitLocally Ds.P R := by
    rw [show Ds.P = fun k => (P k : Measure _).map hmsosJointLimitSiteRecord from funext hDs]
    exact hmsosJointSite_locally_of_tendsto P Q (hQ.2 hβ n a b hw).1
  have hstat (k : ℕ) (z : ShiftGroup) :
      (Ds.P k).map (jointLimitTranslation z) = Ds.P k := by
    rw [hDs k]
    exact sourceSiteLaw_stationary β hβ z
  have hb' : JointLimitBaseMixing (G := ShiftGroup) Ds.baseLimit := by
    change JointLimitBaseMixing (G := ShiftGroup) D.baseLimit
    rw [hbase]
    exact hmsosJointReferenceBaseMixing L hmix
  have hc : JointLimitConditionalMixing (G := ShiftGroup) Ds := by
    apply hmsosJointSiteConditionalMixing_of_estimate D
    intro U V M N ε hM hN hε
    filter_upwards [hcov n a b hw U V M N ε hM hN hε] with z hz
    filter_upwards [hz] with k hk
    have hP' := congrFun hP k
    dsimp only
    intro f g hf hg
    simpa only [hP'] using hk f g hf hg
  let : Countable ShiftGroup :=
    Multiplicative.toAdd.injective.countable (α := ShiftGroup) (β := ℤ × ℤ)
  let : Infinite ShiftGroup :=
    Infinite.of_injective (fun x : ℤ => Multiplicative.ofAdd (x, (0 : ℤ)))
      (fun _ _ h => congrArg Prod.fst (Multiplicative.ofAdd.injective h))
  exact jointLimit_mixingTransfer Ds R hlocal hstat hb' hc

/-- Reconstruction output before the quantitative tail-to-plane step.
The unique measure, its reference marginal, covariance, and sorting
support all concern the same actual decoded coupling. -/
theorem hmsosPhysicalReconstruction_of_local
    (hjoint : HmsosJointDiagonalLimitStatement) (hwindow : HmsosJointWindowRealization) (hdiagonal : HmsosDiagonalLocalStatement)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∃ L : StationaryErgodicLozengeLaw,
        HmsosMixingLozengeLaw L ∧ HmsosDiagonalReferenceLimit β θ₁ θ₂ L ∧
        (∀ i : Fin 3,lozengeOrientationDensity L i = physicalFaceDensities θ₁ θ₂ i) ∧
        ∃! μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)),
          HmsosPhysicalJointLocalLimit β θ₁ θ₂ μ ∧
          (∀ v : HexCoord,MeasurePreserving (hmsosPhysicalPairShift v) (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ)))) ∧
          (∀ E : Set ((HexCoord → ℤ) × (HexCoord → ℤ)),MeasurableSet E →
            (∀ v,hmsosPhysicalPairShift v ⁻¹' E = E) →
              (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) E = 0 ∨ (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) Eᶜ = 0) ∧
          (∀ᵐ p ∂(μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))),p.1 0 = 0) ∧
          (∀ᵐ p ∂(μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))),(∀ x y : ℤ,p.2 (x,y+1) ≤ p.2 (x,y)) ∧
            tetris 0 (occupiedCubeConfiguration p.2) = occupiedCubeConfiguration p.1) ∧
          (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))).map Prod.fst =
            (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight := by
  obtain ⟨βj,hβj,hj⟩ := hjoint θ₁ θ₂ hθ₁ hθ₂
  obtain ⟨βd,hβd,hd⟩ := hdiagonal θ₁ θ₂ hθ₁ hθ₂
  obtain ⟨n,Θ₁,Θ₂,hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂ hθ₁ hθ₂
  refine ⟨max βj βd,lt_of_lt_of_le hβj (le_max_left _ _),?_⟩
  intro β hβ
  have hβpos : 0 < β := lt_of_lt_of_le hβj ((le_max_left _ _).trans hβ)
  obtain ⟨observe,ho,Q,hQ,hunique⟩ := hj β ((le_max_left _ _).trans hβ)
  obtain ⟨L,hmix,hL,hρ⟩ := hd β ((le_max_right _ _).trans hβ)
  let M₀ : PlaneHoneycombMatching := ⟨fun _ => 2,fun _ _ _ => rfl,fun _ => rfl⟩
  have hconv := hQ.2.2 hβpos n Θ₁ Θ₂ hw
  have hmarg := hmsosPhysicalLocalLimit_referenceMarginal β θ₁ θ₂ hβpos n Θ₁ Θ₂ hw
    (fun k => observe (n k) (Θ₁ k) (Θ₂ k)) Q hconv.1 L hL
  have hvalid := hmsosValidPlanarDiagonalData_ae_of_window_realization
    hwindow β θ₁ θ₂ hβpos hθ₁ hθ₂ n Θ₁ Θ₂ hw observe ho Q hQ.1 hQ.2 M₀ L hmarg
  have hpos := hmsosCommonDiagonalConverges_palm_pos β θ₁ θ₂ observe Q hQ.2
  have hlocal : HmsosPhysicalJointLocalLimit β θ₁ θ₂ (hmsosDecodedPhysicalCoupling Q) := by
    intro hβ' n' Θ₁' Θ₂' hw' F
    exact hmsosPhysicalLocalLimit_couplingWindowConvergence observe ho β hβ' n' Θ₁' Θ₂' θ₁ θ₂
      hθ₁ hw' M₀ Q hvalid L hmarg hpos (hQ.2.2 hβ' n' Θ₁' Θ₂' hw').2 F
  refine ⟨L,hmix,hL,hρ,hmsosDecodedPhysicalCoupling Q,?_,?_⟩
  · exact ⟨hlocal,hmsosPhysicalLocalLimit_stationary_of_windowConvergence β hβpos n Θ₁ Θ₂ _
      (hlocal hβpos n Θ₁ Θ₂ hw),hmsosDecodedPhysicalCoupling_ergodic M₀ Q hQ.1 hvalid L hmarg hpos,
      hmsosDecodedPhysicalCoupling_reference_zero_ae M₀ Q hvalid L hmarg hpos,
      hmsosDecodedPhysicalCoupling_support M₀ Q hvalid L hmarg hpos,
      hmsosDecodedPhysicalCoupling_referenceLaw M₀ Q hvalid L hmarg hpos⟩
  · intro ν hν
    exact hmsosPhysicalJointLocalLimit_unique β θ₁ θ₂ hβpos hθ₁ hθ₂ ν _ hν.1 hlocal

/-- The common-root HMSOS limit with its reference law and displacement moments.
The reference law carries the densities of §6.3.1 [`sec:hmsos-reconstruction`]. The coupling
and its moments are the actual reconstruction of the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. -/
theorem hmsosPhysicalCoupling_of_local_and_tail
    (hdiagonal : HmsosDiagonalLocalStatement)
    (htail : HmsosPhysicalReferenceWitnessTail)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∃ β₀ C c c' : ℝ, ∃ Cp : ℝ → ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∃ (R : StationaryErgodicLozengeLaw)
        (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ))),
        HmsosMixingLozengeLaw R ∧ HmsosDiagonalReferenceLimit β θ₁ θ₂ R ∧
        (∀ i : Fin 3, lozengeOrientationDensity R i = physicalFaceDensities θ₁ θ₂ i) ∧
        HmsosPhysicalJointLocalLimit β θ₁ θ₂ μ ∧
        (∀ v : HexCoord, MeasurePreserving (hmsosPhysicalPairShift v)
          (μ : Measure _) (μ : Measure _)) ∧
        (∀ E : Set ((HexCoord → ℤ) × (HexCoord → ℤ)), MeasurableSet E →
          (∀ v, hmsosPhysicalPairShift v ⁻¹' E = E) →
            (μ : Measure _) E = 0 ∨ (μ : Measure _) Eᶜ = 0) ∧
        (∀ᵐ p ∂(μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))), p.1 0 = 0) ∧
        (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))).map Prod.fst =
          (hmsosTransferPalmMeasure R).map physicalPalmReferenceHeight ∧
        HmsosLimitingDisplacementBounds β (hmsosPhysicalCouplingDisplacementLaw μ) C c c' Cp := by
  have hjoint := hmsosJointDiagonalLimit_of_local_and_tail hdiagonal htail
    hmsosConditionalLocality hmsosPlanarKernelIdentification
  have hmoment := hmsosJointExponentialLimitingMoments_of_referenceWitnessTail htail
  obtain ⟨βa, hβa, ha⟩ := hmsosPhysicalReconstruction_of_local hjoint
    hmsosJointWindowRealization_node hdiagonal θ₁ θ₂ hθ₁ hθ₂
  obtain ⟨βm, C, c, c', Cp, _, _, _, _, _, hm⟩ := hmoment θ₁ θ₂ hθ₁ hθ₂
  obtain ⟨n, a, b, hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂ hθ₁ hθ₂
  refine ⟨max βa βm, C, c, c', Cp, hβa.trans_le (le_max_left _ _), fun β hge => ?_⟩
  have hba := (le_max_left βa βm).trans hge
  have hβ : 0 < β := hβa.trans_le hba
  obtain ⟨R, hmix, href, hρ, μ, ⟨hlocal, hstat, herg, hroot, _, hPalm⟩, _⟩ := ha β hba
  have hb := (hm β ((le_max_right _ _).trans hge) n a b hw).2
    (hmsosPhysicalCouplingDisplacementLaw μ)
    (hmsosPhysicalCouplingDisplacementLaw_subsequentialLimit β hβ n a b μ
      (hlocal hβ n a b hw {0}))
  exact ⟨R, μ, hmix, href, hρ, hlocal, hstat, herg, hroot, hPalm, hb⟩

/-- Every site of the physical self-rooted height has a first moment in
the common-root coupling. -/
theorem hmsosRootedSiteIntegrable_of_coupling
    (R : StationaryErgodicLozengeLaw) (β C c c' : ℝ) (Cp : ℝ → ℝ)
    (μ : ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)))
    (hstat : ∀ v : HexCoord, MeasurePreserving (hmsosPhysicalPairShift v)
        (μ : Measure _) (μ : Measure _))
    (hPalm : (μ : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))).map Prod.fst =
        (hmsosTransferPalmMeasure R).map physicalPalmReferenceHeight)
    (hb : HmsosLimitingDisplacementBounds β (hmsosPhysicalCouplingDisplacementLaw μ) C c c' Cp) :
    ∀ z : HexCoord, Integrable (fun p => (hmsosPhysicalRootedHeight p z : ℝ)) (μ : Measure _) :=
  hmsosPhysicalRootedHeight_integrable μ hstat
    (fun i => (hmsosPhysicalCoupling_mean_slopes R μ hPalm hstat β C c c' Cp hb i).2.1)

/-- Theorem 1(i) for HMSOS (Theorem 1 [`thm:gff-limits`]), through site integrability.
The two inputs supply the actual reference limit with densities and the
physical witness tail, respectively. -/
theorem hmsos_local_limit_of_local_and_tail
    (hdiagonal : HmsosDiagonalLocalStatement)
    (htail : HmsosPhysicalReferenceWitnessTail)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (Θ : ℕ+ → ℕ+ × ℕ+) (hΘ : IsAdmissibleWinding θ₁ θ₂ Θ) :
    ∃ β₀ : ℝ, ∀ β : ℝ, 0 < β → β₀ ≤ β →
      ∃ μ : ProbabilityMeasure (ℤ × ℤ → ℤ),
        ConvergesLocally (fun n ↦ hmsosLaw β n (Θ n).1 (Θ n).2) μ ∧
        (∀ x : ℤ × ℤ, Integrable (fun h : ℤ × ℤ → ℤ ↦ (h x : ℝ)) (μ : Measure (ℤ × ℤ → ℤ))) := by
  obtain ⟨β₀, C, c, c', Cp, _, h⟩ :=
    hmsosPhysicalCoupling_of_local_and_tail hdiagonal htail θ₁ θ₂ hθ₁ hθ₂
  exact ⟨β₀, fun β hβ hge => by
    obtain ⟨R, μ, _, _, _, hlocal, hstat, _, _, hPalm, hb⟩ := h β hge
    refine ⟨μ.map hmsosPhysicalRootedHeight, ?_, ?_⟩
    · exact hmsosPhysicalRootedLocalLimit_convergesLocally β θ₁ θ₂ hβ Θ hΘ _
        (hmsosPhysicalJointLocalLimit_rootedMarginal β θ₁ θ₂ μ hlocal)
    · intro z
      rw [ProbabilityMeasure.toMeasure_map]
      have hm : Measurable (fun h : HexCoord → ℤ => (h z : ℝ)) :=
        (measurable_of_countable (fun k : ℤ => (k : ℝ))).comp (measurable_pi_apply z)
      exact (integrable_map_measure hm.aestronglyMeasurable
        hmsosPhysicalRootedHeight_continuous.measurable.aemeasurable).mpr
        (hmsosRootedSiteIntegrable_of_coupling R β C c c' Cp μ hstat hPalm hb z)⟩

end
end TiltedIsing.Impl.Transfer
end
