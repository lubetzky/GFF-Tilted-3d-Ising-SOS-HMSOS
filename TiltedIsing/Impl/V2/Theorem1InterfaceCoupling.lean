-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.Theorem1ModelsReduction
import all TiltedIsing.Impl.Transfer.PhysicalRgInterfaceRootedHeightReduction
import TiltedIsing.Impl.Transfer.PhysicalRgInterfaceJointLimitReduction
import TiltedIsing.Impl.Transfer.PhysicalRgInterfaceDisplacementsReduction
import TiltedIsing.Impl.Transfer.InterfaceActualRgFamilyLiftFirst
import TiltedIsing.Impl.Transfer.InterfaceJointDiagonalAssembly
import TiltedIsing.Impl.Transfer.InterfaceJointDiagonalRegimeKernel
import TiltedIsing.Impl.Transfer.InterfaceJointDiagonalSector
import TiltedIsing.Impl.Transfer.InterfaceReconstructionActual
import TiltedIsing.Impl.Transfer.InterfaceReconstructionPairLaw
import TiltedIsing.Impl.Transfer.InterfaceReconstructionRerooting
import TiltedIsing.Impl.Transfer.InterfaceTheoremReconstructionSteps
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWindingsInstance

/-! # Uniform physical coupling of the Interface and the Ising effective contact -/

public section

namespace TiltedIsing.V2

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer TiltedIsing.Impl.Transfer.PhysicalRg
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising
open scoped Classical InterfaceDiscreteMeasurable

local notation "Height" => (ℤ × ℤ → ℤ)
local notation "effectiveContact" =>
  isingEffectiveInterfacePerturbation TiltedIsing.Impl.ClusterExpansion.rootedPolymerConvergenceInput

private theorem interfaceUniformPhysicalCoupling_for {c : ℕ} (U : InterfacePerturbation c) :
    UniformPhysicalHeightCouplingStatement (Sector (interfaceImageMeasure U))
      (Tail (interfaceImageMeasure U)) (interfaceCanonicalRootedHeightLawSequence U) := by
  intro htail δ hδ _
  let K : Set (ℝ × ℝ) := Set.Icc δ δ⁻¹ ×ˢ Set.Icc δ δ⁻¹
  have hK : CompactPositiveSlopes K :=
    ⟨isCompact_Icc.prod isCompact_Icc, fun _ h ↦ ⟨hδ.trans_le h.1.1, hδ.trans_le h.2.1⟩⟩
  obtain ⟨S, hS, hKinside⟩ := interfaceLiftFirst_positiveSlopeNeighborhood K hK
  obtain ⟨bJ, _, hJoint⟩ := interfaceJointDiagonalLimit_of_imageWitnessTail U S hS htail
  obtain ⟨bK, hKernel⟩ := interfaceJointDiagonalRestrictedKernelInputs_of_regime U
  obtain ⟨bB, hBase⟩ := interfaceJointBaseLaw_eq_of_sectorConvergence U
  obtain ⟨bR, _, hRec⟩ := interfaceActualReconstruction_of_displacementEstimates U
    (interfaceDisplacementTails_of_primitiveGroupTail U
      (interfacePrimitiveGroupTail_of_imageWitnessTail U htail)) K hK
  refine ⟨max bJ (max bK (max bB bR)), ?_⟩
  intro β _ hβ θ₁ θ₂ hx hy R hSector hMix
  have ⟨hbJ, hbK, hbB, hbR⟩ : bJ ≤ β ∧ bK ≤ β ∧ bB ≤ β ∧ bR ≤ β :=
    by simpa only [max_le_iff] using hβ
  have hθ : (θ₁, θ₂) ∈ K := ⟨hx, hy⟩
  obtain ⟨hθ₁, hθ₂⟩ := hK.2 _ hθ
  have hSnhds := mem_interior_iff_mem_nhds.mp (hKinside hθ)
  let lower := min 1 (δ / 2)
  have hLower : 0 < lower := lt_min zero_lt_one (half_pos hδ)
  have hLowerδ : lower < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  obtain ⟨_, margin, hRegime⟩ := hKernel β hbK lower hLower (min_le_left _ _)
  have hLimits (Θ : ℕ+ → ℕ+ × ℕ+) (hΘ : IsAdmissibleWinding θ₁ θ₂ Θ) :
      InterfaceJointDiagonalLimitStatement (interfaceJointLaw U β θ₁ θ₂ Θ) := by
    have hSlopes := (hΘ.1.eventually_const_lt (hLowerδ.trans_le hx.1)).and
      (hΘ.2.eventually_const_lt (hLowerδ.trans_le hy.1))
    have hPeriod : Tendsto (fun n : ℕ ↦ n.succPNat) atTop atTop :=
      (tendsto_pnat_atTop_iff (id : ℕ+ → ℕ+)).mp tendsto_id
    apply hJoint β hbJ θ₁ θ₂ hθ₁ hθ₂ hSnhds R hSector hMix Θ hΘ
      margin interfaceKernelLawRootedGood _ _
    apply hRegime θ₁ θ₂ Θ
    filter_upwards [hPeriod.eventually hSlopes] with n hn
    have hnpos : (0 : ℝ) < (n.succPNat : ℕ) := by exact_mod_cast n.succPNat.pos
    exact ⟨(lt_div_iff₀ hnpos).mp hn.1 |>.le, (lt_div_iff₀ hnpos).mp hn.2 |>.le⟩
  let Θ₀ (n : ℕ+) : ℕ+ × ℕ+ :=
    (⟨Nat.floor (θ₁ * n) + 1, Nat.succ_pos _⟩, ⟨Nat.floor (θ₂ * n) + 1, Nat.succ_pos _⟩)
  have hΘ₀ : IsAdmissibleWinding θ₁ θ₂ Θ₀ := by
    constructor
    · apply (tendsto_pnat_atTop_iff _).mpr
      simpa [Θ₀, Nat.succPNat_coe] using hmsosRoundedWindingRatio_tendsto θ₁ hθ₁
    · apply (tendsto_pnat_atTop_iff _).mpr
      simpa [Θ₀, Nat.succPNat_coe] using hmsosRoundedWindingRatio_tendsto θ₂ hθ₂
  obtain ⟨J, ⟨hJ, hMixJ, _, hPlanarJ⟩, _⟩ := hLimits Θ₀ hΘ₀
  have hBaseJ := hBase β hbB θ₁ θ₂ R hSector hMix Θ₀ hΘ₀ J hJ
  -- Reconstruct every winding from the same joint law.
  have hReconstruct (Θ : ℕ+ → ℕ+ × ℕ+) (hΘ : IsAdmissibleWinding θ₁ θ₂ Θ) :
      InterfaceActualReconstructionData U β θ₁ θ₂ Θ J R := by
    obtain ⟨J', ⟨hJ', _, hCondJ', _⟩, _⟩ := hLimits Θ hΘ
    have heq := interfaceJointDiagonalLimit_windingIndependent_of_limits U β θ₁ θ₂
      hLimits Θ Θ₀ hΘ hΘ₀ J' J hJ' hJ
    subst J'
    exact hRec β hbR θ₁ θ₂ hθ Θ hΘ J R ⟨hJ', hMixJ, hPlanarJ, hCondJ', hBaseJ⟩
  obtain ⟨hPalm, _, hDisp, hSq, hInt, _, _, hHistory, hGraphs⟩ := hReconstruct Θ₀ hΘ₀
  obtain ⟨μ, hμ, _, hStat, _⟩ := hHistory
  let Q := μ.map interfaceHistoryHeightPair
  have hQ : (Q : Measure (Height × Height)) =
      (ProbabilityTheory.cond (J : Measure InterfaceJointLimitConfiguration)
        interfaceJointHorizontalFace).map (interfaceHistoryHeightPair ∘ interfaceDecode) := by
    rw [ProbabilityMeasure.toMeasure_map, hμ,
      Measure.map_map measurable_interfaceHistoryHeightPair measurable_interfaceDecode]
  have hμGraphs : ∀ᵐ h ∂(μ : Measure _), InterfacePhysicalLowerGraphs h := by
    rw [hμ, ae_map_iff measurable_interfaceDecode.aemeasurable
      measurableSet_interfacePhysicalLowerGraphs]
    exact hGraphs
  have hShift := (interfacePhysicalHeightPair_of_graphHistory μ hStat hμGraphs).1
  rw [← hQ] at hPalm hDisp hSq hInt
  have hRefZero : ∀ᵐ p ∂(Q : Measure (Height × Height)), p.1 0 = 0 := by
    have hZero := interfacePalmReferenceHeight_zero_ae R
    rw [← hPalm, ae_map_iff measurable_fst.aemeasurable interfaceMeasurableSet_eval_zero] at hZero
    exact hZero
  refine ⟨Q, hPalm, hShift, hDisp, hSq, interfaceCommonLiftHeight_integrable Q hRefZero hSq hInt, ?_⟩
  intro Θ hΘ
  obtain ⟨_, _, _, _, _, hLocal, _⟩ := hReconstruct Θ hΘ
  simpa only [ProbabilityMeasure.toMeasure_map, hQ] using hLocal

/-- The physical coupling for the unperturbed Interface, shared over all admissible
windings (Theorem 1 [`thm:gff-limits`]; Theorem 6.3 [`thm:interface-gff-complete`]; Proposition 6.6 [`prop:physical-height-transfer`]). -/
theorem interfaceUniformPhysicalCoupling :
    UniformPhysicalHeightCouplingStatement
      (Sector (interfaceImageMeasure emptyInterfacePerturbation))
      (Tail (interfaceImageMeasure emptyInterfacePerturbation))
      (fun β Θ n ↦ interfaceRootedHeightLaw β n (Θ n).1 (Θ n).2) := by
  have hLaw : interfaceCanonicalRootedHeightLawSequence emptyInterfacePerturbation =
      (fun β Θ n ↦ interfaceRootedHeightLaw β n (Θ n).1 (Θ n).2) := by
    funext β Θ
    exact interfaceCanonicalRootedHeightLawSequence_empty_eq β Θ
  rw [← hLaw]
  exact interfaceUniformPhysicalCoupling_for emptyInterfacePerturbation

/-- The same physical coupling construction at the Ising effective contact
(Theorem 1 [`thm:gff-limits`]; Theorem 6.4 [`thm:ising-gff-complete`]; Proposition 6.6 [`prop:physical-height-transfer`]). -/
theorem isingUniformPhysicalCoupling :
    UniformPhysicalHeightCouplingStatement
      (Sector (interfaceImageMeasure effectiveContact)) (Tail (interfaceImageMeasure effectiveContact))
      (interfaceCanonicalRootedHeightLawSequence effectiveContact) :=
  interfaceUniformPhysicalCoupling_for effectiveContact

end TiltedIsing.V2

end
