-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalRgApplicationClauses
public import TiltedIsing.Frozen.Defs.ConvergesLocally
public import TiltedIsing.Frozen.Defs.IsAdmissibleWinding
public import TiltedIsing.Frozen.Defs.HasGFFScalingLimit
public import TiltedIsing.Impl.Transfer.InterfaceTheoremConditional
import TiltedIsing.Impl.Transfer.PhysicalRgInterfaceJointLimitReduction
import TiltedIsing.Impl.Transfer.PhysicalRgInterfaceDisplacementsReduction
import all TiltedIsing.Impl.Transfer.InterfaceReconstructionActual
import TiltedIsing.Impl.Transfer.InterfaceActualRgFamilyLiftFirst
import TiltedIsing.Impl.Transfer.InterfaceReconstructionRerooting
import TiltedIsing.Impl.Transfer.InterfaceReconstructionHeightLimit
import TiltedIsing.Impl.Transfer.InterfaceReconstructionPairMoments
import TiltedIsing.Impl.Transfer.InterfaceJointDiagonalRegimeKernel
import TiltedIsing.Impl.Transfer.InterfaceTheoremReconstructionSteps
import TiltedIsing.Impl.Transfer.InterfaceTheoremApplicationAssembly
import TiltedIsing.Impl.Transfer.HmsosPhysicalHeightTransferFidiTheorem
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmSlopes
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitRootedMarginal

/-! # Interface rooted height from the physical coefficient RG conclusion -/

public section

namespace TiltedIsing.Impl.Transfer.PhysicalRg

open Lozenge Sos Interface Ising MeasureTheory Filter Topology
open scoped Classical ENNReal InterfaceDiscreteMeasurable
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Height" => (ℤ × ℤ → ℤ)

section
open Filter Topology MeasureTheory TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open scoped ENNReal

private theorem interfaceActualReconstruction_of_displacementEstimates {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (hTails : InterfaceDisplacementEstimates U) :
    ∀ (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
      ∃ β₀ : ℝ, 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
        ∀ θ₁ θ₂ : ℝ, (θ₁, θ₂) ∈ K →
        ∀ Θ : ℕ+ → ℕ+ × ℕ+, IsAdmissibleWinding θ₁ θ₂ Θ →
        ∀ (J : ProbabilityMeasure InterfaceJointLimitConfiguration) (L : StationaryErgodicLozengeLaw),
          InterfaceReconstructionJointInputs U β θ₁ θ₂ Θ J L →
          InterfaceActualReconstructionData U β θ₁ θ₂ Θ J L := by
  intro K hK
  obtain ⟨C, c, η, bT, hC, hc, hη, hbT, ht⟩ := hTails K hK
  obtain ⟨bB, hB⟩ := interfaceLimit_base_hypotheses U
  obtain ⟨bD, hD⟩ := interfaceBaseDensity_limit U
  obtain ⟨bQ, _, hQ⟩ := interfaceLocalDecoding_of_jointLimit U K hK
  obtain ⟨bP, hP⟩ := eventually_isProbabilityMeasure_interfaceReferenceRootedHistoryLawSequence U
  obtain ⟨bG, _, hG⟩ := interfacePhysicalLowerGraphs_eventually_actual U
  obtain ⟨bR, _, hR⟩ := interfacePhysicalRooted_eventually_actual U
  refine ⟨max bT (max bB (max bD (max bQ (max bP (max bG bR))))), by order, ?_⟩
  intro β hβ θ₁ θ₂ hθ Θ hΘ J L hJ
  have hbT' : bT ≤ β := by order
  have hβ1 : 1 ≤ β := hbT.trans hbT'
  obtain ⟨hθ₁, hθ₂⟩ := hK.2 _ hθ
  obtain ⟨hv, hp⟩ := hB β (by order) θ₁ θ₂ hθ₁ hθ₂ Θ hΘ J hJ.localLimit
  have horient (i : Fin 3) : lozengeOrientationDensity L i = physicalFaceDensities θ₁ θ₂ i :=
    (interfaceLozengeOrientationDensity_of_baseLaw J L hv hJ.baseLaw i).trans
      (hD β (by order) θ₁ θ₂ hθ₁ hθ₂ Θ hΘ J hJ.localLimit i)
  have hslope (i : Fin 2) : lozengeOrientationDensity L i.castSucc / lozengeOrientationDensity L 2 =
      if i.val = 0 then θ₁ else θ₂ := by
    rw [horient, horient]
    have hne : 1 + θ₁ + θ₂ ≠ 0 := by positivity
    fin_cases i <;> simp [physicalFaceDensities] <;> field_simp
  let Qn := interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ
  let ν := ProbabilityTheory.cond (J : Measure InterfaceJointLimitConfiguration) interfaceJointHorizontalFace
  have hd := hQ β (by order) θ₁ θ₂ hθ Θ hΘ J hJ.localLimit hJ.mixing hJ.planar
  have hloc : InterfacePhysicalHistoryConvergesLocally Qn (ν.map interfaceDecode) :=
    interfacePhysicalHistoryLocalLimit_of_decoding hJ.conditioning hd
      (hP β (by order) θ₁ θ₂ Θ)
  have hfGraph := hG β (by order) θ₁ θ₂ Θ
  have hfRoot := hR β (by order) θ₁ θ₂ Θ
  obtain ⟨hft, hlt⟩ := ht β hbT' θ₁ θ₂ hθ Θ hΘ
  have hft' (r : ℕ) (hr : 1 ≤ r) : ∀ᶠ n : ℕ+ in atTop,
      Qn n (interfacePhysicalDisplacementEvent r) ≤
        ENNReal.ofReal (interfacePhysicalDisplacementTailBound β C c r) := by
    filter_upwards [hft, eventually_ge_atTop (Nat.succPNat ⌈(r : ℝ) / η⌉₊)] with n hn hnr
    have hN : (Nat.succPNat ⌈(r : ℝ) / η⌉₊ : ℕ) ≤ (n : ℕ) := by exact_mod_cast hnr
    have hceil : ⌈(r : ℝ) / η⌉₊ ≤ (n : ℕ) := by rw [Nat.succPNat_coe] at hN; omega
    have hcst : (⌈(r : ℝ) / η⌉₊ : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast hceil
    exact hn r hr (by simpa only [mul_comm η] using (div_le_iff₀ hη).mp ((Nat.le_ceil _).trans hcst))
  have hlt' := hlt J hJ.localLimit hJ.mixing hJ.planar hd
  have hcore : InterfacePhysicalReconstructionCoreInputs U β C c θ₁ θ₂ Θ J L :=
    ⟨hv, hJ.mixing, hp, hJ.baseLaw, hslope, hloc,
      (hfGraph.and hfRoot).mono fun _ h => h.1.and h.2, hft', hlt'⟩
  obtain ⟨hHist, hPlanes⟩ := interfacePhysicalReconstructionCore_of_inputs U β C c θ₁ θ₂ Θ J L
    hβ1 hC hc hcore
  have hHistory := hHist
  obtain ⟨μ, hμ, hconv, hstat, hgrad, _, _⟩ := hHist
  have hLower := interfaceSortingLowerGraphs_of_tight_displacements Qn (μ : Measure _) hconv
    hfGraph hfRoot _ (interfacePhysicalDisplacementTailBound_tendsto_zero β C c hβ1 hc)
    hft' hstat.1
  have hRj := ProbabilityTheory.cond_absolutelyContinuous (s := interfaceJointHorizontalFace)
    (interfaceBase_graph_ae J hv hJ.mixing hp)
  have hRef : ∀ᵐ x ∂ν, IsGraphConfiguration (interfaceDecode x).reference := by
    filter_upwards [hRj, ProbabilityTheory.cond_absolutelyContinuous
      (s := interfaceJointHorizontalFace) hv] with x hgraph hx
    have hspin : (interfaceDecode x).reference =
        interfaceHistoryRerootField 1 (interfaceHistoryTranslateField (1, 1)
          (matchingSurface (interfaceInv x.2))) := by
      funext k
      have he := interfaceDecRef_blackOrientationField (interfaceInv x.2) k
      change interfaceDecRef (interfaceBlackOrientationField (interfaceInv x.2)) k = _ at he
      rw [interfaceBlackOrientationField_interfaceInv hx] at he
      exact he
    rw [hspin]
    exact (graphConfiguration_interfaceTransport_iff (1, 1) 1 _).mpr hgraph
  have hμRef : ∀ᵐ h ∂(μ : Measure InterfacePhysicalHistory), IsGraphConfiguration h.reference := by
    rw [hμ]
    -- The graph predicate is a countable intersection of transition-height tests.
    have hm : MeasurableSet {h : InterfacePhysicalHistory | IsGraphConfiguration h.reference} := by
      have he : {h : InterfacePhysicalHistory | IsGraphConfiguration h.reference} =
          ⋂ x : HexCoord, ⋂ k : ℤ, {h : InterfacePhysicalHistory |
            h.reference (x.1, x.2, k) = decide (k < TiltedIsing.columnHeight h.reference x)} := by
        ext h
        simp [IsGraphConfiguration]
      rw [he]
      refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun k => ?_
      exact measurableSet_eq_fun ((measurable_pi_apply _).comp measurable_interfacePhysicalHistory_reference)
        ((measurable_of_countable (fun a : ℤ => decide (k < a))).comp
          ((measurable_columnHeight_cube x).comp measurable_interfacePhysicalHistory_reference))
    exact (ae_map_iff measurable_interfaceDecode.aemeasurable hm).mpr hRef
  have hg : ∀ᵐ h ∂(μ : Measure _), InterfacePhysicalLowerGraphs h :=
    (hLower.and hμRef).mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩
  have htail (r : ℕ) (hr : 1 ≤ r) : (μ : Measure _) (interfacePhysicalDisplacementEvent r) ≤
      ENNReal.ofReal (interfacePhysicalDisplacementTailBound β C c r) := by
    have hE : MeasurableSet (interfacePhysicalDisplacementEvent r) :=
      measurable_interfacePhysicalDisplacementMagnitude 0 measurableSet_Ici
    rw [hμ, Measure.map_apply measurable_interfaceDecode hE]
    exact hlt' r hr
  obtain ⟨_, _, hm⟩ := interfacePhysicalDisplacement_moments_of_limit_tail C c 2 hC hc (by norm_num)
  have hMag := (hm β hβ1 μ htail).1
  simp only [Real.rpow_two] at hMag
  have hMarg := interfaceDecodedReferenceMarginal_of_base J L hv hJ.mixing hp hJ.baseLaw
  have hMap : ν.map (interfaceHistoryHeightPair ∘ interfaceDecode) =
      (μ : Measure _).map interfaceHistoryHeightPair := by
    rw [hμ, Measure.map_map measurable_interfaceHistoryHeightPair measurable_interfaceDecode]
  obtain ⟨hstatD, hsq, hrootInt⟩ := interfaceReconstructionPairMoments_of_history μ θ₁ θ₂
    hstat hg hgrad hMag
  simp only [ProbabilityMeasure.toMeasure_map] at hstatD hsq hrootInt
  dsimp only [InterfaceActualReconstructionData]
  change (ν.map _).map Prod.fst = _ ∧ _
  rw [hMap]
  refine ⟨?_, hmsosPalmReference_mean_slopes L, hstatD, hsq, hrootInt, ?_, hPlanes, hHistory, ?_⟩
  · rw [Measure.map_map measurable_fst measurable_interfaceHistoryHeightPair, hμ,
      Measure.map_map (measurable_fst.comp measurable_interfaceHistoryHeightPair) measurable_interfaceDecode]
    exact hMarg
  · exact interfaceCanonicalRootedHeightLimit_of_graphs U β θ₁ θ₂ Θ μ hconv
      (hfGraph.mono fun _ hn => hn.mono fun _ h => h.1) (hg.mono fun _ h => h.1)
  · exact ae_of_ae_map measurable_interfaceDecode.aemeasurable (hμ ▸ hg)
end

section
open MeasureTheory Filter Topology
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open scoped ENNReal
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing MeasureTheory
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
open TiltedIsing MeasureTheory Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge

/-- Construct the untruncated rooted interface height limit at a fixed perturbation
from its physical image data (the proof of Theorem 6.3 [`thm:interface-gff-complete`]). -/
theorem interfaceRootedHeightGff_of_imageClauses {k : ℕ} (U : InterfacePerturbation k)
    (h : AtImage (interfaceImageMeasure U))
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (Θ : ℕ+ → ℕ+ × ℕ+) (hΘ : IsAdmissibleWinding θ₁ θ₂ Θ) :
    ∀ᶠ β : ℝ in atTop, ∃ μ : ProbabilityMeasure Height,
      ConvergesLocally (interfaceCanonicalRootedHeightLawSequence U β Θ) μ ∧
      (∀ z : ℤ × ℤ, Integrable (fun h : Height => (h z : ℝ)) (μ : Measure Height)) ∧
      ∃ σ : ℝ, 0 < σ ∧ ∃ L : Plane ≃ₗ[ℝ] Plane, HasGFFScalingLimit μ σ L := by
  let K : Set (ℝ × ℝ) := {(θ₁, θ₂)}
  have hK : CompactPositiveSlopes K := by
    refine ⟨isCompact_singleton, ?_⟩
    intro p hp
    have hpeq : p = (θ₁, θ₂) := Set.mem_singleton_iff.mp hp
    simpa [hpeq] using And.intro hθ₁ hθ₂
  obtain ⟨S,hS,hi⟩ := interfaceLiftFirst_positiveSlopeNeighborhood K hK
  have hk₀ : (θ₁,θ₂) ∈ K := Set.mem_singleton _
  have hn := mem_interior_iff_mem_nhds.mp (hi hk₀)
  obtain ⟨t,_,hj⟩ := interfaceJointDiagonalLimit_of_imageWitnessTail U S hS h.2
  obtain ⟨b,hkernel⟩ := interfaceJointDiagonalRestrictedKernelInputs_of_regime U
  obtain ⟨d,hbase⟩ := interfaceJointBaseLaw_eq_of_sectorConvergence U
  obtain ⟨v,_,hr⟩ := interfaceActualReconstruction_of_displacementEstimates U (interfaceDisplacementTails_of_primitiveGroupTail U (interfacePrimitiveGroupTail_of_imageWitnessTail U h.2)) K hK
  filter_upwards [h.1 θ₁ θ₂ hθ₁ hθ₂, eventually_ge_atTop t, eventually_ge_atTop b,
    eventually_ge_atTop d, eventually_ge_atTop v] with β hd ht hβk hd₀ hv
  obtain ⟨L,hl,hMix,hD2,σ,hσ,Ld,hDiagonalGff⟩ := hd
  let c := min 1 (min θ₁ θ₂ / 2)
  have hc : 0 < c := lt_min zero_lt_one (half_pos (lt_min hθ₁ hθ₂))
  have hc₁ : c ≤ 1 := min_le_left _ _
  have hcθ : c < min θ₁ θ₂ :=
    (min_le_right _ _).trans_lt (half_lt_self (lt_min hθ₁ hθ₂))
  obtain ⟨n₀, margin, hregime⟩ := hkernel β hβk c hc hc₁
  have hperiodInput : ∀ᶠ n : ℕ in atTop, c * (n.succPNat : ℝ) ≤ (Θ n.succPNat).1 ∧
      c * (n.succPNat : ℝ) ≤ (Θ n.succPNat).2 := by
    have hθ := (hΘ.1.eventually_const_lt (hcθ.trans_le (min_le_left _ _))).and
      (hΘ.2.eventually_const_lt (hcθ.trans_le (min_le_right _ _)))
    have hperiod : Tendsto (fun n : ℕ => n.succPNat) atTop atTop :=
      (tendsto_pnat_atTop_iff (id : ℕ+ → ℕ+)).mp tendsto_id
    filter_upwards [hperiod.eventually hθ] with n hn
    have hnpos : (0 : ℝ) < (n.succPNat : ℕ) := by exact_mod_cast n.succPNat.pos
    exact ⟨(lt_div_iff₀ hnpos).mp hn.1 |>.le, (lt_div_iff₀ hnpos).mp hn.2 |>.le⟩
  obtain ⟨μJ, ⟨hJointLocal, hJointMixing, hHorizontalConditioning, hJointPlanar⟩, _⟩ :=
    hj β ht θ₁ θ₂ hθ₁ hθ₂ hn L hl hMix Θ hΘ margin interfaceKernelLawRootedGood _ _
      (hregime θ₁ θ₂ Θ hperiodInput)
  have hBase := hbase β hd₀ θ₁ θ₂ L hl hMix Θ hΘ μJ hJointLocal
  have hRec := hr β hv θ₁ θ₂ hk₀ Θ hΘ μJ L
    ⟨hJointLocal,hJointMixing,hJointPlanar,hHorizontalConditioning,hBase⟩
  obtain ⟨hQfst, hSlopes, hDisplacement, hDisplacement2, hInt, hRootLocal,
    hPlanes, hHistory, _⟩ := hRec
  let ν := ProbabilityTheory.cond (μJ : Measure InterfaceJointLimitConfiguration) interfaceJointHorizontalFace
  have hFace : (μJ : Measure InterfaceJointLimitConfiguration) interfaceJointHorizontalFace ≠ 0 := by
    intro hz
    have hp := hHorizontalConditioning.1
    rw [Measure.real, hz, ENNReal.toReal_zero] at hp
    exact (lt_irrefl _) hp
  let νp : ProbabilityMeasure InterfaceJointLimitConfiguration :=
    ⟨ν, ProbabilityTheory.cond_isProbabilityMeasure hFace⟩
  let Q := νp.map (interfaceHistoryHeightPair ∘ interfaceDecode)
  let μφ := νp.map (fun x => interfacePhysicalHistoryHeight 2 (interfaceDecode x))
  have hQ : (Q : Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))) =
      ν.map (interfaceHistoryHeightPair ∘ interfaceDecode) := ProbabilityMeasure.toMeasure_map _
  have hQfst' : (Q : Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))).map Prod.fst =
      (μφ : Measure (ℤ × ℤ → ℤ)) := by
    rw [hQ, ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_fst
      (measurable_interfaceHistoryHeightPair.comp measurable_interfaceDecode)]
    rfl
  have hμφ : (μφ : Measure (ℤ × ℤ → ℤ)) =
      (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight := by
    rw [← hQfst', hQ]
    exact hQfst
  rw [← hμφ] at hSlopes
  rw [← hQ] at hDisplacement hDisplacement2 hInt hRootLocal
  let μ : ProbabilityMeasure (ℤ × ℤ → ℤ) := Q.map hmsosPhysicalRootedHeight
  let μd : ProbabilityMeasure (ℤ × ℤ → ℤ) := hmsosDiagonalHeightLaw L
  have hμd : (μd : Measure (ℤ × ℤ → ℤ)) = L.measure.map matchingHeight := rfl
  have hcoordinate : HmsosPhysicalCoordinateMap L (hmsosPhysicalCoordinateEquiv L) :=
    hmsosPhysicalCoordinateEquiv_formula L
  have hphysical := hmsosPhysicalHeightTransferFidi L hMix hD2 μd μφ hμd hμφ hSlopes
    σ Ld
    (hmsosPhysicalCoordinateEquiv L) hcoordinate hDiagonalGff
  have hphysicalQ := hphysical.2 Q hQfst' hDisplacement hDisplacement2
  have hφ0 : ∀ᵐ p ∂(Q : Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))), p.1 0 = 0 := by
    have hae := interfacePalmReferenceHeight_zero_ae L
    rw [← hμφ, ← hQfst', ae_map_iff measurable_fst.aemeasurable
      interfaceMeasurableSet_eval_zero] at hae
    exact hae
  have hcommon := interfaceCommonLiftHeight_integrable Q hφ0 hDisplacement2 hInt
  have hμGff : HasGFFScalingLimit μ
      (σ /
        lozengeOrientationDensity L 2)
      ((hmsosPhysicalCoordinateEquiv L).symm.trans Ld) :=
    interfaceHasGFFScalingLimit_selfRoot Q hcommon _ _ hphysicalQ
  have hμInt : ∀ x : ℤ × ℤ, Integrable (fun h : ℤ × ℤ → ℤ ↦ (h x : ℝ))
      (μ : Measure (ℤ × ℤ → ℤ)) := by
    intro x
    rw [ProbabilityMeasure.toMeasure_map]
    exact hInt x
  exact ⟨μ,hRootLocal,hμInt,_,div_pos hσ (L.density_positive 2),_,hμGff⟩

end

end TiltedIsing.Impl.Transfer.PhysicalRg

end
