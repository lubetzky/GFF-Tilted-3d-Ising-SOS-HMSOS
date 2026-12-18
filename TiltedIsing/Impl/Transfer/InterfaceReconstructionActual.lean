-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceReconstructionHeightLimit
public import TiltedIsing.Impl.Transfer.InterfaceReconstructionPairMoments
import TiltedIsing.Impl.Transfer.InterfaceDisplacementNode
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmSlopes
import Mathlib.Tactic

/-! # Reconstruction at the actual large-temperature-parameter joint limit -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter Topology MeasureTheory TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open scoped ENNReal

/-- The joint-limit inputs for reconstruction. All clauses use the actual encodings. -/
structure InterfaceReconstructionJointInputs {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+)
    (J : ProbabilityMeasure InterfaceJointLimitConfiguration)
    (L : StationaryErgodicLozengeLaw) : Prop where
  localLimit : InterfaceJointConvergesLocally
    (fun n => (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure _)) (J : Measure _)
  mixing : InterfaceJointStationaryMixing J
  planar : InterfaceJointGroupsFinitePlanar J
  conditioning : InterfaceJointHorizontalConditioningStatement (interfaceJointLaw U β θ₁ θ₂ Θ) J
  baseLaw : interfaceJointBaseLaw J = interfaceLozengeBaseLaw L

/-- The reconstruction conclusions on the physical laws and the common-lift pair,
before any sorting identities or phase paths are used (Lemma 6.15 [`lem:physical-reconstruction`]; the proof of Theorem 6.3 [`thm:interface-gff-complete`]). -/
def InterfaceActualReconstructionData {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+)
    (J : ProbabilityMeasure InterfaceJointLimitConfiguration)
    (L : StationaryErgodicLozengeLaw) : Prop :=
  let ν := ProbabilityTheory.cond (J : Measure InterfaceJointLimitConfiguration) interfaceJointHorizontalFace
  let Q := ν.map (interfaceHistoryHeightPair ∘ interfaceDecode)
  let νφ := (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight
  Q.map Prod.fst = νφ ∧
    (∀ i : Fin 2,
      Integrable (fun φ : HexCoord → ℤ => ((φ (physicalSlopeBaseStep i) - φ 0 : ℤ) : ℝ)) νφ ∧
      (∫ φ : HexCoord → ℤ, ((φ (physicalSlopeBaseStep i) - φ 0 : ℤ) : ℝ) ∂νφ) =
        -lozengeOrientationDensity L i.castSucc / lozengeOrientationDensity L 2) ∧
    HmsosStationaryErgodicDisplacement (Q.map hmsosTransferDisplacement) ∧
    Integrable (fun p => ((hmsosTransferDisplacement p 0 : ℤ) : ℝ) ^ 2) Q ∧
    (∀ z : HexCoord, Integrable (fun f : HexCoord → ℤ => (f z : ℝ))
      (Q.map hmsosPhysicalRootedHeight)) ∧
    ConvergesLocally (interfaceCanonicalRootedHeightLawSequence U β Θ)
      (Q.map hmsosPhysicalRootedHeight) ∧
    InterfaceReconstructedPlanes J θ₁ θ₂ ∧
    InterfaceReconstructedHistory (interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ) J θ₁ θ₂ ∧
    ∀ᵐ x ∂ν, InterfacePhysicalLowerGraphs (interfaceDecode x)

private theorem interfaceLozengeOrientationDensity_of_baseLaw
    (J : ProbabilityMeasure InterfaceJointLimitConfiguration)
    (L : StationaryErgodicLozengeLaw)
    (hv : ∀ᵐ x ∂(J : Measure InterfaceJointLimitConfiguration), InterfaceBaseValid x.2)
    (hbase : interfaceJointBaseLaw J = interfaceLozengeBaseLaw L) (i : Fin 3) :
    lozengeOrientationDensity L i = (J : Measure _).real (interfaceBaseEvent 0 i) := by
  have hmap : interfaceBaseMatchingLaw (J : Measure InterfaceJointLimitConfiguration) = L.measure := by
    unfold interfaceBaseMatchingLaw
    change (J : Measure InterfaceJointLimitConfiguration).map (interfaceInv ∘ Prod.snd) = _
    rw [← Measure.map_map measurable_interfaceInv measurable_snd]
    change (interfaceJointBaseLaw J).map interfaceInv = _
    rw [hbase]
    unfold interfaceLozengeBaseLaw
    rw [Measure.map_map measurable_interfaceInv measurable_interfaceBlackOrientationField,
      show interfaceInv ∘ interfaceBlackOrientationField = id from funext interfaceInv_field,
      Measure.map_id]
  unfold lozengeOrientationDensity
  rw [← hmap, Measure.real, interfaceBaseMatchingLaw_density _ hv]
  rfl

/--
Statement (Lemma 6.15 [`lem:physical-reconstruction`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
For each perturbation and compact set of positive slopes, choose a
large-inverse-temperature threshold. For every admissible sequence with
slopes in the compact set, the reconstruction outputs on the actual
common lift follow from the joint-limit inputs and the displacement step.
-/
theorem interfaceActualReconstruction_of_displacementTails
    (hTails : InterfaceDisplacementTailStatement) :
    ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
      ∃ β₀ : ℝ, 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
        ∀ θ₁ θ₂ : ℝ, (θ₁, θ₂) ∈ K →
        ∀ Θ : ℕ+ → ℕ+ × ℕ+, IsAdmissibleWinding θ₁ θ₂ Θ →
        ∀ (J : ProbabilityMeasure InterfaceJointLimitConfiguration) (L : StationaryErgodicLozengeLaw),
          InterfaceReconstructionJointInputs U β θ₁ θ₂ Θ J L →
          InterfaceActualReconstructionData U β θ₁ θ₂ Θ J L := by
  intro C₀ U K hK
  obtain ⟨C, c, η, bT, hC, hc, hη, hbT, ht⟩ := hTails U K hK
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

end TiltedIsing.Impl.Transfer
end
