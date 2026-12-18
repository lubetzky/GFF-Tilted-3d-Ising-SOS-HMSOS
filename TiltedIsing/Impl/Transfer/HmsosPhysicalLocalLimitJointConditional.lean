-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitJointFiber
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitJointPatchKernel
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitMarkedLocality
import TiltedIsing.Impl.RG.PeriodicLocalitySortingRotation
public import TiltedIsing.Impl.Probability.JointLimitMixing

/-! # The exact finite-window conditional in the joint-limit criterion -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory ProbabilityTheory
open TiltedIsing.Impl.Hmsos TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
noncomputable section

private theorem unsort_sort (v : HexVertex) : hmsosUnsortHex (hmsosSortHex v) = v := by
  rcases v with ⟨⟨a,b⟩,color⟩
  cases color <;> ext <;> simp [hmsosUnsortHex, hmsosSortHex] <;> omega

private theorem sort_unsort (v : HexVertex) : hmsosSortHex (hmsosUnsortHex v) = v := by
  rcases v with ⟨⟨a,b⟩,color⟩
  cases color <;> ext <;> simp [hmsosUnsortHex, hmsosSortHex] <;> omega

private theorem sorted_surface_edge_iff (σ : Cube → Bool) (e : HexVertex × HexVertex) :
    e ∈ surfacePlaquetteImage σ ↔ (hmsosUnsortHex e.1, hmsosUnsortHex e.2) ∈
      surfacePlaquetteImage (fun c => σ (footprintSortCube c)) := by
  constructor
  · rintro ⟨⟨⟨c,i⟩,hc⟩,rfl⟩
    let j : Fin 3 := ⟨(i.val + 2) % 3, Nat.mod_lt _ (by norm_num)⟩
    have hs : IsSurfacePlaquette (fun c => σ (footprintSortCube c)) (footprintUnsortCube c) j := by
      revert j
      fin_cases i <;> intro j <;> exact hc
    refine ⟨⟨(footprintUnsortCube c,j),hs⟩, ?_⟩
    have he : (hmsosSortHex (plaquetteEdge (footprintUnsortCube c) j).1,
        hmsosSortHex (plaquetteEdge (footprintUnsortCube c) j).2) = plaquetteEdge c i := by
      rw [hmsosSortHex_plaquetteEdge]
      have hj : (⟨(j.val + 1) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = i := by
        clear hs
        revert j
        fin_cases i <;> intro j <;> apply Fin.ext <;> norm_num [j]
      rw [hj]
      cases c
      rfl
    change plaquetteEdge (footprintUnsortCube c) j =
      (hmsosUnsortHex (plaquetteEdge c i).1, hmsosUnsortHex (plaquetteEdge c i).2)
    simpa only [unsort_sort, Prod.eta] using congrArg
      (fun t : HexVertex × HexVertex => (hmsosUnsortHex t.1, hmsosUnsortHex t.2)) he
  · rintro ⟨⟨⟨c,i⟩,hc⟩,he⟩
    let j : Fin 3 := ⟨(i.val + 1) % 3, Nat.mod_lt _ (by norm_num)⟩
    have hs : IsSurfacePlaquette σ (footprintSortCube c) j := by
      revert j
      fin_cases i <;> intro j <;> exact hc
    refine ⟨⟨(footprintSortCube c,j),hs⟩, ?_⟩
    change plaquetteEdge c i = (hmsosUnsortHex e.1, hmsosUnsortHex e.2) at he
    change plaquetteEdge (footprintSortCube c) j = e
    rw [← hmsosSortHex_plaquetteEdge c i, he]
    simp only [sort_unsort, Prod.eta]

/-- The exact-sector edge field is the reference tiling read in
physical diagonal coordinates. -/
theorem hmsosPhysicalReferenceEdgeField_eq_sorted {n Θ₁ Θ₂ : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (e : HexVertex × HexVertex) :
    hmsosPhysicalReferenceEdgeField M e = decide
      ((hmsosUnsortHex e.1, hmsosUnsortHex e.2) ∈
        (periodicSortingPlanarReference (physicalHmsosMatchingReference M)).tiling) := by
  let H := diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2
  let hH := (diagonalTilingVolumeLift_rootingT1 n Θ₁ Θ₂ M.1 M.2).1
  have hM : rootingT1TorusTiling n Θ₁ Θ₂ H hH = M.val :=
    (rooting_volume_charge_and_bijection n Θ₁ Θ₂).2.2.1 M.1 M.2 |>.2.2
  change decide (e ∈ surfacePlaquetteImage
    (matchingSurface (hmsosMatchingForgetPeriods (physicalMatchingEquiv n Θ₁ Θ₂ M.val)))) =
      decide ((hmsosUnsortHex e.1, hmsosUnsortHex e.2) ∈
        surfacePlaquetteImage (fun c => rootingT1Config H (footprintSortCube c)))
  rw [hmsosMatchingForgetPeriods_surface, ← hM, physicalMatchingEquiv_rootingT1TorusTiling,
    rootingT1PeriodicMatching_surfaceImage]
  exact Bool.decide_congr (sorted_surface_edge_iff _ e)

private theorem atom_base_mass_ne_zero {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (hβ : 0 < β) (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    (physicalPalmDiagonalMeasure β (hmsosReferenceFiberObservationSystem n Θ₁ Θ₂)).map Prod.fst
        {hmsosPhysicalReferenceEdgeField M} ≠ 0 := by
  rw [Measure.map_apply measurable_fst (measurableSet_singleton _)]
  let F := hmsosPhysicalReferenceEdgeField M
  rw [show Prod.fst ⁻¹' ({F} : Set ((HexVertex × HexVertex) → Bool)) =
      {F} ×ˢ (Set.univ : Set HmsosCommonDecoration) by ext ω; simp]
  rw [hmsosPhysicalDecoratedLaw_apply_referenceFiber β _ M _ MeasurableSet.univ]
  apply mul_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  intro hz
  let H : PhysicalHmsosHeightClass n Θ₁ Θ₂ :=
    ⟨diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2,
      (physicalHmsosRootingClass_eq_periods n Θ₁ Θ₂).symm ▸
        (diagonalTilingVolumeLift_rootingT1 n Θ₁ Θ₂ M.1 M.2).1⟩
  let a : {H : PhysicalHmsosHeightClass n Θ₁ Θ₂ // H ∈ rootingT1Preimages n Θ₁ Θ₂ M} :=
    ⟨H, rfl⟩
  exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' (ENNReal.tsum_eq_zero.mp hz a)

/-- At a reference atom, the finite-vector conditional used in the
joint-limit criterion is the faithful window readout of the complete
physical fiber (Lemma 6.7 [`lem:joint-limit`]; §6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosJointLimitConditional_eq_fiber {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (hβ : 0 < β) (hnorm : hmsosCompleteFiberNormalizationThreshold ≤ β)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (W : Finset (Finset HexVertex)) :
    let μ := physicalPalmDiagonalMeasure β (hmsosReferenceFiberObservationSystem n Θ₁ Θ₂)
    letI := physicalPalmDiagonalMeasure_probability β hβ
      (hmsosReferenceFiberObservationSystem n Θ₁ Θ₂)
    let ν := μ.map Prod.swap
    letI : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
    let φ := physicalHmsosMatchingReference M
    jointLimitConditional ν W (hmsosPhysicalReferenceEdgeField M) =
      ((hmsosCompleteFiberPMF β hnorm φ).map
        (fun s (A : W) => hmsosFaithfulObservation φ s.val A.val)).toMeasure := by
  dsimp only
  let μ := physicalPalmDiagonalMeasure β (hmsosReferenceFiberObservationSystem n Θ₁ Θ₂)
  letI := physicalPalmDiagonalMeasure_probability β hβ
    (hmsosReferenceFiberObservationSystem n Θ₁ Θ₂)
  let F := hmsosPhysicalReferenceEdgeField M
  let φ := physicalHmsosMatchingReference M
  let ν := μ.map Prod.swap
  letI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  have hbase : ν.map Prod.snd = μ.map Prod.fst :=
    Measure.map_map measurable_snd measurable_swap
  have hmass : μ.map Prod.fst {F} ≠ 0 := atom_base_mass_ne_zero β hβ M
  have hread : Measurable (W.restrict : HmsosCommonDecoration → W → HmsosCommonMarkedList) :=
    Finset.measurable_restrict _
  ext E hE
  change condDistrib (W.restrict ∘ Prod.fst : HmsosCommonDecoration ×
    ((HexVertex × HexVertex) → Bool) → W → HmsosCommonMarkedList) Prod.snd ν F E = _
  have hν : ν.map Prod.snd {F} ≠ 0 := by rw [hbase]; exact hmass
  rw [condDistrib_apply_of_ne_zero measurable_snd (hread.comp measurable_fst) F hν, hbase]
  have hr : Measurable (fun a : HmsosCommonDiagonalData => (a.1, W.restrict a.2)) :=
    measurable_fst.prodMk (hread.comp measurable_snd)
  have hm : ν.map (fun p => (p.2, (W.restrict ∘ Prod.fst) p)) =
      μ.map (fun a => (a.1, W.restrict a.2)) :=
    Measure.map_map (measurable_snd.prodMk (hread.comp measurable_fst)) measurable_swap
  rw [hm]
  rw [Measure.map_apply hr ((measurableSet_singleton _).prod hE)]
  change (μ.map Prod.fst {F})⁻¹ * μ ({F} ×ˢ (W.restrict ⁻¹' E)) = _
  have hcond := condDistrib_apply_of_ne_zero measurable_fst measurable_snd F hmass
    (W.restrict ⁻¹' E)
  rw [show (fun a : HmsosCommonDiagonalData => (a.1,a.2)) = id from rfl, Measure.map_id] at hcond
  rw [← hcond, hmsosReferenceFiberObservationSystem_condDistrib β hβ hnorm M _ (hread hE)]
  let O (s : HmsosPeriodicCompleteFiberState φ) : HmsosCommonDecoration :=
    fun A => hmsosFaithfulObservation φ s.val A
  let p := hmsosCompleteFiberPMF β hnorm φ
  change (p.map O).toMeasure (W.restrict ⁻¹' E) =
    (p.map (W.restrict ∘ O)).toMeasure E
  rw [← PMF.map_comp, PMF.toMeasure_map_apply _ _ _ hread hE]

/-- The entire conditional decoration used for covariance is the
same complete physical fiber as the finite-window conditional. -/
theorem hmsosJointLimitSurfaceConditional_eq_fiber {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (hβ : 0 < β) (hnorm : hmsosCompleteFiberNormalizationThreshold ≤ β)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    let μ := physicalPalmDiagonalMeasure β (hmsosReferenceFiberObservationSystem n Θ₁ Θ₂)
    letI := physicalPalmDiagonalMeasure_probability β hβ
      (hmsosReferenceFiberObservationSystem n Θ₁ Θ₂)
    let ν := μ.map Prod.swap
    letI : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
    let φ := physicalHmsosMatchingReference M
    jointLimitSurfaceConditional ν (hmsosPhysicalReferenceEdgeField M) =
      ((hmsosCompleteFiberPMF β hnorm φ).map
        (fun s A => hmsosFaithfulObservation φ s.val A)).toMeasure := by
  dsimp only
  let μ := physicalPalmDiagonalMeasure β (hmsosReferenceFiberObservationSystem n Θ₁ Θ₂)
  let : IsProbabilityMeasure μ := physicalPalmDiagonalMeasure_probability β hβ
    (hmsosReferenceFiberObservationSystem n Θ₁ Θ₂)
  let F := hmsosPhysicalReferenceEdgeField M
  let ν := μ.map Prod.swap
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  have hbase : ν.map Prod.snd = μ.map Prod.fst :=
    Measure.map_map measurable_snd measurable_swap
  have hmass : μ.map Prod.fst {F} ≠ 0 := atom_base_mass_ne_zero β hβ M
  have hν : ν.map Prod.snd {F} ≠ 0 := by rw [hbase]; exact hmass
  have hswap : ν.map Prod.swap = μ := by
    unfold ν
    rw [Measure.map_map measurable_swap measurable_swap]
    exact Measure.map_id
  ext E hE
  change condDistrib Prod.fst Prod.snd ν F E = _
  have hc := condDistrib_apply_of_ne_zero measurable_snd measurable_fst F hν E
  change condDistrib Prod.fst Prod.snd ν F E =
    (ν.map Prod.snd {F})⁻¹ * ν.map Prod.swap ({F} ×ˢ E) at hc
  rw [hbase, hswap] at hc
  have hd := condDistrib_apply_of_ne_zero measurable_fst measurable_snd F hmass E
  rw [show (fun a : HmsosCommonDiagonalData => (a.1,a.2)) = id from rfl, Measure.map_id] at hd
  rw [hc, ← hd, hmsosReferenceFiberObservationSystem_condDistrib β hβ hnorm M E hE]

/-- The marked locality estimate applies to the regular conditional
of the actual joint law. In the cutoff term the same finite patch
kernel is used across references and periods (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosJointLimitConditional_tv_of_markedBound {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (hβ : 0 < β) (hnorm : hmsosCompleteFiberNormalizationThreshold ≤ β)
    (hloc : hmsosConditionalLocalityBetaThreshold ≤ β)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (W : Finset (Finset HexVertex)) (B : Finset HexVertex)
    (hWB : ∀ A ∈ W, A ⊆ B) (o : HexVertex) (r : ℕ) (S : Finset Square)
    (hprob : IsProbabilityMeasure (hmsosPlanarRadiusKernel β
      (periodicSortingPlanarReference (physicalHmsosMatchingReference M)) B o r))
    (he : hmsosPlanarRadiusKernel β
        (periodicSortingPlanarReference (physicalHmsosMatchingReference M)) B o r =
      hmsosPulledBackPeriodicRadiusKernel β (physicalHmsosMatchingReference M) B o r S hloc)
    (hS : ∀ s : HmsosRadiusTruncatedStateSpace (physicalHmsosMatchingReference M)
        (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r,
      HmsosObservationSheet (physicalHmsosMatchingReference M) s.val B S)
    (hA : ∀ s : HmsosRadiusTruncatedStateSpace (physicalHmsosMatchingReference M)
        (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r,
      ∀ A ∈ W, ∃ T : Finset Square,
        HmsosObservationSheet (physicalHmsosMatchingReference M) s.val A T)
    (b : ℝ)
    (h : let φ := physicalHmsosMatchingReference M
      let hs := hmsosConditionalLocalityWeightSummable_of_largeBeta β φ hloc
      hmsosAllowedFamilyTV (hmsosPeriodicMarkedCompleteLaw_of_summable β φ hs)
        (hmsosPeriodicMarkedTruncatedLaw_of_summable β φ
          (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r ⟨β, le_rfl, hs⟩)
        (hmsosPeriodicMarkedDefectView φ
          (B.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂))) ≤ b) :
    let μ := physicalPalmDiagonalMeasure β (hmsosReferenceFiberObservationSystem n Θ₁ Θ₂)
    letI := physicalPalmDiagonalMeasure_probability β hβ
      (hmsosReferenceFiberObservationSystem n Θ₁ Θ₂)
    let ν := μ.map Prod.swap
    letI : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
    let x := hmsosPhysicalReferenceEdgeField M
    jointLimitTV (jointLimitConditional ν W x)
      (hmsosRawFiniteTilingJointKernel β W o r ((hmsosRawRadiusPatchEdges o r).restrict x)) ≤ 2*b := by
  dsimp only
  rw [hmsosJointLimitConditional_eq_fiber β hβ hnorm M W,
    hmsosRawFiniteTilingJointKernel_periodic_eq β (physicalHmsosMatchingReference M)
      W B o r S hloc hWB hprob he hS hA _ (hmsosPhysicalReferenceEdgeField_eq_sorted M)]
  exact hmsosFaithfulFiber_jointTV_of_markedBound β (physicalHmsosMatchingReference M)
    (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r hloc W B hWB b h

/-- Along a winding sequence the entire faithful cutoff vector is
given by one Markov kernel on the actual finite reference patch.
The half-ball is chosen for the union of the windows. -/
theorem hmsosJointPlanarCutoff_of_windings (hkernel : HmsosPlanarKernelIdentificationStatement)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∃ β₀ : ℝ, ∃ hβ₀ : hmsosConditionalLocalityBetaThreshold ≤ β₀,
      0 < β₀ ∧ ∀ n Θ₁ Θ₂ : ℕ → ℕ+, HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
      ∀ (W : Finset (Finset HexVertex)) (B : Finset HexVertex) (o : HexVertex) (r : ℕ),
        (∀ A ∈ W, A ⊆ B) →
        (∀ v ∈ B, v ∈ honeycomb.ball o ((r / 2 : ℕ) : ℕ∞)) →
        ∀ᶠ k in atTop, ∀ (β : ℝ) (hβ : β₀ ≤ β)
          (M : RootingVolumeTorusTiling (n k) (Θ₁ k) (Θ₂ k)),
          let ψ := physicalHmsosMatchingReference M
          let x := hmsosPhysicalReferenceEdgeField M
          hmsosRawFiniteTilingJointKernel β W o r ((hmsosRawRadiusPatchEdges o r).restrict x) =
            ((hmsosRadiusTruncatedStatePMF_of_summable β ψ
              (hmsosPlanarTriangleProjection (n k) (Θ₁ k) (Θ₂ k) o) r
              ⟨β, le_rfl,
                hmsosConditionalLocalityWeightSummable_of_largeBeta β ψ (hβ₀.trans hβ)⟩).map
            (fun s (A : W) => hmsosFaithfulObservation ψ s.val A.val)).toMeasure := by
  obtain ⟨β₀, hβ₀, hp, h⟩ := hmsosPlanarKernelIdentification_faithful_of_windings hkernel hθ₁ hθ₂
  refine ⟨β₀, hβ₀, hp, fun n Θ₁ Θ₂ hw W B o r hWB hB => ?_⟩
  filter_upwards [h r n Θ₁ Θ₂ hw] with k hk
  intro β hb M
  let ψ := physicalHmsosMatchingReference M
  obtain ⟨S, hprob, he, hS⟩ := hk β hb ψ o B hB
  refine hmsosRawFiniteTilingJointKernel_periodic_eq β ψ W B o r S (hβ₀.trans hb)
    hWB hprob he hS (fun s A hA => ?_) _ (hmsosPhysicalReferenceEdgeField_eq_sorted M)
  obtain ⟨T, _, _, hT⟩ := hk β hb ψ o A (fun v hv => hB v (hWB A hA hv))
  exact ⟨T, hT s⟩

end
end TiltedIsing.Impl.Transfer
end
