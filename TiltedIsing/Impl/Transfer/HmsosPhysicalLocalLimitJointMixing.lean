-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitSpatialComponents
public import TiltedIsing.Impl.Probability.JointLimitErgodic

/-! # From cylinder mixing to the complete marked diagonal law -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical symmDiff
noncomputable section

section Events
universe z

variable {G ι κ : Type*} {V W : Type z} [Group G] [MulAction G ι] [MulAction G κ]
  [Countable ι] [Countable κ] [Countable V] [Countable W]
  [MeasurableSpace V] [MeasurableSpace W] [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]

local notation "Ω" => ((κ → W) × (ι → V))

private theorem real_diff_le_symmDiff (μ : Measure Ω) [IsProbabilityMeasure μ]
    {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    |μ.real E - μ.real F| ≤ μ.real (symmDiff E F) := by
  have h₁ := measureReal_inter_add_sdiff (μ := μ) (s := E) hF
  have h₂ := measureReal_inter_add_sdiff (μ := μ) (s := F) hE
  rw [measureReal_symmDiff_eq (μ := μ) hE hF, ← h₁, ← h₂, Set.inter_comm F E, abs_le]
  have ha : 0 ≤ μ.real (E \ F) := measureReal_nonneg
  have hb : 0 ≤ μ.real (F \ E) := measureReal_nonneg
  constructor <;> linarith

private theorem exists_event_cylinder (μ : Measure Ω) [IsProbabilityMeasure μ]
    {E : Set Ω} (hE : MeasurableSet E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (A : Finset κ) (C : Finset ι) (S : Set ((A → W) × (C → V))),
      μ.real (symmDiff E (jointLimitProjection A C ⁻¹' S)) < δ := by
  have hdense : μ.MeasureDense
      (jointLimitCylinderEvents (ι := ι) (κ := κ) (V := V) (W := W)) :=
    Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite μ
      jointLimitCylinderEvents_isSetAlgebra jointLimitCylinderEvents_generate.symm
  obtain ⟨F, ⟨A, C, S, rfl⟩, h⟩ := hdense.approx E hE (by finiteness) δ hδ
  refine ⟨A, C, S, ?_⟩
  change μ.real (symmDiff E {p | jointLimitProjection A C p ∈ S}) < δ
  simpa only [Measure.real, ENNReal.toReal_ofReal hδ.le] using
    (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 h

/-- Cylinder mixing extends to all measurable events. Approximation in
measure is uniform in the separation because the action preserves the law. -/
theorem hmsosJointLimit_eventMixing_of_cylinderMixing
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hstat : ∀ g : G, MeasurePreserving (jointLimitTranslation g) μ μ)
    (hmix : JointLimitMixing (G := G) μ)
    (E F : Set Ω) (hE : MeasurableSet E) (hF : MeasurableSet F) :
    Tendsto (fun g : G => μ.real (E ∩ jointLimitTranslation g ⁻¹' F)) cofinite
      (𝓝 (μ.real E * μ.real F)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := ε / 8
  have hδ : 0 < δ := by positivity
  obtain ⟨A, C, S, hES⟩ := exists_event_cylinder μ hE hδ
  obtain ⟨B, D, T, hFT⟩ := exists_event_cylinder μ hF hδ
  let E' := jointLimitProjection A C ⁻¹' S
  let F' := jointLimitProjection B D ⁻¹' T
  have hE' : MeasurableSet E' :=
    MeasurableSet.of_discrete.preimage (jointLimitProjection_measurable A C)
  have hF' : MeasurableSet F' :=
    MeasurableSet.of_discrete.preimage (jointLimitProjection_measurable B D)
  have cov (g : G) :
      jointLimitCovariance μ (jointLimitEventIndicator A C S).eval
          ((jointLimitEventIndicator B D T).eval ∘
            jointLimitTranslation (V := V) (W := W) g) =
        μ.real (E' ∩ jointLimitTranslation g ⁻¹' F') - μ.real E' * μ.real F' := by
    let τ : Ω → Ω := jointLimitTranslation g
    have hpre : MeasurableSet (τ ⁻¹' F') := (hstat g).measurable hF'
    have hp : μ.real (τ ⁻¹' F') = μ.real F' := by
      rw [← map_measureReal_apply (hstat g).measurable hF', (hstat g).map_eq]
    unfold jointLimitCovariance
    simp only [jointLimitEventIndicator_eval, Function.comp_apply]
    change (∫ x, E'.indicator (fun _ => (1 : ℝ)) x *
      (τ ⁻¹' F').indicator (fun _ => (1 : ℝ)) x ∂μ) -
      (∫ x, E'.indicator (fun _ => (1 : ℝ)) x ∂μ) *
        (∫ x, (τ ⁻¹' F').indicator (fun _ => (1 : ℝ)) x ∂μ) = _
    have he (x : Ω) : E'.indicator (fun _ => (1 : ℝ)) x *
        (τ ⁻¹' F').indicator (fun _ => (1 : ℝ)) x =
        (E' ∩ τ ⁻¹' F').indicator (fun _ => (1 : ℝ)) x := by
      by_cases hx : x ∈ E' <;> by_cases hy : x ∈ τ ⁻¹' F' <;> simp [hx, hy]
    simp_rw [he]
    have hI (A : Set Ω) (hA : MeasurableSet A) :
        (∫ x, A.indicator (fun _ => (1 : ℝ)) x ∂μ) = μ.real A :=
      integral_indicator_one hA
    rw [hI _ (hE'.inter hpre), hI _ hE', hI _ hpre, hp]
  have ht := (Metric.tendsto_nhds.1
    (hmix (jointLimitEventIndicator A C S) (jointLimitEventIndicator B D T))) δ hδ
  filter_upwards [ht] with g hg
  rw [cov, Real.dist_eq, sub_zero] at hg
  let τ : Ω → Ω := jointLimitTranslation g
  have hFs : μ.real (symmDiff (τ ⁻¹' F) (τ ⁻¹' F')) < δ := by
    rw [← Set.preimage_symmDiff, ← map_measureReal_apply (hstat g).measurable (hF.symmDiff hF'),
      (hstat g).map_eq]
    exact hFT
  have hsub : symmDiff (E ∩ τ ⁻¹' F) (E' ∩ τ ⁻¹' F') ⊆
      symmDiff E E' ∪ symmDiff (τ ⁻¹' F) (τ ⁻¹' F') := by
    intro x hx
    simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union] at *
    tauto
  have hi : |μ.real (E ∩ τ ⁻¹' F) - μ.real (E' ∩ τ ⁻¹' F')| ≤ 2 * δ :=
    (real_diff_le_symmDiff μ (hE.inter ((hstat g).measurable hF))
      (hE'.inter ((hstat g).measurable hF'))).trans
      ((measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith)))
  have hbound (U : Set Ω) : |μ.real U| ≤ 1 := by
    rw [abs_of_nonneg measureReal_nonneg, ← probReal_univ (μ := μ)]
    exact measureReal_mono (Set.subset_univ _)
  have hj : |μ.real E' * μ.real F' - μ.real E * μ.real F| ≤ 2 * δ := calc
    _ = |μ.real E' * (μ.real F' - μ.real F) + (μ.real E' - μ.real E) * μ.real F| := by
      congr 1 <;> ring
    _ ≤ |μ.real E'| * |μ.real F' - μ.real F| + |μ.real E' - μ.real E| * |μ.real F| := by
      simpa only [abs_mul] using abs_add_le (μ.real E' * (μ.real F' - μ.real F))
        ((μ.real E' - μ.real E) * μ.real F)
    _ ≤ 1 * δ + δ * 1 := by
      apply add_le_add
      · exact mul_le_mul (hbound E') (by rw [abs_sub_comm]; exact
          (real_diff_le_symmDiff μ hF hF').trans hFT.le) (abs_nonneg _) zero_le_one
      · exact mul_le_mul (by rw [abs_sub_comm]; exact
          (real_diff_le_symmDiff μ hE hE').trans hES.le) (hbound F) (abs_nonneg _) hδ.le
    _ = 2 * δ := by ring
  rw [Real.dist_eq]
  calc
    _ = |(μ.real (E ∩ τ ⁻¹' F) - μ.real (E' ∩ τ ⁻¹' F')) +
        (μ.real (E' ∩ τ ⁻¹' F') - μ.real E' * μ.real F') +
        (μ.real E' * μ.real F' - μ.real E * μ.real F)| := by congr 1 <;> ring
    _ ≤ (|μ.real (E ∩ τ ⁻¹' F) - μ.real (E' ∩ τ ⁻¹' F')| +
        |μ.real (E' ∩ τ ⁻¹' F') - μ.real E' * μ.real F'|) +
        |μ.real E' * μ.real F' - μ.real E * μ.real F| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε := by dsimp [δ] at *; linarith

end Events

local notation "Sites" => Finset HexVertex × HexCoord
local notation "Edges" => HexVertex × HexVertex
local notation "ShiftGroup" => Multiplicative HexCoord
local notation "Record" => (Sites → HmsosCommonMarkedList) × (Edges → Bool)

scoped instance hmsosSiteAction : MulAction ShiftGroup Sites where
  smul g i := (i.1, i.2 - g.toAdd)
  one_smul i := by
    change (i.1, i.2 - 0) = i
    rw [sub_zero]
  mul_smul g h i := by
    apply Prod.ext
    · rfl
    change i.2 - (g.toAdd + h.toAdd) = i.2 - h.toAdd - g.toAdd
    abel

scoped instance hmsosEdgeAction : MulAction ShiftGroup Edges where
  smul g e := (translateHex (-g.toAdd) e.1, translateHex (-g.toAdd) e.2)
  one_smul e := by
    change (translateHex (-0) e.1, translateHex (-0) e.2) = e
    rcases e with ⟨⟨x,b⟩,⟨y,c⟩⟩
    simp [translateHex]
  mul_smul g h e := by
    have he (v : HexVertex) : translateHex (-(g * h).toAdd) v =
        translateHex (-g.toAdd) (translateHex (-h.toAdd) v) := by
      apply Prod.ext
      · change v.1 + -(g.toAdd + h.toAdd) = (v.1 + -h.toAdd) + -g.toAdd
        abel
      · rfl
    exact Prod.ext (he e.1) (he e.2)

private def siteReadout (ω : Record) : HmsosCommonDiagonalData :=
  (ω.2, fun A => ω.1 (A, 0))

private theorem siteReadout_measurable : Measurable siteReadout :=
  measurable_snd.prodMk (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_fst)

private theorem siteReadout_record (ω : HmsosCommonDiagonalData) :
    siteReadout (hmsosJointLimitSiteRecord ω) = ω := by
  apply Prod.ext
  · rfl
  · funext A
    change (hmsosCommonDiagonalTranslate 0 ω).2 A = _
    rw [hmsosCommonDiagonalTranslate_zero]

/-- The site record intertwines physical translation and coordinate reindexing. -/
theorem hmsosJointLimitSiteRecord_action (g : ShiftGroup) (ω : HmsosCommonDiagonalData) :
    jointLimitTranslation g (hmsosJointLimitSiteRecord ω) =
      hmsosJointLimitSiteRecord (hmsosCommonDiagonalTranslate g.toAdd ω) := by
  rw [hmsosJointLimitSiteRecord_translate]
  apply Prod.ext
  · funext i
    change (hmsosJointLimitSiteRecord ω).1 (i.1, i.2 - (g⁻¹).toAdd) =
      (hmsosJointLimitSiteRecord ω).1 (i.1, i.2 + g.toAdd)
    simp
  · funext i
    change (hmsosJointLimitSiteRecord ω).2
        (translateHex (-(g⁻¹).toAdd) i.1, translateHex (-(g⁻¹).toAdd) i.2) =
      (hmsosJointLimitSiteRecord ω).2 (translateHex g.toAdd i.1, translateHex g.toAdd i.2)
    simp

/-- Cylinder mixing for the record of full windows in every translated
chart, with the geometric action represented as site reindexing. -/
def HmsosJointSiteCylinderMixing (Q : ProbabilityMeasure HmsosCommonDiagonalData) : Prop :=
  JointLimitMixing (G := ShiftGroup) ((Q : Measure HmsosCommonDiagonalData).map hmsosJointLimitSiteRecord)

/-- Cylinder mixing in the translated charts gives the full geometric
stationarity and mixing clause of the joint HMSOS diagonal statement. -/
theorem hmsosStationaryMixingDiagonalLaw_of_faithfulConvergence_and_siteMixing
    {β θ₁ θ₂ : ℝ} (hβ : 0 < β) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (hQ : HmsosCommonDiagonalConverges β θ₁ θ₂ hmsosFaithfulObservationSystem Q)
    (hmix : HmsosJointSiteCylinderMixing Q) :
    HmsosStationaryMixingDiagonalLaw Q := by
  have hp := hmsosCommonDiagonalConverges_planar_ae hβ hθ₁ hθ₂ _ Q
    hmsosFaithfulObservationSystem_faithful hQ
  have hs := hmsosCommonDiagonalConverges_stationary_faithful hβ hθ₁ hθ₂ Q hQ
  refine ⟨hp, hmsosCommonDiagonalTranslate, ?_, hs, ?_⟩
  · intro z
    filter_upwards [hp] with ω hω
    refine ⟨fun _ => rfl, fun A => ?_⟩
    obtain ⟨L, hL⟩ := hω (A.image (translateHex (z.2-z.1,-z.1)))
    obtain ⟨F, rfl⟩ := Quotient.exists_rep L
    change HmsosCommonListSpatialShift (z.2-z.1,-z.1)
      (ω.2 (A.image (translateHex (z.2-z.1,-z.1))))
      (hmsosCommonMarkedSpatialShift _ (ω.2 (A.image (translateHex (z.2-z.1,-z.1)))))
    rw [hL]
    exact ⟨F, rfl, rfl⟩
  · intro E F hE hF
    let R := (Q : Measure HmsosCommonDiagonalData).map hmsosJointLimitSiteRecord
    let : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff
      hmsosJointLimitSiteRecord_measurable.aemeasurable).2 inferInstance
    have hR (g : ShiftGroup) : MeasurePreserving (jointLimitTranslation g) R R := by
      let τ : Record → Record := jointLimitTranslation g
      have ht : Measurable τ := jointLimitReindex_measurable _ _
      refine ⟨ht, ?_⟩
      change (((Q : Measure _).map hmsosJointLimitSiteRecord).map τ) = _
      rw [Measure.map_map ht hmsosJointLimitSiteRecord_measurable,
        show τ ∘ hmsosJointLimitSiteRecord =
          hmsosJointLimitSiteRecord ∘ hmsosCommonDiagonalTranslate g.toAdd from
            funext (hmsosJointLimitSiteRecord_action g),
        ← Measure.map_map hmsosJointLimitSiteRecord_measurable (hs g.toAdd).measurable,
        (hs g.toAdd).map_eq]
    let E' := siteReadout ⁻¹' E
    let F' := siteReadout ⁻¹' F
    have hE' := siteReadout_measurable hE
    have hF' := siteReadout_measurable hF
    have hpre (U : Set HmsosCommonDiagonalData) :
        hmsosJointLimitSiteRecord ⁻¹' (siteReadout ⁻¹' U) = U := by
      ext ω
      simp only [Set.mem_preimage, siteReadout_record]
    have hmass (U : Set HmsosCommonDiagonalData) (hU : MeasurableSet U) :
        R.real (siteReadout ⁻¹' U) = (Q : Measure _).real U := by
      unfold R
      rw [map_measureReal_apply hmsosJointLimitSiteRecord_measurable
        (siteReadout_measurable hU), hpre]
    have hevent (g : ShiftGroup) :
        R.real (E' ∩ jointLimitTranslation g ⁻¹' F') =
          (Q : Measure _).real (E ∩ hmsosCommonDiagonalTranslate g.toAdd ⁻¹' F) := by
      unfold R
      rw [map_measureReal_apply hmsosJointLimitSiteRecord_measurable
        (hE'.inter ((hR g).measurable hF'))]
      congr 1
      ext ω
      simp only [Set.mem_preimage, Set.mem_inter_iff, hmsosJointLimitSiteRecord_action,
        siteReadout_record]
    have hmixR : JointLimitMixing (G := ShiftGroup) R := hmix
    have ht := hmsosJointLimit_eventMixing_of_cylinderMixing R hR hmixR E' F' hE' hF'
    rw [hmass E hE, hmass F hF] at ht
    simp only [hevent] at ht
    exact ht.comp (show Tendsto (Multiplicative.ofAdd : HexCoord → ShiftGroup) cofinite cofinite from
      Multiplicative.ofAdd.injective.tendsto_cofinite)

end
end TiltedIsing.Impl.Transfer
end
