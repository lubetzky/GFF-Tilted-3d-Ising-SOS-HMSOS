-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryWindowError
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryGrowingCharts

/-! # Comparing radius cutoffs on common complete atoms

Both observations are paired using the original diagonal Gibbs law.
When the complete component list is contained in the smaller chart,
the larger chart has exactly the same restricted readout.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open MeasureTheory
open scoped Classical ENNReal
noncomputable section

local instance sosHistoryWindowCouplingInstance1 (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _

/-- Mapping two decorations of the same complete SOS atoms gives
their actual observation laws on the same reference coordinates. -/
theorem sosPhysicalDiagonalMeasure_map_decoration {n a b : ℕ+} {D D' : Type*}
    [MeasurableSpace D] [MeasurableSpace D'] (β : ℝ)
    (observe : PhysicalSosDiagonalOrbit n a b → D)
    (f : D → D') (hf : Measurable f) :
    (sosPhysicalDiagonalMeasure β observe).map (fun x => (x.1, f x.2)) =
      sosPhysicalDiagonalMeasure β (f ∘ observe) := by
  have h : Measurable (fun x : PhysicalPalmDiagonalData D => (x.1, f x.2)) :=
    measurable_fst.prodMk (hf.comp measurable_snd)
  unfold sosPhysicalDiagonalMeasure
  rw [Measure.map_smul _ h.aemeasurable, Measure.map_sum h.aemeasurable]
  congr 1
  apply congrArg Measure.sum
  funext q
  rw [Measure.map_smul _ h.aemeasurable, Measure.map_dirac' h]
  rfl

/-- A complete observation can fail only when a queried quotient
component leaves the chart. -/
theorem SosPhysicalRadiusHistoryChart.completeObservation_eq_none_iff
    {n a b : ℕ+} {β ρ : ℝ} {o : DiagonalPoint}
    {φ : PeriodicTorusSurface n a b} (hφ : IsMonotoneSurface φ.val)
    (B : SosEnlargedCoefficientScales n a b β)
    (C : SosPhysicalRadiusHistoryChart φ β ρ o)
    (A : Finset HexVertex) (q : twoStepHistory n a b φ hφ) :
    C.completeObservation hφ B A q = SosPlanarHistoryObservation.failed ↔
      ∃ d ∈ (SosPhysicalRadiusHistoryChart.observeFamily hφ B
        (sosHistory_overlapGasEquiv B φ hφ q) A).val,
        ¬ d.1 ⊆ C.tiles.image (projectPeriodicTile n a b) := by
  let F := SosPhysicalRadiusHistoryChart.observeFamily hφ B (sosHistory_overlapGasEquiv B φ hφ q) A
  let x := sosPhysicalChartHistoryObservation B φ hφ C.tiles C.inReference o (ρ+1)
    C.tileMargin C.bounded C.geometry C.box C.large F.val
  have he : sosNormalizePlanarHistoryObservation (C.canonicalReference hφ) x =
      SosPlanarHistoryObservation.failed ↔ x = SosPlanarHistoryObservation.failed := by
    generalize x = z
    change Option (Finset SosPlanarHistoryCode) at z
    cases z <;> simp [sosNormalizePlanarHistoryObservation, SosPlanarHistoryObservation.failed]
  exact he.trans (sosPhysicalChartHistoryObservation_eq_none_iff B φ hφ C.tiles C.inReference
    o (ρ+1) C.tileMargin C.bounded C.geometry C.box C.large F)

private theorem eventDifference_le_of_agreement {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f g : Ω → X) (hf : Measurable f) (hg : Measurable g)
    (S : Set Ω) (h : ∀ x ∉ S, f x = g x)
    (E : Set X) (hE : MeasurableSet E) :
    |(μ.map f).real E - (μ.map g).real E| ≤ μ.real S := by
  rw [map_measureReal_apply hf hE, map_measureReal_apply hg hE]
  have heq : f ⁻¹' E ∩ g ⁻¹' E = g ⁻¹' E ∩ f ⁻¹' E := Set.inter_comm _ _
  have h₁ := measureReal_inter_add_sdiff (μ := μ) (s := f ⁻¹' E) (hg hE)
  have h₂ := measureReal_inter_add_sdiff (μ := μ) (s := g ⁻¹' E) (hf hE)
  have hsub₁ : f ⁻¹' E \ g ⁻¹' E ⊆ S := by
    intro x hx
    by_contra hn
    exact hx.2 (show g x ∈ E from h x hn ▸ hx.1)
  have hsub₂ : g ⁻¹' E \ f ⁻¹' E ⊆ S := by
    intro x hx
    by_contra hn
    exact hx.2 (show f x ∈ E from (h x hn).symm ▸ hx.1)
  rw [← h₁, ← h₂, ← heq, abs_le]
  constructor <;> linarith [measureReal_mono (μ := μ) hsub₁, measureReal_mono (μ := μ) hsub₂,
    measureReal_nonneg (μ := μ) (s := f ⁻¹' E \ g ⁻¹' E),
    measureReal_nonneg (μ := μ) (s := g ⁻¹' E \ f ⁻¹' E)]

/-- Each finite-radius observation and the countable volume decoration
are coupled by the complete diagonal atom. The difference on a joint
event is bounded by the probability that the smaller query fails. -/
theorem sosPhysicalHistoryVolume_windowError
    {n a b : ℕ+} {β ρ : ℝ} {o : DiagonalPoint}
    (hβpos : 0 < β)
    (hB : Nonempty (SosEnlargedCoefficientScales n a b β))
    (hC : Nonempty (SosPhysicalHistoryChartSystem n a b β
      (sosPhysicalHistoryVolumeRadius n a b β o) o))
    (hρ : ρ ≤ (sosPhysicalHistoryVolumeRadius n a b β o : ℝ))
    (charts : SosPhysicalHistoryChartSystem n a b β ρ o)
    (W : Finset HexVertex) (hW : ∀ x ∈ W, periodDistance true (triangleCenter x) o ≤ ρ+1)
    (E : Set (PhysicalPalmDiagonalData SosPlanarHistoryObservation)) (hE : MeasurableSet E) :
    let e := sosPhysicalDiagonalHistoryEquiv n a b
    let f (p : SosPhysicalDiagonalHistory n a b) :=
      (charts p.1).completeObservation (sosPhysicalImageReference_monotone p.1) hB.some W p.2
    let g (p : SosPhysicalDiagonalHistory n a b) := sosPhysicalHistoryVolumeObservation β o p W
    let P := sosPhysicalDiagonalMeasure β (f ∘ e.symm)
    let Q := sosPhysicalDiagonalMeasure β (g ∘ e.symm)
    |P.real E - Q.real E| ≤ P.real (Set.univ ×ˢ {SosPlanarHistoryObservation.failed}) := by
  dsimp only
  let e := sosPhysicalDiagonalHistoryEquiv n a b
  let f (p : SosPhysicalDiagonalHistory n a b) :=
    (charts p.1).completeObservation (sosPhysicalImageReference_monotone p.1) hB.some W p.2
  let g (p : SosPhysicalDiagonalHistory n a b) := sosPhysicalHistoryVolumeObservation β o p W
  let observe (q : PhysicalSosDiagonalOrbit n a b) := (f (e.symm q), g (e.symm q))
  let P := sosPhysicalDiagonalMeasure β observe
  let s : Set (PhysicalPalmDiagonalData (SosPlanarHistoryObservation × SosPlanarHistoryObservation)) :=
    {ω | ω.2.1 = SosPlanarHistoryObservation.failed}
  let f' (ω : PhysicalPalmDiagonalData (SosPlanarHistoryObservation × SosPlanarHistoryObservation)) :=
    (ω.1, ω.2.1)
  let g' (ω : PhysicalPalmDiagonalData (SosPlanarHistoryObservation × SosPlanarHistoryObservation)) :=
    (ω.1, ω.2.2)
  have hf' : Measurable f' := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hg' : Measurable g' := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hs : MeasurableSet s := (measurable_fst.comp measurable_snd) (measurableSet_singleton _)
  let T : Set (PhysicalPalmDiagonalData _) := {ω | ω ∈ s ∨ f' ω = g' ω}
  have hT : MeasurableSet T := hs.union (measurableSet_eq_fun hf' hg')
  have hmatch (q : PhysicalSosDiagonalOrbit n a b) :
      sosPhysicalDiagonalObservation observe q ∈ T := by
    let p := e.symm q
    change f p = SosPlanarHistoryObservation.failed ∨
      (_, f p) = ((sosPhysicalDiagonalObservation observe q).1, g p)
    simp only [Prod.mk.injEq, true_and]
    by_cases hfail : f p = SosPlanarHistoryObservation.failed
    · exact Or.inl hfail
    apply Or.inr
    have hall : ∀ d ∈ (SosPhysicalRadiusHistoryChart.observeFamily
        (sosPhysicalImageReference_monotone p.1) hB.some
        (sosHistory_overlapGasEquiv hB.some (sosPhysicalImageReference p.1)
          (sosPhysicalImageReference_monotone p.1) p.2) W).val,
        d.1 ⊆ (charts p.1).tiles.image (projectPeriodicTile n a b) := by
      intro d hd
      by_contra hn
      exact hfail ((charts p.1).completeObservation_eq_none_iff
        (sosPhysicalImageReference_monotone p.1) hB.some W p.2 |>.mpr ⟨d, hd, hn⟩)
    have he := sosPhysicalHistoryVolumeObservation_subwindow_of_contained p (charts p.1)
      hB hC hρ (Finset.Subset.refl W) (fun x hx => (hW x hx).trans (by linarith)) hall
    have hid : sosRestrictPlanarHistoryObservation W (f p) = f p := by
      let C := charts p.1
      let Y := SosPhysicalRadiusHistoryChart.observeFamily (sosPhysicalImageReference_monotone p.1)
        hB.some (sosHistory_overlapGasEquiv hB.some (sosPhysicalImageReference p.1)
          (sosPhysicalImageReference_monotone p.1) p.2) W
      have hsame := C.completeObservation_subwindow_of_contained
        (sosPhysicalImageReference_monotone p.1) hB.some C (Finset.Subset.refl C.tiles)
        p.2 (Finset.Subset.refl W) hW hall
      exact hsame
    exact hid.symm.trans he
  have hnull : P Tᶜ = 0 := by
    unfold P sosPhysicalDiagonalMeasure
    rw [Measure.smul_apply, Measure.sum_apply _ hT.compl]
    have hzero (q : PhysicalSosDiagonalOrbit n a b) :
        Measure.dirac (sosPhysicalDiagonalObservation observe q) Tᶜ = 0 := by
      rw [Measure.dirac_apply' _ hT.compl, Set.indicator_of_notMem
        (show sosPhysicalDiagonalObservation observe q ∉ Tᶜ from fun hn => hn (hmatch q))]
    simp only [Measure.smul_apply, smul_eq_mul, hzero, mul_zero, tsum_zero]
  let := sosPhysicalDiagonalMeasure_isProbabilityMeasure β hβpos observe
  let S := s ∪ Tᶜ
  have hcomp := eventDifference_le_of_agreement P f' g' hf' hg' S
    (fun ω hω => by
      have hn : ω ∉ s := fun h => hω (Or.inl h)
      have ht : ω ∈ T := by_contra fun h => hω (Or.inr h)
      exact ht.resolve_left hn) E hE
  have hmass : P.real S ≤ P.real s := by
    refine (measureReal_union_le s Tᶜ).trans_eq ?_
    simp [Measure.real, hnull]
  have ha := sosPhysicalDiagonalMeasure_map_decoration β observe Prod.fst measurable_fst
  have hb := sosPhysicalDiagonalMeasure_map_decoration β observe Prod.snd measurable_snd
  change P.map f' = sosPhysicalDiagonalMeasure β (f ∘ e.symm) at ha
  change P.map g' = sosPhysicalDiagonalMeasure β (g ∘ e.symm) at hb
  rw [ha, hb] at hcomp
  have hs' : P.real s = (P.map f').real (Set.univ ×ˢ {SosPlanarHistoryObservation.failed}) := by
    rw [map_measureReal_apply hf' (MeasurableSet.univ.prod (measurableSet_singleton _))]
    congr 1
    ext ω
    simp [s, f']
  rw [ha] at hs'
  exact (hcomp.trans hmass).trans_eq hs'

/-- A successful volume observation restricts to the actual observations
of all smaller windows, in the same selected chart system. -/
theorem sosPhysicalHistoryVolumeObservation_subwindow_of_successful
    {n a b : ℕ+} {β : ℝ} {o : DiagonalPoint}
    (p : SosPhysicalDiagonalHistory n a b) {A W : Finset HexVertex} (hAW : A ⊆ W)
    (hW : sosPhysicalHistoryVolumeObservation β o p W ≠ SosPlanarHistoryObservation.failed) :
    sosRestrictPlanarHistoryObservation A (sosPhysicalHistoryVolumeObservation β o p W) =
      sosPhysicalHistoryVolumeObservation β o p A := by
  classical
  let R := sosPhysicalHistoryVolumeRadius n a b β o
  have hB : Nonempty (SosEnlargedCoefficientScales n a b β) := by
    by_contra hn
    apply hW
    unfold sosPhysicalHistoryVolumeObservation
    rw [dite_eq_right hn]
  have hC : Nonempty (SosPhysicalHistoryChartSystem n a b β R o) := by
    by_contra hn
    apply hW
    unfold sosPhysicalHistoryVolumeObservation
    dsimp only
    rw [dite_eq_left hB, dite_eq_right hn]
  have hb : ∀ x ∈ W, periodDistance true (triangleCenter x) o ≤ (R : ℝ) + 1 := by
    by_contra hn
    apply hW
    unfold sosPhysicalHistoryVolumeObservation
    dsimp only
    rw [dite_eq_left hB, dite_eq_left hC, ite_eq_right hn]
  have hw : sosPhysicalHistoryVolumeObservation β o p W =
      (hC.some p.1).completeObservation (sosPhysicalImageReference_monotone p.1) hB.some W p.2 := by
    unfold sosPhysicalHistoryVolumeObservation
    dsimp only
    rw [dite_eq_left hB, dite_eq_left hC, ite_eq_left hb]
  rw [hw] at hW ⊢
  have hF : ∀ d ∈ (SosPhysicalRadiusHistoryChart.observeFamily
      (sosPhysicalImageReference_monotone p.1) hB.some
      (sosHistory_overlapGasEquiv hB.some (sosPhysicalImageReference p.1)
        (sosPhysicalImageReference_monotone p.1) p.2) W).val,
      d.1 ⊆ (hC.some p.1).tiles.image (projectPeriodicTile n a b) := by
    intro d hd
    by_contra h
    exact hW ((hC.some p.1).completeObservation_eq_none_iff
      (sosPhysicalImageReference_monotone p.1) hB.some W p.2 |>.mpr ⟨d, hd, h⟩)
  exact sosPhysicalHistoryVolumeObservation_subwindow_of_contained p (hC.some p.1)
    hB hC le_rfl hAW hb hF

/-- Every measurable property of the complete diagonal atoms holds
almost surely for their original Gibbs probability law. -/
theorem sosPhysicalDiagonalMeasure_ae_of_atoms
    {n a b : ℕ+} {D : Type*} [MeasurableSpace D] (β : ℝ)
    (f : PhysicalSosDiagonalOrbit n a b → D)
    (S : Set (PhysicalPalmDiagonalData D)) (hS : MeasurableSet S)
    (h : ∀ q, sosPhysicalDiagonalObservation f q ∈ S) :
    ∀ᵐ x ∂sosPhysicalDiagonalMeasure β f, x ∈ S := by
  rw [ae_iff]
  change sosPhysicalDiagonalMeasure β f Sᶜ = 0
  unfold sosPhysicalDiagonalMeasure
  rw [Measure.smul_apply, Measure.sum_apply _ hS.compl]
  have hz (q : PhysicalSosDiagonalOrbit n a b) :
      Measure.dirac (sosPhysicalDiagonalObservation f q) Sᶜ = 0 := by
    rw [Measure.dirac_apply' _ hS.compl, Set.indicator_of_notMem
      (show sosPhysicalDiagonalObservation f q ∉ Sᶜ from fun hp => hp (h q))]
  simp only [Measure.smul_apply, smul_eq_mul, hz, mul_zero, tsum_zero]

/-- Two finite readouts of the same law have event error at most the
mass on which their agreement is unavailable. -/
theorem sosHistoryWindow_eventDifference_le_of_ae_agreement {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f g : Ω → X) (hf : Measurable f) (hg : Measurable g)
    (S : Set Ω) (hS : MeasurableSet S) (h : ∀ᵐ x ∂μ, x ∉ S → f x = g x)
    (E : Set X) (hE : MeasurableSet E) :
    |(μ.map f).real E - (μ.map g).real E| ≤ μ.real S := by
  let T : Set Ω := {x | x ∉ S → f x = g x}
  have hT : MeasurableSet T := by
    have he : T = S ∪ {x | f x = g x} := by
      ext x
      by_cases hx : x ∈ S <;> simp [T, hx]
    rw [he]
    exact hS.union (measurableSet_eq_fun hf hg)
  have hn : μ Tᶜ = 0 := ae_iff.mp h
  apply (eventDifference_le_of_agreement μ f g hf hg (S ∪ Tᶜ) ?_ E hE).trans
  · refine (measureReal_union_le _ _).trans_eq ?_
    simp [Measure.real, hn]
  · intro x hx
    exact (show x ∈ T from by_contra fun ht => hx (Or.inr ht)) (fun hs => hx (Or.inl hs))

end
end TiltedIsing.Impl.Transfer
end
