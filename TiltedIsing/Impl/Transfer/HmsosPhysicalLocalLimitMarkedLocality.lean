-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPlanarKernelSequence
public import TiltedIsing.Impl.Hmsos.ConditionalLocalityMarkedFiberLaw
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitJointConditioning
import TiltedIsing.Impl.Hmsos.ConditionalLocalitySwitching
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! # Locality estimates for complete HMSOS window observations -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Hmsos TiltedIsing.Impl.Ising TiltedIsing.Impl.Ising.ContourGas
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open MeasureTheory
open scoped Classical ENNReal
noncomputable section

private theorem hmsosAllowedFamilyEventDifference_le_of_TV {G : ContourGasCarrier}
    {z : G.Carrier → NNReal} {L M : Set G.Carrier}
    (π : Law z L) (ρ : Law z M) {X Y : Type*}
    (view : Finset G.Carrier → X) (read : X → Y) (b : ℝ)
    (h : hmsosAllowedFamilyTV π ρ view ≤ b) (E : Set Y) :
    |hmsosAllowedFamilyEventMass π (read ∘ view) E -
      hmsosAllowedFamilyEventMass ρ (read ∘ view) E| ≤ b := by
  have hmass {D : Set G.Carrier} (σ : Law z D) (E : Set X) :
      0 ≤ hmsosAllowedFamilyEventMass σ view E ∧
        hmsosAllowedFamilyEventMass σ view E ≤ 1 := by
    let f (F : GasAllowedFamily (G := G) D) :=
      if view F.val.val ∈ E then probability σ F else 0
    have hn (F) : 0 ≤ probability σ F := ENNReal.toReal_nonneg
    have hnonneg (F) : 0 ≤ f F := by unfold f; split_ifs <;> simp [hn]
    have hle (F) : f F ≤ probability σ F := by unfold f; split_ifs <;> simp [hn]
    change 0 ≤ (∑' F, f F) ∧ (∑' F, f F) ≤ 1
    rw [← probability_sum σ]
    exact ⟨tsum_nonneg hnonneg,
      ((probability_summable σ).of_nonneg_of_le hnonneg hle).tsum_le_tsum hle
        (probability_summable σ)⟩
  have hbdd : BddAbove {t : ℝ | ∃ E : Set X,
      t = |hmsosAllowedFamilyEventMass π view E - hmsosAllowedFamilyEventMass ρ view E|} := by
    refine ⟨1, ?_⟩
    rintro _ ⟨E, rfl⟩
    obtain ⟨hp₀, hp₁⟩ := hmass π E
    obtain ⟨hq₀, hq₁⟩ := hmass ρ E
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  change |hmsosAllowedFamilyEventMass π view (read ⁻¹' E) -
    hmsosAllowedFamilyEventMass ρ view (read ⁻¹' E)| ≤ b
  exact (le_csSup hbdd ⟨read ⁻¹' E, rfl⟩).trans h

private theorem hmsosAllowedFamilyEventMass_eq_measure {G : ContourGasCarrier}
    {z : G.Carrier → NNReal} {L : Set G.Carrier} (π : Law z L)
    {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (observe : Finset G.Carrier → X) (E : Set X) :
    ((lawPMF π).map (fun F => observe F.val.val)).toMeasure.real E =
      hmsosAllowedFamilyEventMass π observe E := by
  rw [Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (MeasurableSet.of_discrete),
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
  rw [ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro F
    by_cases h : observe F.val.val ∈ E <;> simp [probability, h]
  · intro F
    by_cases h : observe F.val.val ∈ E
    · simpa [h] using (lawPMF π).apply_ne_top F
    · simp [h]

/-- Reading a statistic of a full gas window cannot increase the event
TV. The joint-limit convention uses full ℓ¹, giving the factor two. -/
theorem hmsosAllowedFamily_jointTV_comp_le_of_bound {G : ContourGasCarrier}
    {z : G.Carrier → NNReal} {L M : Set G.Carrier} (π : Law z L) (ρ : Law z M)
    {X Y : Type*} [Countable Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (view : Finset G.Carrier → X) (read : X → Y) (b : ℝ)
    (h : hmsosAllowedFamilyTV π ρ view ≤ b) :
    jointLimitTV ((lawPMF π).map (fun F => read (view F.val.val))).toMeasure
      ((lawPMF ρ).map (fun F => read (view F.val.val))).toMeasure ≤ 2 * b := by
  apply hmsosJointLimitTV_le_two_of_event_bound
  intro E
  change |((lawPMF π).map (fun F => (read ∘ view) F.val.val)).toMeasure.real E -
    ((lawPMF ρ).map (fun F => (read ∘ view) F.val.val)).toMeasure.real E| ≤ b
  rw [hmsosAllowedFamilyEventMass_eq_measure π (read ∘ view),
    hmsosAllowedFamilyEventMass_eq_measure ρ (read ∘ view)]
  exact hmsosAllowedFamilyEventDifference_le_of_TV π ρ view read b h E

/-- The complete representative is read from the selected gas atoms by
keeping the entire support and the entire relative spin change. -/
theorem hmsosMarkedView_completeState {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (σ : HmsosPeriodicCompleteFiberState φ) (A : HmsosReferenceWindow n Θ₁ Θ₂) :
    (hmsosPeriodicMarkedDefectView φ A
      (hmsosPeriodicCompleteState_toMarkedFamily σ).1).image
      (fun d => (⟨d.support, hmsosPeriodicMarkedDefectSpinChange d⟩ :
        HmsosLocalDefectDatum n Θ₁ Θ₂)) =
      hmsosDefectListRepresentative φ A σ.val := by
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  let C := quotientSupportComponentFamily Q
    (quotientFiberDefectSupportFinset Q φ.quotientHeight σ.val)
  let atom (D : {D // D ∈ C}) := hmsosPeriodicCompleteState_componentAtom σ D.val D.property
  let datum (d : HmsosPeriodicMarkedDefect φ) : HmsosLocalDefectDatum n Θ₁ Θ₂ :=
    ⟨d.support, hmsosPeriodicMarkedDefectSpinChange d⟩
  have hd (D : {D // D ∈ C}) :
      datum (atom D) = ⟨D.val, hmsosIsolatedSpinChange φ σ.val D.val⟩ := by
    apply congrArg (fun f => (⟨D.val, f⟩ : HmsosLocalDefectDatum n Θ₁ Θ₂))
    funext c
    change hmsosIsolatedSpinChange φ (atom D).state.val D.val c = _
    unfold hmsosIsolatedSpinChange
    rw [show (atom D).state.val.val = _ from
      hmsosPeriodicCompleteState_componentAtom_config σ D.val D.property]
    unfold isolateQuotientPatch
    split_ifs <;> first | rfl | contradiction
  change ((Finset.univ.image atom).filter
    (hmsosPeriodicMarkedDefectTouchesWindow φ A)).image datum = _
  rw [Finset.filter_image, Finset.image_image]
  apply Finset.ext
  intro d
  constructor
  · intro h
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp h
    change datum (atom D) ∈ hmsosDefectListRepresentative φ A σ.val
    rw [hd D]
    apply Finset.mem_image.mpr
    exact ⟨D.val, Finset.mem_filter.mpr ⟨D.property, (Finset.mem_filter.mp hD).2⟩, rfl⟩
  · intro h
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hC, hA⟩ := Finset.mem_filter.mp hD
    let E : {D // D ∈ C} := ⟨D, hC⟩
    exact Finset.mem_image.mpr ⟨E, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩, hd E⟩

/-- Read all subwindows from a common gas view. The output retains the
planar or period-labelled branch prescribed by each subwindow separately. -/
def hmsosGasSubwindowReadout {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (B : Finset HexVertex)
    (V : Finset (HmsosPeriodicMarkedDefect φ)) (A : Finset HexVertex) :
    HmsosCommonMarkedList :=
  if h : ∃ σ : HmsosPeriodicCompleteFiberState φ,
    hmsosPeriodicMarkedDefectView φ
      (B.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂))
      (hmsosPeriodicCompleteState_toMarkedFamily σ).1 = V
  then hmsosFaithfulObservation φ h.choose.val A
  else .inl (Quotient.mk _ ∅)

/-- The gas readout is exact on the range, including wrapping configurations. -/
theorem hmsosGasSubwindowReadout_completeState {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (σ : HmsosPeriodicCompleteFiberState φ)
    {A B : Finset HexVertex} (hAB : A ⊆ B) :
    hmsosGasSubwindowReadout φ B
      (hmsosPeriodicMarkedDefectView φ
        (B.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂))
        (hmsosPeriodicCompleteState_toMarkedFamily σ).1) A =
      hmsosFaithfulObservation φ σ.val A := by
  unfold hmsosGasSubwindowReadout
  split_ifs with h
  · apply hmsosFaithfulObservation_eq_of_supersetDefectList_eq φ _ _ _ _ hAB
    rw [← hmsosMarkedView_completeState, ← hmsosMarkedView_completeState, h.choose_spec]
  · exact (h ⟨σ, rfl⟩).elim

/-- A function of finitely many faithful observations is a cylinder
observable for the marked gas on the union window (Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
theorem hmsosGasSubwindowReadout_observable {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (B : Finset HexVertex)
    (F : HmsosCommonDecoration → ℝ) :
    ObservableOn (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectWindowTypes φ
        (B.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)))
      (F ∘ hmsosGasSubwindowReadout φ B ∘ hmsosPeriodicMarkedDefectView φ
        (B.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂))) := by
  intro X Y hXY
  exact congrArg (F ∘ hmsosGasSubwindowReadout φ B)
    (hmsosPeriodicMarkedDefectView_observable φ _ X Y hXY)

private theorem hmsosGasComplete_roundTrip {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (F : GasAllowedFamily (G := hmsosPeriodicMarkedDefectCarrier φ) Set.univ) :
    (hmsosPeriodicCompleteState_toMarkedFamily
      (hmsosPeriodicMarkedCompleteGasEquiv φ F)).val = F.val.val :=
  congrArg Subtype.val
    (hmsosPeriodicMarkedFamily_toState_toMarkedFamily F.val)

private theorem hmsosGasCutoff_roundTrip {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (F : GasAllowedFamily (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectAllowed φ o r)) :
    (hmsosPeriodicCompleteState_toMarkedFamily
      (⟨(hmsosPeriodicMarkedTruncatedGasEquiv φ o r F).val,
        (hmsosPeriodicMarkedTruncatedGasEquiv φ o r F).property.1⟩ :
        HmsosPeriodicCompleteFiberState φ)).val = F.val.val :=
  congrArg Subtype.val
    (hmsosPeriodicMarkedFamily_toState_toMarkedFamily F.val)

/-- The complete and radius-truncated physical fibers satisfy the same
quenched bound on any finite set of faithful subwindow lists. Read the
two laws from the same union-window gas statistic before applying TV
contraction (eq. (6.20) [`eq:conditional-locality-witness`]). -/
theorem hmsosFaithfulFiber_jointTV_of_markedBound {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (hβ : hmsosConditionalLocalityBetaThreshold ≤ β)
    (W : Finset (Finset HexVertex)) (B : Finset HexVertex)
    (hWB : ∀ A ∈ W, A ⊆ B) (b : ℝ)
    (h : let hs := hmsosConditionalLocalityWeightSummable_of_largeBeta β φ hβ
      hmsosAllowedFamilyTV (hmsosPeriodicMarkedCompleteLaw_of_summable β φ hs)
        (hmsosPeriodicMarkedTruncatedLaw_of_summable β φ o r ⟨β, le_rfl, hs⟩)
        (hmsosPeriodicMarkedDefectView φ
          (B.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂))) ≤ b) :
    let hs := hmsosConditionalLocalityWeightSummable_of_largeBeta β φ hβ
    jointLimitTV
      ((hmsosPeriodicCompleteFiberPMF_of_summable β φ hs).map
        (fun σ (A : W) => hmsosFaithfulObservation φ σ.val A.val)).toMeasure
      ((hmsosRadiusTruncatedStatePMF_of_summable β φ o r ⟨β, le_rfl, hs⟩).map
        (fun σ (A : W) => hmsosFaithfulObservation φ σ.val A.val)).toMeasure ≤ 2 * b := by
  let hs := hmsosConditionalLocalityWeightSummable_of_largeBeta β φ hβ
  let P := hmsosPeriodicMarkedCompleteLaw_of_summable β φ hs
  let R := hmsosPeriodicMarkedTruncatedLaw_of_summable β φ o r ⟨β, le_rfl, hs⟩
  let V := hmsosPeriodicMarkedDefectView φ
    (B.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂))
  let read (F : Finset (HmsosPeriodicMarkedDefect φ)) (A : W) :=
    hmsosGasSubwindowReadout φ B F A.val
  have hp (F : GasAllowedFamily (G := hmsosPeriodicMarkedDefectCarrier φ) Set.univ) :
      read (V F.val.val) = fun A =>
        hmsosFaithfulObservation φ (hmsosPeriodicMarkedCompleteGasEquiv φ F).val A.val := by
    funext A
    change hmsosGasSubwindowReadout φ B (V F.val.val) A.val = _
    rw [← hmsosGasComplete_roundTrip φ F]
    exact hmsosGasSubwindowReadout_completeState φ _ (hWB A.val A.property)
  have hr (F : GasAllowedFamily (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectAllowed φ o r)) :
      read (V F.val.val) = fun A =>
        hmsosFaithfulObservation φ (hmsosPeriodicMarkedTruncatedGasEquiv φ o r F).val A.val := by
    funext A
    change hmsosGasSubwindowReadout φ B (V F.val.val) A.val = _
    rw [← hmsosGasCutoff_roundTrip φ o r F]
    exact hmsosGasSubwindowReadout_completeState φ _ (hWB A.val A.property)
  have htv := hmsosAllowedFamily_jointTV_comp_le_of_bound P R V read b h
  simp_rw [hp, hr] at htv
  have hpmap := congrArg
    (fun p : PMF (HmsosPeriodicCompleteFiberState φ) =>
      p.map (fun σ (A : W) => hmsosFaithfulObservation φ σ.val A.val))
    (hmsosPeriodicMarkedCompleteLaw_map_eq_fiber β φ hs)
  have hrmap := congrArg
    (fun p : PMF (HmsosRadiusTruncatedStateSpace φ o r) =>
      p.map (fun σ (A : W) => hmsosFaithfulObservation φ σ.val A.val))
    (hmsosPeriodicMarkedTruncatedLaw_map_eq_fiber β φ o r ⟨β, le_rfl, hs⟩)
  simp only [PMF.map_comp, Function.comp_def] at hpmap hrmap
  rw [hpmap, hrmap] at htv
  exact htv

private theorem hmsosAllowedFamily_expectation_eq_integral {G : ContourGasCarrier}
    {z : G.Carrier → NNReal} {L : Set G.Carrier} (π : Law z L)
    {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (read : Finset G.Carrier → X) (f : X → ℝ) (b : ℝ)
    (h : ∀ F : GasAllowedFamily (G := G) L, |f (read F.val.val)| ≤ b) :
    expectation π (f ∘ read) =
      ∫ x, f x ∂((lawPMF π).map (fun F => read F.val.val)).toMeasure := by
  let : MeasurableSpace (GasAllowedFamily (G := G) L) := ⊤
  let : DiscreteMeasurableSpace (GasAllowedFamily (G := G) L) := ⟨fun _ => trivial⟩
  have hf : Measurable f := Measurable.of_discrete
  have hr : Measurable (fun F : GasAllowedFamily (G := G) L => read F.val.val) :=
    Measurable.of_discrete
  have hint : Integrable (fun F : GasAllowedFamily (G := G) L => f (read F.val.val))
      (lawPMF π).toMeasure :=
    jointLimit_bounded_integrable _ _ (hf.comp hr) b h
  rw [← PMF.toMeasure_map _ _ hr, integral_map_of_stronglyMeasurable hr hf.stronglyMeasurable,
    PMF.integral_eq_tsum _ _ hint]
  simp only [expectation, probability, smul_eq_mul, Function.comp_apply]

/-- The source covariance bound applies to arbitrary finite vectors
of faithful lists. Each vector is read from its entire union window
before taking the covariance (eq. (6.21) [`eq:conditional-covariance-witness`]). -/
theorem hmsosFaithfulFiber_jointCovariance_of_markedBound {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (hβ : hmsosConditionalLocalityBetaThreshold ≤ β)
    (A B : Finset HexVertex) (U V : Finset (Finset HexVertex))
    (hU : ∀ W ∈ U, W ⊆ A) (hV : ∀ W ∈ V, W ⊆ B)
    (f : (U → HmsosCommonMarkedList) → ℝ) (g : (V → HmsosCommonMarkedList) → ℝ)
    (M N b : ℝ)
    (hf : ∀ L, |f L| ≤ M) (hg : ∀ L, |g L| ≤ N)
    (h : let D := hmsosPeriodicMarkedDefectCarrier φ
      let π := hmsosPeriodicMarkedCompleteLaw_of_summable β φ
        (hmsosConditionalLocalityWeightSummable_of_largeBeta β φ hβ)
      ∀ F G : Finset D.Carrier → ℝ,
        ObservableOn (G := D) (hmsosPeriodicMarkedDefectWindowTypes φ
          (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂))) F →
        ObservableOn (G := D) (hmsosPeriodicMarkedDefectWindowTypes φ
          (B.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂))) G →
        (∀ X : GasAllowedFamily (G := D) Set.univ, |F X.val.val| ≤ M) →
        (∀ X : GasAllowedFamily (G := D) Set.univ, |G X.val.val| ≤ N) →
        |expectation π (fun X => F X * G X) - expectation π F * expectation π G| ≤ b) :
    let P := ((hmsosPeriodicCompleteFiberPMF_of_summable β φ
      (hmsosConditionalLocalityWeightSummable_of_largeBeta β φ hβ)).map
        (fun σ W => hmsosFaithfulObservation φ σ.val W)).toMeasure
    |jointLimitCovariance P (fun X => f (U.restrict X)) (fun X => g (V.restrict X))| ≤ b := by
  let hs := hmsosConditionalLocalityWeightSummable_of_largeBeta β φ hβ
  let π := hmsosPeriodicMarkedCompleteLaw_of_summable β φ hs
  let view (W' : Finset HexVertex) := hmsosPeriodicMarkedDefectView φ
    (W'.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂))
  let R (W' : Finset HexVertex) (X : Finset (HmsosPeriodicMarkedDefect φ)) :=
    hmsosGasSubwindowReadout φ W' (view W' X)
  let f' (u : HmsosCommonDecoration) := f (U.restrict u)
  let g' (u : HmsosCommonDecoration) := g (V.restrict u)
  let read (X : Finset (HmsosPeriodicMarkedDefect φ)) : (U → HmsosCommonMarkedList) × (V → HmsosCommonMarkedList) :=
    (U.restrict (R A X), V.restrict (R B X))
  let P := ((hmsosPeriodicCompleteFiberPMF_of_summable β φ hs).map
    (fun σ => (U.restrict (hmsosFaithfulObservation φ σ.val), V.restrict (hmsosFaithfulObservation φ σ.val)))).toMeasure
  let D : Measure HmsosCommonDecoration := ((hmsosPeriodicCompleteFiberPMF_of_summable β φ hs).map
    (fun σ W => hmsosFaithfulObservation φ σ.val W)).toMeasure
  let p (u : HmsosCommonDecoration) := (U.restrict u, V.restrict u)
  have hp : Measurable p := (Finset.measurable_restrict U).prodMk (Finset.measurable_restrict V)
  have hD : D.map p = P := by
    unfold D P
    rw [PMF.toMeasure_map _ _ hp, PMF.map_comp]
    rfl
  have hread (X : GasAllowedFamily (G := hmsosPeriodicMarkedDefectCarrier φ) Set.univ) :
      read X.val.val =
        let σ := hmsosPeriodicMarkedCompleteGasEquiv φ X
        (U.restrict (hmsosFaithfulObservation φ σ.val), V.restrict (hmsosFaithfulObservation φ σ.val)) := by
    unfold read R view
    rw [← hmsosGasComplete_roundTrip φ X]
    apply Prod.ext
    · funext W
      exact hmsosGasSubwindowReadout_completeState φ _ (hU W.val W.property)
    · funext W
      exact hmsosGasSubwindowReadout_completeState φ _ (hV W.val W.property)
  have hmaps : ((lawPMF π).map (fun X => read X.val.val)).toMeasure = P := by
    have hm := congrArg
      (fun p : PMF (HmsosPeriodicCompleteFiberState φ) =>
        p.map (fun σ => (U.restrict (hmsosFaithfulObservation φ σ.val),
          V.restrict (hmsosFaithfulObservation φ σ.val))))
      (hmsosPeriodicMarkedCompleteLaw_map_eq_fiber β φ hs)
    simp only [PMF.map_comp, Function.comp_def] at hm
    simp_rw [hread]
    rw [hm]
  let F := f' ∘ R A
  let G := g' ∘ R B
  have hF := hmsosGasSubwindowReadout_observable φ A f'
  have hG := hmsosGasSubwindowReadout_observable φ B g'
  have hBound := h F G hF hG (fun _ => hf _) (fun _ => hg _)
  let ff (x : (U → HmsosCommonMarkedList) × (V → HmsosCommonMarkedList)) := f x.1
  let gg (x : (U → HmsosCommonMarkedList) × (V → HmsosCommonMarkedList)) := g x.2
  have hff : Measurable ff := Measurable.of_discrete
  have hgg : Measurable gg := Measurable.of_discrete
  have hfmean := hmsosAllowedFamily_expectation_eq_integral π read ff M (fun _ => hf _)
  have hgmean := hmsosAllowedFamily_expectation_eq_integral π read gg N (fun _ => hg _)
  have hpmean := hmsosAllowedFamily_expectation_eq_integral π read (fun x => ff x * gg x)
    (M * N) (fun X => by
      rw [abs_mul]
      exact mul_le_mul (hf (read X.val.val).1) (hg (read X.val.val).2)
        (abs_nonneg (g (read X.val.val).2))
        ((abs_nonneg (f (read X.val.val).1)).trans (hf _)))
  rw [hmaps, ← hD, integral_map_of_stronglyMeasurable hp hff.stronglyMeasurable] at hfmean
  rw [hmaps, ← hD, integral_map_of_stronglyMeasurable hp hgg.stronglyMeasurable] at hgmean
  have hprod : Measurable (fun x => ff x * gg x) := hff.mul hgg
  rw [hmaps, ← hD, integral_map_of_stronglyMeasurable hp hprod.stronglyMeasurable] at hpmean
  change expectation π F = (∫ x, f' x ∂D) at hfmean
  change expectation π G = (∫ x, g' x ∂D) at hgmean
  change expectation π (fun X => F X * G X) = (∫ x, f' x * g' x ∂D) at hpmean
  change |jointLimitCovariance D f' g'| ≤ b
  unfold jointLimitCovariance
  rw [← hfmean, ← hgmean, ← hpmean]
  exact hBound

/-- Reading two separated faithful windows preserves exactly the gas
covariance and its bound, including the wrapped observations. -/
theorem hmsosFaithfulFiber_covariance_of_markedBound {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (hβ : hmsosConditionalLocalityBetaThreshold ≤ β)
    (A B : Finset HexVertex) (f g : HmsosCommonMarkedList → ℝ) (M N b : ℝ)
    (hf : ∀ L, |f L| ≤ M) (hg : ∀ L, |g L| ≤ N)
    (h : let D := hmsosPeriodicMarkedDefectCarrier φ
      let π := hmsosPeriodicMarkedCompleteLaw_of_summable β φ
        (hmsosConditionalLocalityWeightSummable_of_largeBeta β φ hβ)
      ∀ F G : Finset D.Carrier → ℝ,
        ObservableOn (G := D) (hmsosPeriodicMarkedDefectWindowTypes φ
          (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂))) F →
        ObservableOn (G := D) (hmsosPeriodicMarkedDefectWindowTypes φ
          (B.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂))) G →
        (∀ X : GasAllowedFamily (G := D) Set.univ, |F X.val.val| ≤ M) →
        (∀ X : GasAllowedFamily (G := D) Set.univ, |G X.val.val| ≤ N) →
        |expectation π (fun X => F X * G X) - expectation π F * expectation π G| ≤ b) :
    let P := ((hmsosPeriodicCompleteFiberPMF_of_summable β φ
      (hmsosConditionalLocalityWeightSummable_of_largeBeta β φ hβ)).map
        (fun σ W => hmsosFaithfulObservation φ σ.val W)).toMeasure
    |jointLimitCovariance P (fun X => f (X A)) (fun X => g (X B))| ≤ b := by
  let U := ({A} : Finset (Finset HexVertex))
  let V := ({B} : Finset (Finset HexVertex))
  have hU : ∀ W ∈ U, W ⊆ A := by
    intro W hW
    rw [Finset.mem_singleton.mp hW]
  have hV : ∀ W ∈ V, W ⊆ B := by
    intro W hW
    rw [Finset.mem_singleton.mp hW]
  exact hmsosFaithfulFiber_jointCovariance_of_markedBound β φ hβ A B U V hU hV
    (fun X => f (X ⟨A, Finset.mem_singleton_self A⟩))
    (fun X => g (X ⟨B, Finset.mem_singleton_self B⟩))
    M N b (fun _ => hf _) (fun _ => hg _) h

/-- Integrating a transported pointwise locality estimate over the
reference law preserves its annealed bound. The error can be the
integrable tiling-side witness error. -/
theorem hmsosAnnealedMarkedEstimate_of_pointwise {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (error statistic : Ω → ℝ) (b : ℝ)
    (herror : Integrable error ν) (hbound : ∫ ω, error ω ∂ν ≤ b)
    (hstat : ∀ᵐ ω ∂ν, 0 ≤ statistic ω ∧ statistic ω ≤ error ω) :
    ∫ ω, statistic ω ∂ν ≤ b :=
  (integral_mono_of_nonneg (hstat.mono fun _ h => h.1) herror
    (hstat.mono fun _ h => h.2)).trans hbound

end
end TiltedIsing.Impl.Transfer
end
