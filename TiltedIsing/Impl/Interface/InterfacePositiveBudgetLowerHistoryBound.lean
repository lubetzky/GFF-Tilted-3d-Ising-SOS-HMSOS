-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ReplacementPatchHistorySum
public import TiltedIsing.Impl.Sos.PositiveBudgetNode
public import TiltedIsing.Impl.Sos.OuterReferenceFaceCorrespondence
public import TiltedIsing.Impl.Sos.PositiveExpansionCoefficients

/-! # The lower-history part of the interface replacement-patch estimate

The SOS collection budget, transported to finite physical oriented-face patches
(the proof of Proposition 3.25 [`prop:interface-positive-budget`]). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped Classical ENNReal
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

private noncomputable def interfacePositiveBudgetSOSWindow
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hW : (W : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1) :
    Finset (SosExpansionPlaquette φ hφ) := by
  classical
  let e := sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
    (sosOuterSurfaceReference φ hφ)
  let f : {q : QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) // q ∈ W} →
      SosExpansionPlaquette φ hφ := fun q => e.symm ⟨q.1, hW q.2⟩
  exact W.attach.image f

private theorem interfacePositiveBudgetSOSWindow_card
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hW : (W : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1) :
    (interfacePositiveBudgetSOSWindow (φ := φ) (hφ := hφ) W hW).card = W.card := by
  classical
  let e := sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
    (sosOuterSurfaceReference φ hφ)
  let f : {q : QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) // q ∈ W} →
      SosExpansionPlaquette φ hφ := fun q => e.symm ⟨q.1, hW q.2⟩
  change (W.attach.image f).card = W.card
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have hab' : (⟨a.1, hW a.2⟩ : {q : QuotientOrientedFace
        (tiltedTorusQuotientCarrier n Θ₁ Θ₂) //
        q ∈ interfaceQuotientFaces n Θ₁ Θ₂ (sosOuterSurfaceReference φ hφ).1}) =
      ⟨b.1, hW b.2⟩ := e.symm.injective hab
    exact congrArg (fun z : {q : QuotientOrientedFace
      (tiltedTorusQuotientCarrier n Θ₁ Θ₂) //
      q ∈ interfaceQuotientFaces n Θ₁ Θ₂ (sosOuterSurfaceReference φ hφ).1} => z.1) hab'
  rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]

private theorem interfacePositiveBudgetSOSWindow_physicalImage
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hW : (W : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1) :
    sosOuterPhysicalWindow (sosOuterSurfaceReference φ hφ)
      ((interfacePositiveBudgetSOSWindow (φ := φ) (hφ := hφ) W hW : Finset _) : Set _) =
        (W : Set _) := by
  classical
  let e := sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
    (sosOuterSurfaceReference φ hφ)
  change (fun p : SosExpansionPlaquette φ hφ => (e p).1) ''
      (W.attach.image (fun q : {q : QuotientOrientedFace
        (tiltedTorusQuotientCarrier n Θ₁ Θ₂) // q ∈ W} =>
          e.symm ⟨q.1, hW q.2⟩) : Set _) = (W : Set _)
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hp with ⟨b, hb, hbp⟩
    subst p
    change (e (e.symm ⟨b.1, hW b.2⟩)).1 ∈ W
    have he := congrArg Subtype.val
      (e.apply_symm_apply (⟨b.1, hW b.2⟩ : _))
    rw [he]
    exact b.property
  · intro hq
    let b : {q : QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) // q ∈ W} :=
      ⟨q, hq⟩
    refine ⟨e.symm ⟨q, hW hq⟩,
      Finset.mem_image.mpr ⟨b, Finset.mem_attach _ _, rfl⟩, ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨q, hW hq⟩)

private theorem interfaceLowerHistoryAllowed_iff_assignedFootprints
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) :
    (∀ C : (historyOverlapGraph h).ConnectedComponent,
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        historyFootprint h C ⊆ (W : Set _)) ↔
    (∀ d : HistoryDefect h,
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        historyAssignedFootprint h d ⊆ (W : Set _)) := by
  constructor
  · intro hC d q hq
    let C := (historyOverlapGraph h).connectedComponentMk d
    apply hC C
    rcases hq with ⟨r, hr, rfl⟩
    refine ⟨r, ?_, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨d, by
      exact (SimpleGraph.ConnectedComponent.mem_supp_iff C d).mpr rfl, hr⟩
  · intro hd C q hq
    rcases hq with ⟨r, hr, rfl⟩
    obtain ⟨d, hdC, hrd⟩ := Set.mem_iUnion₂.mp hr
    exact hd d ⟨r, hrd, rfl⟩

private theorem interfaceLowerHistoryAllowed_iff_sosRestricted
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hW : (W : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1) :
    (∀ C : (historyOverlapGraph h).ConnectedComponent,
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        historyFootprint h C ⊆ (W : Set _)) ↔
      sosRestrictedHistoryAllowed φ hφ
        ((interfacePositiveBudgetSOSWindow W hW : Finset _) : Set _) h := by
  calc
    (∀ C : (historyOverlapGraph h).ConnectedComponent,
        quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
          historyFootprint h C ⊆ (W : Set _)) ↔
      ∀ d : HistoryDefect h,
        quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
          historyAssignedFootprint h d ⊆ (W : Set _) :=
      interfaceLowerHistoryAllowed_iff_assignedFootprints h W
    _ ↔ ∀ d : HistoryDefect h,
        (sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
          (sosOuterSurfaceReference φ hφ)).symm ''
          sosOuterPhysicalFootprintOrbits (historyAssignedFootprint h d)
            (historyAssignedFootprint_subset h d) ⊆
          ((interfacePositiveBudgetSOSWindow W hW : Finset _) : Set _) := by
      constructor
      · intro hall d
        exact (sosOuterPhysicalFootprint_window_iff
          (sosOuterSurfaceReference φ hφ) (historyAssignedFootprint h d)
          (historyAssignedFootprint_subset h d)
          ((interfacePositiveBudgetSOSWindow W hW : Finset _) : Set _)).mpr
          (by
            rw [interfacePositiveBudgetSOSWindow_physicalImage
              (φ := φ) (hφ := hφ) W hW]
            exact hall d)
      · intro hall d
        have hphysical := (sosOuterPhysicalFootprint_window_iff
          (sosOuterSurfaceReference φ hφ) (historyAssignedFootprint h d)
          (historyAssignedFootprint_subset h d)
          ((interfacePositiveBudgetSOSWindow W hW : Finset _) : Set _)).mp (hall d)
        rw [interfacePositiveBudgetSOSWindow_physicalImage
          (φ := φ) (hφ := hφ) W hW] at hphysical
        exact hphysical
    _ ↔ sosExpansionHistoryFootprint h ⊆
        ((interfacePositiveBudgetSOSWindow W hW : Finset _) : Set _) := by
      simp only [sosExpansionHistoryFootprint, Set.iUnion_subset_iff]
    _ ↔ sosRestrictedHistoryAllowed φ hφ
        ((interfacePositiveBudgetSOSWindow (φ := φ) (hφ := hφ) W hW : Finset _) : Set _) h :=
      sosExpansionHistoryFootprint_subset_iff h
        ((interfacePositiveBudgetSOSWindow (φ := φ) (hφ := hφ) W hW : Finset _) : Set _)

/-- The SOS collection budget on a finite physical patch, with the source lower-history carrier
`InterfaceLowerHistoriesIn` and the actual quotient reference-face cardinality. -/
theorem interfaceLowerHistoryPatchSum_le_sosBudget :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
        (hφ : IsMonotoneSurface φ.1)
        (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))),
      (W : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1 →
      interfaceLowerHistoryPatchSum (φ := φ) (hφ := hφ) t W ≤
        ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) * W.card)) := by
  obtain ⟨C,t₀,ε,hC,hbudget⟩ := sosPositiveBudget_node
  refine ⟨C,t₀,hC,?_⟩
  intro t ht n Θ₁ Θ₂ φ hφ W hW
  let Wq := interfacePositiveBudgetSOSWindow (φ := φ) (hφ := hφ) W hW
  have hcard := interfacePositiveBudgetSOSWindow_card (φ := φ) (hφ := hφ) W hW
  have hsubset (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :=
    interfaceLowerHistoryAllowed_iff_sosRestricted
      (φ := φ) (hφ := hφ) h W hW
  have hrate := (hbudget t ht).2.2.1
  let good : twoStepHistory n Θ₁ Θ₂ φ hφ → Prop := fun h =>
    ∀ C : (historyOverlapGraph h).ConnectedComponent,
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        historyFootprint h C ⊆ (W : Set _)
  let weight : twoStepHistory n Θ₁ Θ₂ φ hφ → ENNReal := fun h =>
    ENNReal.ofReal (Real.exp (-t * h.excess))
  have hsum : interfaceLowerHistoryPatchSum (φ := φ) (hφ := hφ) t W =
      ∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
        if good h then weight h else 0 := by
    unfold interfaceLowerHistoryPatchSum
    change (∑' h : {h : twoStepHistory n Θ₁ Θ₂ φ hφ // good h}, weight h.1) = _
    calc
      _ = ∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
          Set.indicator good weight h := tsum_subtype good weight
      _ = _ := by
        apply tsum_congr
        intro h
        change Set.indicator {x : twoStepHistory n Θ₁ Θ₂ φ hφ | good x}
          weight h = _
        by_cases hh : good h
        · have hh' : h ∈ {x : twoStepHistory n Θ₁ Θ₂ φ hφ | good x} := hh
          rw [Set.indicator_of_mem hh']
          simp [hh]
        · have hh' : h ∉ {x : twoStepHistory n Θ₁ Θ₂ φ hφ | good x} := hh
          rw [Set.indicator_of_notMem hh']
          simp [hh]
  have hsumSos : (∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
        if good h then weight h else 0) =
      ∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
        if sosRestrictedHistoryAllowed φ hφ (Wq : Set _) h then weight h else 0 := by
    apply tsum_congr
    intro h
    have hp := hsubset h
    change good h ↔ sosRestrictedHistoryAllowed φ hφ (Wq : Set _) h at hp
    by_cases hall : good h
    · have hsos := hp.mp hall
      rw [if_pos hall, if_pos hsos]
    · have hsos : ¬ sosRestrictedHistoryAllowed φ hφ (Wq : Set _) h :=
        fun hsos => hall (hp.mpr hsos)
      rw [if_neg hall, if_neg hsos]
  have hcardSet : ((↑Wq : Set (SosExpansionPlaquette φ hφ)).ncard : ℝ) =
      (W.card : ℝ) := by
    calc
      ((↑Wq : Set (SosExpansionPlaquette φ hφ)).ncard : ℝ) =
          (Wq.card : ℝ) := by simp
      _ = (W.card : ℝ) := by rw [hcard]
  rw [hsum, hsumSos]
  calc
    _ ≤ ENNReal.ofReal (Real.exp
        ((ε t + ε (t - ε t)) *
          ((↑Wq : Set (SosExpansionPlaquette φ hφ)).ncard : ℝ))) :=
      (hbudget t ht).2.2.2 n Θ₁ Θ₂ φ hφ
        (↑Wq : Set (SosExpansionPlaquette φ hφ))
    _ ≤ ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) * W.card)) := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      rw [hcardSet]
      exact mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg W.card)

end
end TiltedIsing.Impl.Interface

end
