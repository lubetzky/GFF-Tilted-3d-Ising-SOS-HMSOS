-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Hmsos.ConditionalLocalityMarkedFiberLaw
public import TiltedIsing.Impl.Ising.ContourCollectionDeletion
public import TiltedIsing.Impl.Ising.ContourKernelProbabilityBridge
public import TiltedIsing.Impl.Tetris.CompatibleFamily

/-! # Mixed-law Peierls bounds for complete and truncated HMSOS gases

The hard-core occurrence estimate is independent of the allowed family. In particular, it
applies to a complete first copy and a radius-truncated second copy while both use the complete
marked-defect activities (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Hmsos

open TiltedIsing.Impl.Ising.ContourGas
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open scoped BigOperators Classical
noncomputable section
attribute [local instance] Classical.propDecidable

private noncomputable instance mixedPeierls_supportFintype
    (n Θ₁ Θ₂ : ℕ+) : Fintype (TransverseTorus n Θ₁ Θ₂) := by
  letI : Finite (TransverseTorus n Θ₁ Θ₂) :=
    transverseQuotientSites_finite (periodicFootprintQuotient n Θ₁ Θ₂)
  exact Fintype.ofFinite _

private noncomputable instance mixedPeierls_supportDecidableEq
    (n Θ₁ Θ₂ : ℕ+) : DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

/-! ## Mixed marked occurrence estimate

Lean statement, verbatim:

```lean
theorem hmsosConditionalLocality_mixedMarkedOccurrence_le_product
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (L M : Set (hmsosPeriodicMarkedDefectCarrier φ).Carrier)
    (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) L)
    (ρ : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) M)
    (J K : Finset (HmsosPeriodicMarkedDefect φ)) :
    (∑' F : @CollectionOccurrence
        (hmsosPeriodicMarkedDefectCarrier φ) L J,
      ∑' H : @CollectionOccurrence
        (hmsosPeriodicMarkedDefectCarrier φ) M K,
        lawPMF π F.1 * lawPMF ρ H.1) ≤
      (∏ d ∈ J, (hmsosPeriodicMarkedDefectActivityNNReal φ β d : ENNReal)) *
        ∏ d ∈ K, (hmsosPeriodicMarkedDefectActivityNNReal φ β d : ENNReal)
```

* Common complete activities on full marked defects: `φ`, `β`, and
  `hmsosPeriodicMarkedDefectActivityNNReal φ β`.
* Allowed complete and truncated carrier families: `L`, `M`, and the normalized gas laws `π`,
  `ρ`; no equality between `L` and `M` is assumed.
* Prescribed compatible marked-defect collections in the two independent copies: `J` and `K`.
* Joint occurrence probability bounded by the product of the complete activities: the conclusion.

The proof is the carrier-parametric two-copy deletion lemma, so it retains each mark and allows
the second family to be footprint-truncated.
-/
theorem hmsosConditionalLocality_mixedMarkedOccurrence_le_product
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (L M : Set (hmsosPeriodicMarkedDefectCarrier φ).Carrier)
    (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) L)
    (ρ : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) M)
    (J K : Finset (HmsosPeriodicMarkedDefect φ)) :
    (∑' F : @CollectionOccurrence
        (hmsosPeriodicMarkedDefectCarrier φ) L J,
      ∑' H : @CollectionOccurrence
        (hmsosPeriodicMarkedDefectCarrier φ) M K,
        lawPMF π F.1 * lawPMF ρ H.1) ≤
      (∏ d ∈ J, (hmsosPeriodicMarkedDefectActivityNNReal φ β d : ENNReal)) *
        ∏ d ∈ K, (hmsosPeriodicMarkedDefectActivityNNReal φ β d : ENNReal) := by
  exact coloredCollectionDeletion π ρ J K

/-- The probability mass of a union of prescribed mixed marked-collection occurrence events,
under the product law of two independent gases with the same complete activities. -/
noncomputable def hmsosConditionalLocality_mixedMarkedUnionMass
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    {β : ℝ} {L M : Set (HmsosPeriodicMarkedDefect φ)}
    (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) L)
    (ρ : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) M)
    {ι : Type*} (J K : ι → Finset (HmsosPeriodicMarkedDefect φ)) : ENNReal := by
  classical
  exact ∑' p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) L M,
    if ∃ i, gasPairContainsColoredCollections (J i) (K i) p then
      lawPMF π p.1 * lawPMF ρ p.2 else 0

/-! ## Mixed marked union bound

Lean statement, verbatim:

```lean
theorem hmsosConditionalLocality_mixedMarkedUnionBound
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂} {β : ℝ}
    {L M : Set (HmsosPeriodicMarkedDefect φ)}
    (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) L)
    (ρ : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) M)
    {ι : Type*} (J K : ι → Finset (HmsosPeriodicMarkedDefect φ)) :
    hmsosConditionalLocality_mixedMarkedUnionMass π ρ J K ≤
      ∑' i, (∏ d ∈ J i,
        (hmsosPeriodicMarkedDefectActivityNNReal φ β d : ENNReal)) *
        ∏ d ∈ K i, (hmsosPeriodicMarkedDefectActivityNNReal φ β d : ENNReal)
```

* The complete and truncated allowed families, with their exact complete activities: `L`, `M`,
  `π`, and `ρ`.
* Candidate two-copy marked collections: `J i` and `K i`.
* The probability of the union of candidate occurrence events is bounded by the sum of each
  candidate's product of complete activities: the conclusion.

The proof is the countable union bound followed by `coloredCollectionDeletion` for each pair.
-/
theorem hmsosConditionalLocality_mixedMarkedUnionBound
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂} {β : ℝ}
    {L M : Set (HmsosPeriodicMarkedDefect φ)}
    (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) L)
    (ρ : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) M)
    {ι : Type*} (J K : ι → Finset (HmsosPeriodicMarkedDefect φ)) :
    hmsosConditionalLocality_mixedMarkedUnionMass π ρ J K ≤
      ∑' i, (∏ d ∈ J i,
        (hmsosPeriodicMarkedDefectActivityNNReal φ β d : ENNReal)) *
        ∏ d ∈ K i, (hmsosPeriodicMarkedDefectActivityNNReal φ β d : ENNReal) := by
  classical
  let E : ι → Set (GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) L M) :=
    fun i => {p | gasPairContainsColoredCollections (J i) (K i) p}
  have hmass : hmsosConditionalLocality_mixedMarkedUnionMass π ρ J K =
      ∑' p : ⋃ i, E i, lawPMF π p.1.1 * lawPMF ρ p.1.2 := by
    unfold hmsosConditionalLocality_mixedMarkedUnionMass
    calc
      _ = ∑' p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) L M,
          (⋃ i, E i).indicator
            (fun p => lawPMF π p.1 * lawPMF ρ p.2) p := by
        apply tsum_congr
        intro p
        have hp : p ∈ ⋃ i, E i ↔
            ∃ i, gasPairContainsColoredCollections (J i) (K i) p := by
          simp [E]
        by_cases h : ∃ i, gasPairContainsColoredCollections (J i) (K i) p
        · simp [Set.indicator, hp, h]
        · simp [Set.indicator, hp, h]
      _ = ∑' p : ⋃ i, E i, lawPMF π p.1.1 * lawPMF ρ p.1.2 :=
        (tsum_subtype (⋃ i, E i)
          (fun p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) L M =>
            lawPMF π p.1 * lawPMF ρ p.2)).symm
  calc
    hmsosConditionalLocality_mixedMarkedUnionMass π ρ J K
        = ∑' p : ⋃ i, E i, lawPMF π p.1.1 * lawPMF ρ p.1.2 := hmass
    _ ≤ ∑' i, ∑' p : E i, lawPMF π p.1.1 * lawPMF ρ p.1.2 :=
      ENNReal.tsum_iUnion_le_tsum
        (fun p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) L M =>
          lawPMF π p.1 * lawPMF ρ p.2) E
    _ = ∑' i, gasPairColoredCollectionsEventMass π ρ (J i) (K i) := by
      apply tsum_congr
      intro i
      calc
        (∑' p : E i, lawPMF π p.1.1 * lawPMF ρ p.1.2) =
            ∑' p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) L M,
              (E i).indicator
                (fun p => lawPMF π p.1 * lawPMF ρ p.2) p := by
          exact tsum_subtype (E i)
            (fun p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) L M =>
              lawPMF π p.1 * lawPMF ρ p.2)
        _ = gasPairColoredCollectionsEventMass π ρ (J i) (K i) := by
          unfold gasPairColoredCollectionsEventMass
          apply tsum_congr
          intro p
          simp [Set.indicator, E, gasPairContainsColoredCollections]
    _ ≤ ∑' i, (∏ d ∈ J i,
        (hmsosPeriodicMarkedDefectActivityNNReal φ β d : ENNReal)) *
        ∏ d ∈ K i, (hmsosPeriodicMarkedDefectActivityNNReal φ β d : ENNReal) := by
      apply ENNReal.tsum_le_tsum
      intro i
      rw [gasPairColoredCollectionsEventMass_eq_occurrenceMass]
      exact hmsosConditionalLocality_mixedMarkedOccurrence_le_product
        φ β L M π ρ (J i) (K i)

/-- Mark choices for each member of a finite support family, retaining the full spin-change
state on each support. -/
abbrev HmsosPeriodicMarkedSupportChoices {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂))) :=
  ∀ D : {D : Finset (TransverseTorus n Θ₁ Θ₂) // D ∈ F},
    HmsosPeriodicMarkedDefectsOnSupport φ D.1

/-- The finite marked collection selected by a choice of one full mark on each support. -/
noncomputable def hmsosPeriodicMarkedSupportChoiceCollection
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    {F : Finset (Finset (TransverseTorus n Θ₁ Θ₂))}
    (I : HmsosPeriodicMarkedSupportChoices φ F) :
    Finset (HmsosPeriodicMarkedDefect φ) :=
  Finset.univ.image fun D : {D : Finset (TransverseTorus n Θ₁ Θ₂) // D ∈ F} => (I D).1

/-- Summing the product of marked activities over every assignment of full marks to a fixed
finite support family factors into the product of complete support activities. This is the
per-support identity that converts marked Peierls estimates back to the source's support count
(the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
theorem hmsosPeriodicMarkedSupportChoiceActivitySum_eq_prod
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)))
    (hFconn : ∀ D : Finset (TransverseTorus n Θ₁ Θ₂), D ∈ F →
      PeriodicSupportConnected D) :
    (∑' I : HmsosPeriodicMarkedSupportChoices φ F,
      ∏ D : {D : Finset (TransverseTorus n Θ₁ Θ₂) // D ∈ F},
        hmsosPeriodicMarkedDefectActivity φ β (I D).1) =
      ∏ D ∈ F, periodicHmsosDefectActivity φ β D := by
  classical
  let S := {D : Finset (TransverseTorus n Θ₁ Θ₂) // D ∈ F}
  let e := Fintype.equivFin S
  let α : Fin (Fintype.card S) → Type := fun i =>
    HmsosPeriodicMarkedDefectsOnSupport φ (e.symm i).1
  let choices := Equiv.piCongrLeft'
    (fun D : S => HmsosPeriodicMarkedDefectsOnSupport φ D.1) e
  calc
    _ = ∑' I : HmsosPeriodicMarkedSupportChoices φ F,
          ∏ i : Fin (Fintype.card S),
            hmsosPeriodicMarkedDefectActivity φ β (choices I i).1 := by
      apply tsum_congr
      intro I
      have hprod := Fintype.prod_equiv e.symm
        (fun i => hmsosPeriodicMarkedDefectActivity φ β (choices I i).1)
        (fun D => hmsosPeriodicMarkedDefectActivity φ β (I D).1)
        (by intro i; rfl)
      exact hprod.symm
    _ = ∑' I : (∀ i : Fin (Fintype.card S), α i),
          ∏ i : Fin (Fintype.card S),
            hmsosPeriodicMarkedDefectActivity φ β (I i).1 :=
      choices.tsum_eq (fun I =>
        ∏ i : Fin (Fintype.card S),
          hmsosPeriodicMarkedDefectActivity φ β (I i).1)
    _ = ∏ i : Fin (Fintype.card S),
          ∑' d : α i, hmsosPeriodicMarkedDefectActivity φ β d.1 :=
      ennreal_tsum_finPi_prod (Fintype.card S) α
        (fun i d => hmsosPeriodicMarkedDefectActivity φ β d.1)
    _ = ∏ D : S, periodicHmsosDefectActivity φ β D.1 := by
      have h := Fintype.prod_equiv e.symm
        (fun i => ∑' d : α i,
          hmsosPeriodicMarkedDefectActivity φ β d.1)
        (fun D : S => ∑' d : HmsosPeriodicMarkedDefectsOnSupport φ D.1,
          hmsosPeriodicMarkedDefectActivity φ β d.1)
        (by intro i; rfl)
      rw [h]
      apply Finset.prod_congr rfl
      intro D hD
      exact hmsosPeriodicMarkedDefectActivity_sum_eq_supportActivity β φ D.1
        (hFconn D.1 D.2)
    _ = ∏ D ∈ F, periodicHmsosDefectActivity φ β D := by
      exact Finset.prod_coe_sort F (periodicHmsosDefectActivity φ β)

/-- A support family occurs when each support has some present full mark. -/
def hmsosPeriodicMarkedSupportFamilyOccurs {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)))
    (D : Finset (HmsosPeriodicMarkedDefect φ)) : Prop :=
  ∀ S ∈ F, ∃ d ∈ D, d.support = S

/-- The support assignment event under independent complete and truncated marked laws. -/
noncomputable def hmsosPeriodicMarkedSupportAssignmentMass
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂} {β : ℝ}
    {L M : Set (HmsosPeriodicMarkedDefect φ)}
    (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) L)
    (ρ : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) M)
    (F G : Finset (Finset (TransverseTorus n Θ₁ Θ₂))) : ENNReal := by
  classical
  exact ∑' p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) L M,
    if hmsosPeriodicMarkedSupportFamilyOccurs F p.1.val.val ∧
        hmsosPeriodicMarkedSupportFamilyOccurs G p.2.val.val then
      lawPMF π p.1 * lawPMF ρ p.2 else 0

/-- The activity product of the marked collection selected on each support is the product over
that collection's exact HMSOS activities. -/
private theorem hmsosPeriodicMarkedSupportChoiceCollection_activityProduct
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)))
    (I : HmsosPeriodicMarkedSupportChoices φ F) :
    (∏ d ∈ hmsosPeriodicMarkedSupportChoiceCollection I,
      (hmsosPeriodicMarkedDefectActivityNNReal φ β d : ENNReal)) =
      ∏ D : {D : Finset (TransverseTorus n Θ₁ Θ₂) // D ∈ F},
        hmsosPeriodicMarkedDefectActivity φ β (I D).1 := by
  classical
  let f : {D : Finset (TransverseTorus n Θ₁ Θ₂) // D ∈ F} →
      HmsosPeriodicMarkedDefect φ := fun D => (I D).1
  have hf : Function.Injective f := by
    intro D E h
    apply Subtype.ext
    have hs := congrArg
      (fun d : HmsosPeriodicMarkedDefect φ => d.support) h
    exact (I D).2.symm.trans (hs.trans (I E).2)
  unfold hmsosPeriodicMarkedSupportChoiceCollection
  rw [Finset.prod_image (f := fun d =>
    (hmsosPeriodicMarkedDefectActivityNNReal φ β d : ENNReal))
    (g := f) hf.injOn]
  apply Finset.prod_congr rfl
  intro D hD
  exact hmsosPeriodicMarkedDefectActivityNNReal_coe φ β (I D).1

/-- The support occurrence event is bounded by the union of all full-mark assignments. Summing
the marked Peierls estimate over those assignments and using the per-support mark identity gives
the exact mixed-law support product. This is the probability bridge for complete ⊗ truncated
copies (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
theorem hmsosConditionalLocality_mixedSupportAssignment_le_activityProduct
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    {L M : Set (HmsosPeriodicMarkedDefect φ)}
    (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) L)
    (ρ : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) M)
    (F G : Finset (Finset (TransverseTorus n Θ₁ Θ₂)))
    (hFconn : ∀ D ∈ F, PeriodicSupportConnected D)
    (hGconn : ∀ D ∈ G, PeriodicSupportConnected D) :
    hmsosPeriodicMarkedSupportAssignmentMass π ρ F G ≤
      (∏ D ∈ F, periodicHmsosDefectActivity φ β D) *
        ∏ D ∈ G, periodicHmsosDefectActivity φ β D := by
  classical
  let S := HmsosPeriodicMarkedSupportChoices φ F
  let T := HmsosPeriodicMarkedSupportChoices φ G
  let I : S × T → Finset (HmsosPeriodicMarkedDefect φ) :=
    fun p => hmsosPeriodicMarkedSupportChoiceCollection p.1
  let J : S × T → Finset (HmsosPeriodicMarkedDefect φ) :=
    fun p => hmsosPeriodicMarkedSupportChoiceCollection p.2
  have hcover (p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) L M)
      (hp : hmsosPeriodicMarkedSupportFamilyOccurs F p.1.val.val ∧
        hmsosPeriodicMarkedSupportFamilyOccurs G p.2.val.val) :
      ∃ i : S × T, gasPairContainsColoredCollections (I i) (J i) p := by
    have hfirst (D : {D : Finset (TransverseTorus n Θ₁ Θ₂) // D ∈ F}) :
        ∃ d : HmsosPeriodicMarkedDefect φ,
          d ∈ p.1.val.val ∧ d.support = D.1 := by
      exact hp.1 D.1 D.2
    have hsecond (D : {D : Finset (TransverseTorus n Θ₁ Θ₂) // D ∈ G}) :
        ∃ d : HmsosPeriodicMarkedDefect φ,
          d ∈ p.2.val.val ∧ d.support = D.1 := by
      exact hp.2 D.1 D.2
    let f : (D : {D : Finset (TransverseTorus n Θ₁ Θ₂) // D ∈ F}) →
        HmsosPeriodicMarkedDefectsOnSupport φ D.1 := fun D =>
      ⟨Classical.choose (hfirst D), (Classical.choose_spec (hfirst D)).2⟩
    let g : (D : {D : Finset (TransverseTorus n Θ₁ Θ₂) // D ∈ G}) →
        HmsosPeriodicMarkedDefectsOnSupport φ D.1 := fun D =>
      ⟨Classical.choose (hsecond D), (Classical.choose_spec (hsecond D)).2⟩
    have hfmem (D : {D : Finset (TransverseTorus n Θ₁ Θ₂) // D ∈ F}) :
        (f D).1 ∈ p.1.val.val := (Classical.choose_spec (hfirst D)).1
    have hgmem (D : {D : Finset (TransverseTorus n Θ₁ Θ₂) // D ∈ G}) :
        (g D).1 ∈ p.2.val.val := (Classical.choose_spec (hsecond D)).1
    refine ⟨(f, g), ?_⟩
    constructor
    · intro d hd
      obtain ⟨D, -, hD⟩ := Finset.mem_image.mp hd
      rw [← hD]
      exact hfmem D
    · intro d hd
      obtain ⟨D, -, hD⟩ := Finset.mem_image.mp hd
      rw [← hD]
      exact hgmem D
  let J' : S × T → Finset (HmsosPeriodicMarkedDefect φ) := I
  have hcover' (p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) L M)
      (hp : hmsosPeriodicMarkedSupportFamilyOccurs F p.1.val.val ∧
        hmsosPeriodicMarkedSupportFamilyOccurs G p.2.val.val) :
      ∃ i : S × T, gasPairContainsColoredCollections (J' i) (J i) p := hcover p hp
  have hmass_le_union :
      hmsosPeriodicMarkedSupportAssignmentMass π ρ F G ≤
        hmsosConditionalLocality_mixedMarkedUnionMass π ρ J' J := by
    unfold hmsosPeriodicMarkedSupportAssignmentMass
      hmsosConditionalLocality_mixedMarkedUnionMass
    apply ENNReal.tsum_le_tsum
    intro p
    by_cases hp : hmsosPeriodicMarkedSupportFamilyOccurs F p.1.val.val ∧
        hmsosPeriodicMarkedSupportFamilyOccurs G p.2.val.val
    · have hcov := hcover' p hp
      simp [hcov, hp]
    · simp [hp]
  have hunion := hmsosConditionalLocality_mixedMarkedUnionBound π ρ J' J
  have hactivitySum (U : Finset (Finset (TransverseTorus n Θ₁ Θ₂)))
      (hUconn : ∀ D ∈ U, PeriodicSupportConnected D) :
      (∑' I : HmsosPeriodicMarkedSupportChoices φ U,
        ∏ d ∈ hmsosPeriodicMarkedSupportChoiceCollection I,
          (hmsosPeriodicMarkedDefectActivityNNReal φ β d : ENNReal)) =
        ∏ D ∈ U, periodicHmsosDefectActivity φ β D := by
    rw [← hmsosPeriodicMarkedSupportChoiceActivitySum_eq_prod β φ U hUconn]
    apply tsum_congr
    intro I
    exact hmsosPeriodicMarkedSupportChoiceCollection_activityProduct β φ U I
  have hsum :
      (∑' i : S × T,
        (∏ d ∈ J' i,
          (hmsosPeriodicMarkedDefectActivityNNReal φ β d : ENNReal)) *
        ∏ d ∈ J i,
          (hmsosPeriodicMarkedDefectActivityNNReal φ β d : ENNReal)) =
        (∏ D ∈ F, periodicHmsosDefectActivity φ β D) *
          ∏ D ∈ G, periodicHmsosDefectActivity φ β D := by
    change (∑' i : S × T,
        (∏ d ∈ hmsosPeriodicMarkedSupportChoiceCollection i.1,
          (hmsosPeriodicMarkedDefectActivityNNReal φ β d : ENNReal)) *
        ∏ d ∈ hmsosPeriodicMarkedSupportChoiceCollection i.2,
          (hmsosPeriodicMarkedDefectActivityNNReal φ β d : ENNReal)) = _
    rw [ENNReal.tsum_prod']
    calc
      _ = (∑' i : S,
            ∏ d ∈ hmsosPeriodicMarkedSupportChoiceCollection i,
              (hmsosPeriodicMarkedDefectActivityNNReal φ β d : ENNReal)) *
          ∑' j : T,
            ∏ d ∈ hmsosPeriodicMarkedSupportChoiceCollection j,
              (hmsosPeriodicMarkedDefectActivityNNReal φ β d : ENNReal) := by
        calc
          _ = ∑' i : S, (∏ d ∈ hmsosPeriodicMarkedSupportChoiceCollection i,
                (hmsosPeriodicMarkedDefectActivityNNReal φ β d : ENNReal)) *
              ∑' j : T, ∏ d ∈ hmsosPeriodicMarkedSupportChoiceCollection j,
                (hmsosPeriodicMarkedDefectActivityNNReal φ β d : ENNReal) := by
              apply tsum_congr
              intro i
              change (∑' j : T,
                  (∏ d ∈ hmsosPeriodicMarkedSupportChoiceCollection i,
                    (hmsosPeriodicMarkedDefectActivityNNReal φ β d : ENNReal)) *
                  ∏ d ∈ hmsosPeriodicMarkedSupportChoiceCollection j,
                    (hmsosPeriodicMarkedDefectActivityNNReal φ β d : ENNReal)) = _
              exact @ENNReal.tsum_mul_left T _ _
          _ = _ := ENNReal.tsum_mul_right
      _ = (∏ D ∈ F, periodicHmsosDefectActivity φ β D) *
          ∏ D ∈ G, periodicHmsosDefectActivity φ β D := by
        rw [hactivitySum F hFconn, hactivitySum G hGconn]
  exact hmass_le_union.trans (hunion.trans_eq hsum)

end
end TiltedIsing.Impl.Hmsos

end
