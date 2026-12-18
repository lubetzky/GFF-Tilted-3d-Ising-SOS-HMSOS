-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryOldCover
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryNormalizedGas
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryExcess
import TiltedIsing.Impl.Interface.InterfacePerturbedCylOldFootprints
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryProjectionClosure
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryRestrictionExcess

/-! # Old-footprint incidence budgets of the actual auxiliary gas blocks -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Interface.MarkedGas
open scoped Classical
noncomputable section

/-- Every history object in the actual normalized marked gas has a cover
of its old footprint by original-owner incidences. The count is bounded by
(38E) for its own activity parameter (E), and the total length by 75
times its full footprint size (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryNormalizedBlock_oldIncidenceBudget {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (s : U.family.Sector) (t : ℝ)
    (B : AuxiliaryNormalizedBlock (U.sectorEquiv s)) :
    let X := B.val
    let P := auxiliaryPeriodMap (U.sectorEquiv s)
    let H := X.history.lower
    let F := X.history.verticalDefects
    ∃ I : Finset (Σ d : AuxiliaryOldOwner X, AuxiliaryOldOwnerSlot X d),
      ∃ W : Finset (CylOrientedFace P),
        let p := fun (a : Σ d : AuxiliaryOldOwner X, AuxiliaryOldOwnerSlot X d) q =>
          q ∈ auxiliaryOldOwnerFaces X a.1 ∧ auxiliaryOldOwnerSlot X a.1 q = a.2
        (W : Set _) = (⋃ A : AuxiliaryHistoryBaseComponent X,
          cylOrientedFace P '' (cylInterfaceBaseFootprintComponents H F A).1) ∧
        W = I.biUnion (fun a => W.filter (p a)) ∧
        (I.card : ℝ) ≤ 38 * X.history.excess ∧
        (∑ a ∈ I, (W.filter (p a)).card) ≤
          75 * ((auxiliaryNormalizedGasData U s t).foot (Sum.inl B)).card ∧
        (∀ d : AuxiliaryOldOwner X, ∀ q ∈ auxiliaryOldOwnerFaces X d,
          ⟨d, auxiliaryOldOwnerSlot X d q⟩ ∈ I) := by
  intro X P H F
  obtain ⟨I, W, hW, hcover, hI, hlen, hs⟩ := auxiliaryHistory_blockOldIncidences_length X Finset.univ
  simp only [Finset.mem_univ, Set.iUnion_true] at hW
  have hE := auxiliaryHistory_excess_eq_expandedComponents X
  rw [B.property, Finset.sum_singleton] at hE
  rw [← hE] at hI
  refine ⟨I, W, hW, hcover, hI, hlen.trans (Nat.mul_le_mul_left 75 ?_), fun d => hs d (Finset.mem_univ _)⟩
  let S := U.sectorEquiv s
  let f := fun q : CylOrientedFace P =>
    (U.auxiliaryPlaquetteEquiv s).symm (auxiliaryBondOrbitEquiv S q.1)
  have hWref (q : CylOrientedFace P) (hq : q ∈ W) :
      q ∈ cylOrientedFace P '' orientedReferenceFaces (auxiliaryReference S) := by
    rw [← Finset.mem_coe, hW] at hq
    obtain ⟨A, r, hr, rfl⟩ := Set.mem_iUnion.mp hq
    exact ⟨r, cylInterfaceBaseFootprintComponents_subset H F A hr, rfl⟩
  have htag (q : CylOrientedFace P) (hq : q ∈ W) : q.2 = true := by
    obtain ⟨r, hr, rfl⟩ := hWref q hq
    exact (orientedReferenceFace_positive_of_monotone _ (auxiliaryReference_isMonotone S) r hr).1
  have hInj : Set.InjOn f (W : Set _) := by
    intro q hq r hr he
    have hp : q.1 = r.1 :=
      (auxiliaryBondOrbitEquiv S).injective ((U.auxiliaryPlaquetteEquiv s).symm.injective he)
    exact Prod.ext hp ((htag q hq).trans (htag r hr).symm)
  have hsub : W.image f ⊆ auxiliaryNormalizedBlockFootprint U s B := by
    rintro q hq
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    have hr' : r ∈ ⋃ A : AuxiliaryHistoryBaseComponent X,
        cylOrientedFace P '' (cylInterfaceBaseFootprintComponents H F A).1 := by
      rw [← hW]
      exact hr
    obtain ⟨A, hA⟩ := Set.mem_iUnion.mp hr'
    apply Finset.mem_image.mpr
    exact ⟨r, Finset.mem_biUnion.mpr
      ⟨A, Finset.mem_univ _, auxiliaryHistoryExpandedFootprint_contains_old X A hA⟩, rfl⟩
  exact (Finset.card_image_of_injOn hInj).symm.le.trans (Finset.card_le_card hsub)

/-- The old incidences and the extra singleton faces cover the history
footprint of an actual auxiliary gas block. The two counts are paid by
(38E) and (3E), with the length of the old incidences controlled by
the block's full footprint size (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryNormalizedBlock_incidenceAndAdditionBudget {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (s : U.family.Sector) (t : ℝ)
    (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
    (B : AuxiliaryNormalizedBlock (U.sectorEquiv s)) :
    let X := B.val
    let P := auxiliaryPeriodMap (U.sectorEquiv s)
    let H := X.history.lower
    let F := X.history.verticalDefects
    ∃ I : Finset (Σ d : AuxiliaryOldOwner X, AuxiliaryOldOwnerSlot X d),
      ∃ W : Finset (CylOrientedFace P),
        let p := fun (a : Σ d : AuxiliaryOldOwner X, AuxiliaryOldOwnerSlot X d) q =>
          q ∈ auxiliaryOldOwnerFaces X a.1 ∧ auxiliaryOldOwnerSlot X a.1 q = a.2
        (W : Set _) = (⋃ A : AuxiliaryHistoryBaseComponent X,
          cylOrientedFace P '' (cylInterfaceBaseFootprintComponents H F A).1) ∧
        W = I.biUnion (fun a => W.filter (p a)) ∧
        (I.card : ℝ) ≤ 38 * X.history.excess ∧
        (∑ a ∈ I, (W.filter (p a)).card) ≤
          75 * ((auxiliaryNormalizedGasData U s t).foot (Sum.inl B)).card ∧
        W ⊆ auxiliaryHistoryExpandedFaces X ∧
        (((auxiliaryHistoryExpandedFaces X) \ W).card : ℝ) ≤ 3 * X.history.excess ∧
        ((((auxiliaryNormalizedGasData U s t).foot (Sum.inl B)) \
          auxiliaryWindowContactFaces U s W).card : ℝ) ≤ 3 * X.history.excess ∧
        (∀ d : AuxiliaryOldOwner X, ∀ q ∈ auxiliaryOldOwnerFaces X d,
          ⟨d, auxiliaryOldOwnerSlot X d q⟩ ∈ I) := by
  intro X P H F
  obtain ⟨I, W, hW, hcover, hI, hlen, hs⟩ := auxiliaryNormalizedBlock_oldIncidenceBudget U s t B
  have hexpand : W ⊆ auxiliaryHistoryExpandedFaces X := by
    intro q hq
    rw [← Finset.mem_coe, hW] at hq
    obtain ⟨A, hA⟩ := Set.mem_iUnion.mp hq
    exact Finset.mem_biUnion.mpr
      ⟨A, Finset.mem_univ _, auxiliaryHistoryExpandedFootprint_contains_old X A hA⟩
  have hcard : (((auxiliaryHistoryExpandedFaces X) \ W).card : ℝ) ≤ 3 * X.history.excess := by
    let added (A : AuxiliaryHistoryBaseComponent X) :=
      (auxiliaryHistoryExpandedFootprint X A).filter fun q =>
        q ∉ cylOrientedFace P '' (cylInterfaceBaseFootprintComponents H F A).1
    have hsub : auxiliaryHistoryExpandedFaces X \ W ⊆ Finset.univ.biUnion added := by
      intro q hq
      obtain ⟨he, hw⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨A, hA, hqA⟩ := Finset.mem_biUnion.mp he
      apply Finset.mem_biUnion.mpr
      refine ⟨A, hA, Finset.mem_filter.mpr ⟨hqA, ?_⟩⟩
      intro h
      apply hw
      rw [← Finset.mem_coe, hW]
      exact Set.mem_iUnion.mpr ⟨A, h⟩
    have hadd (A : AuxiliaryHistoryBaseComponent X) :
        ((added A).card : ℝ) ≤ 3 * (cylInterfaceBaseFootprintComponents H F A).2 := by
      have hc := auxiliaryHistory_isolatedClosureBound X hS A
      rw [auxiliaryHistory_isolatedExcess_eq X hS A] at hc
      have he : ((added A : Finset _) : Set _) = (auxiliaryHistoryExpandedFootprint X A : Set _) \
          (cylOrientedFace P '' (cylInterfaceBaseFootprintComponents H F A).1) := by
        ext q
        exact Finset.mem_filter
      rwa [← he, Set.ncard_coe_finset] at hc
    have hE := auxiliaryHistory_excess_eq_expandedComponents X
    rw [B.property, Finset.sum_singleton] at hE
    calc
      _ ≤ ((Finset.univ.biUnion added).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ A, ((added A).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ A, 3 * (cylInterfaceBaseFootprintComponents H F A).2 :=
        Finset.sum_le_sum fun A _ => hadd A
      _ = 3 * X.history.excess := by rw [← Finset.mul_sum, hE]

  refine ⟨I, W, hW, hcover, hI, hlen, hexpand, hcard, ?_, hs⟩
  let f : CylOrientedFace P → U.family.Plaquette (some s) :=
    fun q => (U.auxiliaryPlaquetteEquiv s).symm (auxiliaryBondOrbitEquiv (U.sectorEquiv s) q.1)
  have hsub : (auxiliaryHistoryExpandedFaces X).image f \ W.image f ⊆
      (auxiliaryHistoryExpandedFaces X \ W).image f := by
    intro q hq
    obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h₁
    exact Finset.mem_image_of_mem f (Finset.mem_sdiff.mpr
      ⟨hr, fun hw => h₂ (Finset.mem_image_of_mem f hw)⟩)
  have hc : ((Finset.card ((auxiliaryHistoryExpandedFaces X).image f \ W.image f) : ℕ) : ℝ) ≤
      ((auxiliaryHistoryExpandedFaces X \ W).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  exact hc.trans hcard

/-- Removing every old incidence shorter than `L` leaves a remainder
paid by (38LE+3E) in the actual block. The remaining incidence family is
still indexed by the original owners (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryNormalizedBlock_shortIncidenceRemainder {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (s : U.family.Sector)
    (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
    (B : AuxiliaryNormalizedBlock (U.sectorEquiv s)) (L : ℕ) :
    let X := B.val
    let P := auxiliaryPeriodMap (U.sectorEquiv s)
    let H := X.history.lower
    let F := X.history.verticalDefects
    ∃ I : Finset (Σ d : AuxiliaryOldOwner X, AuxiliaryOldOwnerSlot X d),
      ∃ W : Finset (CylOrientedFace P),
        let slice := fun a : Σ d : AuxiliaryOldOwner X, AuxiliaryOldOwnerSlot X d =>
          W.filter (fun q => q ∈ auxiliaryOldOwnerFaces X a.1 ∧ auxiliaryOldOwnerSlot X a.1 q = a.2)
        let long := (I.filter fun a => L ≤ (slice a).card).biUnion slice
        (W : Set _) = (⋃ A : AuxiliaryHistoryBaseComponent X,
          cylOrientedFace P '' (cylInterfaceBaseFootprintComponents H F A).1) ∧
        W = I.biUnion slice ∧
        (I.card : ℝ) ≤ 38 * X.history.excess ∧
        (∑ a ∈ I, (slice a).card) ≤ 75 * (auxiliaryNormalizedBlockFootprint U s B).card ∧
        auxiliaryWindowContactFaces U s long ⊆ auxiliaryNormalizedBlockFootprint U s B ∧
        (((auxiliaryNormalizedBlockFootprint U s B) \
            auxiliaryWindowContactFaces U s long).card : ℝ) ≤
          (38 * (L : ℝ) + 3) * X.history.excess ∧
        (∀ d : AuxiliaryOldOwner X, ∀ q ∈ auxiliaryOldOwnerFaces X d,
          ⟨d, auxiliaryOldOwnerSlot X d q⟩ ∈ I) := by
  intro X P H F
  obtain ⟨I, W, hW, hcover, hI, hlen, hsub, _, hcontact, hs⟩ :=
    auxiliaryNormalizedBlock_incidenceAndAdditionBudget U s 0 hS B
  let slice := fun a : Σ d : AuxiliaryOldOwner X, AuxiliaryOldOwnerSlot X d =>
    W.filter (fun q => q ∈ auxiliaryOldOwnerFaces X a.1 ∧ auxiliaryOldOwnerSlot X a.1 q = a.2)
  let long := (I.filter fun a => L ≤ (slice a).card).biUnion slice
  let short := I.filter fun a => (slice a).card < L
  have hlong : long ⊆ W := by
    intro q hq
    obtain ⟨_, _, ha⟩ := Finset.mem_biUnion.mp hq
    exact (Finset.mem_filter.mp ha).1
  refine ⟨I, W, hW, hcover, hI, hlen, Finset.image_subset_image (hlong.trans hsub), ?_, hs⟩
  have hs : W \ long ⊆ short.biUnion slice := by
    intro q hq
    obtain ⟨hqW, hqL⟩ := Finset.mem_sdiff.mp hq
    rw [hcover] at hqW
    obtain ⟨a, ha, hqa⟩ := Finset.mem_biUnion.mp hqW
    have hsmall : (slice a).card < L := lt_of_not_ge fun h =>
      hqL (Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, h⟩, hqa⟩)
    exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hsmall⟩, hqa⟩
  have hshort : (W \ long).card ≤ L * I.card := by
    calc
      _ ≤ (short.biUnion slice).card := Finset.card_le_card hs
      _ ≤ ∑ a ∈ short, (slice a).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ short, L :=
        Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp ha).2.le
      _ = L * short.card := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)
  let win := auxiliaryWindowContactFaces U s
  have hsmall : (win W \ win long).card ≤ (W \ long).card := by
    let f : CylOrientedFace P → U.family.Plaquette (some s) :=
      fun q => (U.auxiliaryPlaquetteEquiv s).symm (auxiliaryBondOrbitEquiv (U.sectorEquiv s) q.1)
    refine (Finset.card_le_card (t := (W \ long).image f) ?_).trans Finset.card_image_le
    intro q hq
    obtain ⟨hqW, hqL⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hqW
    exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr
      ⟨hr, fun h => hqL (Finset.mem_image_of_mem _ h)⟩)
  let F₀ := auxiliaryNormalizedBlockFootprint U s B
  have hcov : F₀ \ win long ⊆ (F₀ \ win W) ∪ (win W \ win long) := by
    intro q hq
    obtain ⟨hqF, hqL⟩ := Finset.mem_sdiff.mp hq
    by_cases hqW : q ∈ win W
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hqW, hqL⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hqF, hqW⟩)
  have hc : ((F₀ \ win long).card : ℝ) ≤ ((F₀ \ win W).card : ℝ) + (W \ long).card := by
    exact_mod_cast ((Finset.card_le_card hcov).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add_left hsmall _)
  have hshortReal : ((W \ long).card : ℝ) ≤ (L : ℝ) * I.card := by exact_mod_cast hshort
  have hr := (hshortReal.trans (mul_le_mul_of_nonneg_left hI (Nat.cast_nonneg (α := ℝ) L)))
  change ((F₀ \ win W).card : ℝ) ≤ 3 * X.history.excess at hcontact
  change ((F₀ \ win long).card : ℝ) ≤ _
  nlinarith

end
end TiltedIsing.Impl.Interface
