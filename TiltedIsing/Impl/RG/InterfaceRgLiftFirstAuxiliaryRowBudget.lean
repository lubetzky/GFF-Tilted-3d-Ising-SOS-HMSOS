-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryRowCover
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryOldCover
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryExcess

/-! # Cardinality and total length of the revised directional slots -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem liftFirstFaces_subset_periodicCollar
    {Λ : Type} [AddCommGroup Λ] (P : Λ →+ Cube) (i : Fin 3) (σ : Cube → Bool)
    (D : Set (CylAxisSquareTorus P i)) :
    cylLiftFirstFaces P i σ D ⊆ axisReferenceFootprint i σ (nbhd2 (cylAxisSupportLift P i D)) := by
  intro q hq
  obtain ⟨a, _, hf⟩ := Set.mem_iUnion₂.mp hq
  have hs : nbhd2 (cylLiftedSupportComponent P i D a) ⊆ nbhd2 (cylAxisSupportLift P i D) :=
    nbhd2_mono_of_subset fun _ hx => hx.1
  exact ⟨hf.1, hs hf.2.1, hs hf.2.2⟩

private theorem retainedOwnerFaces_subset_old {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (d : AuxiliaryLiftFirstRawOwner X) :
    auxiliaryLiftFirstRetainedOwnerFaces X d ⊆ auxiliaryOldOwnerFaces X d := by
  let G := auxiliaryPeriodMap S
  let φ := auxiliaryReference S
  let H := X.history.lower
  let F := X.history.verticalDefects
  rcases d with (a | a) | a
  · change (cylOrientedFace G '' cylLiftFirstHistoryOuterFootprint H a) ∩
      (cylOrientedFace G '' orientedReferenceFaces φ) ⊆
      cylOrientedFace G '' cylHistoryOuterFootprint H a
    exact Set.inter_subset_left.trans (Set.image_mono (liftFirstFaces_subset_periodicCollar G 0 φ _))
  · change (cylOrientedFace G '' cylLiftFirstHistoryInnerFootprint H a) ∩
      (cylOrientedFace G '' orientedReferenceFaces φ) ⊆
      cylOrientedFace G '' (cylHistoryInnerFootprint H a ∩ orientedReferenceFaces φ)
    rw [liftFirst_cylFace_image_inter_reference (auxiliaryReference_periodic S)]
    exact Set.image_mono (fun _ h => ⟨liftFirstFaces_subset_periodicCollar G 1 H.intermediate _ h.1, h.2⟩)
  · change (cylOrientedFace G '' cylLiftFirstInterfaceBaseAssignedFootprint H F (.inr a)) ∩
      (cylOrientedFace G '' orientedReferenceFaces φ) ⊆
      cylOrientedFace G '' cylInterfaceBaseAssignedFootprint H F (.inr a)
    exact Set.inter_subset_left.trans (Set.image_mono (liftFirstFaces_subset_periodicCollar G 2 φ _))

/-- A finite collection of slots covers every occupied revised slot. Its number is at most `38E`, and its total length
is at most 75 times the size of the full revised expanded window. -/
theorem auxiliaryLiftFirst_retainedSlots_budget {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) :
    let W := auxiliaryLiftFirstExpandedFaces X
    let Index := Σ d : AuxiliaryLiftFirstRawOwner X, AuxiliaryOldOwnerSlot X d
    ∃ I : Finset Index,
      (I.card : ℝ) ≤ 38 * X.history.excess ∧
      (∀ d : AuxiliaryLiftFirstRawOwner X, ∀ q ∈ auxiliaryLiftFirstRetainedOwnerFaces X d,
        (⟨d, auxiliaryOldOwnerSlot X d q⟩ : Index) ∈ I) ∧
      (∑ i ∈ I, (auxiliaryLiftFirstRetainedSlot X i.1 i.2).ncard) ≤ 75 * W.card := by
  intro W Index
  let e (B : AuxiliaryHistoryBaseComponent X) :=
    (cylInterfaceBaseFootprintComponents X.history.lower X.history.verticalDefects B).2
  let F := auxiliaryHistoryExpandedComponents X
  have hp := auxiliaryHistoryExpandedComponents_isOverlapPartition X
  have hd : (↑F : Set (Finset (AuxiliaryHistoryBaseComponent X))).PairwiseDisjoint id := by
    intro K hK K' hK' hne
    apply Finset.disjoint_left.mpr
    intro B hB hB'
    exact (hp.2.2 hK hK' hne B hB B hB').1 rfl
  have hE := auxiliaryHistory_excess_eq_expandedComponents X
  change X.history.excess = ∑ K ∈ F, ∑ j ∈ id K, e j at hE
  rw [← Finset.sum_biUnion hd, hp.1] at hE
  obtain ⟨I, hI, _, cover⟩ :=
    auxiliaryHistory_blockOldIncidences X (Finset.univ : Finset (AuxiliaryHistoryBaseComponent X))
  refine ⟨I, (by rwa [hE]), fun d q hq => cover d (Finset.mem_univ _) q
    (retainedOwnerFaces_subset_old X d hq), ?_⟩
  let p (i : Index) (q : CylOrientedFace (auxiliaryPeriodMap S)) :=
    q ∈ auxiliaryLiftFirstRetainedSlot X i.1 i.2
  have hslice (i : Index) : (auxiliaryLiftFirstRetainedSlot X i.1 i.2).ncard =
      (W.filter (p i)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext q
    exact ⟨fun hq => Finset.mem_filter.mpr
        ⟨auxiliaryLiftFirst_retainedOwnerFaces_subset_expanded X i.1 hq.1, hq⟩,
      fun hq => (Finset.mem_filter.mp hq).2⟩
  have hmax (q : CylOrientedFace (auxiliaryPeriodMap S)) :
      (I.filter (fun i => p i q)).card ≤ 75 := by
    refine (Finset.card_le_card ?_).trans (auxiliaryHistory_oldIncidences_multiplicity_le X I q)
    intro i hi
    obtain ⟨hmem, hq⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hmem, retainedOwnerFaces_subset_old X i.1 hq.1, hq.2⟩
  simp_rw [hslice]
  calc
    (∑ i ∈ I, (W.filter (p i)).card) = ∑ q ∈ W, (I.filter (fun i => p i q)).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm (s := I) (t := W)]
      exact Finset.sum_congr rfl fun q _ =>
        (Finset.sum_filter (s := (I : Finset Index)) (fun i : Index => p i q)
          (fun _ : Index => (1 : ℕ))).symm
    _ ≤ ∑ _ ∈ W, 75 := Finset.sum_le_sum fun q _ => hmax q
    _ = _ := by simp [Nat.mul_comm]

/-- Removing all complete slots of length at least `L` leaves at most
`38LE` retained owner face orbits, even if one face has several owners. -/
theorem auxiliaryLiftFirst_retained_shortRemainder {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (L : ℕ) :
    let retained := {q | ∃ d, q ∈ auxiliaryLiftFirstRetainedOwnerFaces X d}
    let covered := {q | ∃ d j, L ≤ (auxiliaryLiftFirstRetainedSlot X d j).ncard ∧
      q ∈ auxiliaryLiftFirstRetainedSlot X d j}
    (((retained \ covered).ncard : ℕ) : ℝ) ≤ 38 * (L : ℝ) * X.history.excess := by
  intro retained covered
  obtain ⟨I, hI, hc, _⟩ := auxiliaryLiftFirst_retainedSlots_budget X
  let W := auxiliaryLiftFirstExpandedFaces X
  let slice (i : Σ d : AuxiliaryLiftFirstRawOwner X, AuxiliaryOldOwnerSlot X d) :=
    W.filter (· ∈ auxiliaryLiftFirstRetainedSlot X i.1 i.2)
  have hslice (i : Σ d : AuxiliaryLiftFirstRawOwner X, AuxiliaryOldOwnerSlot X d) :
      (slice i : Set _) = auxiliaryLiftFirstRetainedSlot X i.1 i.2 := by
    ext q
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨And.right, fun hq =>
      ⟨auxiliaryLiftFirst_retainedOwnerFaces_subset_expanded X i.1 hq.1, hq⟩⟩
  let short := I.filter fun i => (slice i).card < L
  have sub : retained \ covered ⊆ (short.biUnion slice : Set _) := by
    rintro q ⟨⟨d, hq⟩, hn⟩
    let i : Σ d : AuxiliaryLiftFirstRawOwner X, AuxiliaryOldOwnerSlot X d :=
      ⟨d, auxiliaryOldOwnerSlot X d q⟩
    have hslot : q ∈ auxiliaryLiftFirstRetainedSlot X i.1 i.2 := ⟨hq, rfl⟩
    have hs : (slice i).card < L := by
      apply lt_of_not_ge
      intro ht
      have eq := congrArg Set.ncard (hslice i)
      rw [Set.ncard_coe_finset] at eq
      exact hn ⟨i.1, i.2, eq ▸ ht, hslot⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_filter.mpr ⟨hc d q hq, hs⟩, ?_⟩
    rwa [← Finset.mem_coe, hslice]
  have hs : (short.biUnion slice).card ≤ L * I.card := by
    calc
      _ ≤ ∑ i ∈ short, (slice i).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ short, L := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
      _ = L * short.card := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)
  have hcard := Set.ncard_le_ncard sub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hcard
  have hs' : (((retained \ covered).ncard : ℕ) : ℝ) ≤ (L : ℝ) * I.card := by
    exact_mod_cast hcard.trans hs
  exact hs'.trans (by
    simpa only [mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_left hI (Nat.cast_nonneg L))

end
end TiltedIsing.Impl.RG
