-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorRetainedRows

import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockMass

/-! # The retained row family of a complete auxiliary gas term -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "G" => auxiliaryNormalizedGasData U s 0
local notation "Ref" => interfacePerturbedContactFaces U s (auxiliaryReference S₀)
local notation "Contact" => U.family.Plaquette (some s)

private theorem auxiliaryWindowContactFaces_biUnion {ι : Type*} (I : Finset ι)
    (V : ι → Finset (CylOrientedFace (auxiliaryPeriodMap S₀))) :
    (auxiliaryWindowContactFaces U s (I.biUnion V) : Set Contact) =
      ⋃ i ∈ I, (auxiliaryWindowContactFaces U s (V i) : Set Contact) := by
  unfold auxiliaryWindowContactFaces
  rw [Finset.coe_image, Finset.coe_biUnion, Set.image_iUnion]
  simp only [Set.image_iUnion, Finset.coe_image, Finset.mem_coe]

/-- A lifted row enumerates a complete slot of an original owner in a
history block of this marked configuration. -/
def AuxiliaryGasOriginalIncidenceRow (g : (G).Config) (J : StraightRow) : Prop :=
  ∃ (B : (G).Comp) (d : AuxiliaryOldOwner B.val) (j : AuxiliaryOldOwnerSlot B.val d)
    (f : Fin J.length ↪ ↥Ref),
    Sum.inl B ∈ g.support ∧
    auxiliaryOldIncidenceContact U s '' {q ∈ auxiliaryOldOwnerFaces B.val d |
      auxiliaryOldOwnerSlot B.val d q = j} = Set.range (fun k => (f k).val) ∧
    ∀ k, auxiliaryContactReferenceTile U s (f k) =
      projectPeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂ (J.tile k.val)

/-- A retained row family represents every long slot of every actual history
block in the gas support, with its contact enumeration and quotient tile codes. -/
def AuxiliaryGasCoversLongIncidences (g : (G).Config) (L : ℕ) {ι : Type}
    (J : ι → StraightRow) : Prop :=
  ∀ (B : (G).Comp), Sum.inl B ∈ g.support →
    ∀ (d : AuxiliaryOldOwner B.val) (j : AuxiliaryOldOwnerSlot B.val d),
      L ≤ ({q ∈ auxiliaryOldOwnerFaces B.val d | auxiliaryOldOwnerSlot B.val d q = j} :
        Set (CylOrientedFace (auxiliaryPeriodMap S₀))).ncard →
      ∃ (i : ι) (f : Fin (J i).length ↪ ↥Ref),
        auxiliaryOldIncidenceContact U s '' {q ∈ auxiliaryOldOwnerFaces B.val d |
          auxiliaryOldOwnerSlot B.val d q = j} = Set.range (fun k => (f k).val) ∧
        ∀ k, auxiliaryContactReferenceTile U s (f k) =
          projectPeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂ ((J i).tile k.val)

/-- On every actual normalized auxiliary gas term, the retained incidences
are indexed by history blocks in the support and are genuine straight
rows of length at least L. Their exact union leaves the low-cost
remainder from the marked incidence budget (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryGas_retainedRowCover
    (hS : AuxiliarySectorVerticalActive S₀) (g : (G).Config)
    (L : ℕ) (hL : 2 ≤ L) (β : ℝ) :
    ∃ (ι : Type) (_ : Fintype ι) (J : ι → StraightRow)
      (f : ∀ i, Fin (J i).length ↪ ↥Ref) (V : Finset Contact),
      (∀ i, L ≤ (J i).length ∧ AuxiliaryGasOriginalIncidenceRow U s g (J i)) ∧
      (∀ i k, auxiliaryContactReferenceTile U s (f i k) =
        projectPeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂ ((J i).tile k.val)) ∧
      (V : Set Contact) = ⋃ i, Set.range (fun k => (f i k).val) ∧
      V ⊆ (G).pattern g ∧
      (0 < β → interfaceHistoryBudget β * auxiliaryGasCost U s g < ((G).pattern g).card →
        (((G).pattern g \ V).card : ℝ) ≤
          max (38 * (L : ℝ) + 3) (2 * (C₀ : ℝ)) *
            (((G).pattern g).card : ℝ) / interfaceHistoryBudget β) ∧
      ((G).Valid g → ∑ i : ι, (J i).length ≤ 75 * ((G).pattern g).card) ∧
      AuxiliaryGasCoversLongIncidences U s g L J := by
  obtain ⟨retained, hI, hsub, _, hbudget⟩ := auxiliaryGas_shortIncidenceRemainder U s hS g L β
  choose I W hW hcover hret hmass hs using hI
  let slice (B : (G).Comp) (a : Σ d : AuxiliaryOldOwner B.val, AuxiliaryOldOwnerSlot B.val d) :=
    (W B).filter fun q => q ∈ auxiliaryOldOwnerFaces B.val a.1 ∧
      auxiliaryOldOwnerSlot B.val a.1 q = a.2
  let long (B : (G).Comp) := (I B).filter fun a => L ≤ (slice B a).card
  let K := g.support.preimage Sum.inl Sum.inl_injective.injOn
  let ι := Σ B : ↥K, ↥(long B.val)
  have hrow (i : ι) : ∃ (J : StraightRow) (f : Fin J.length ↪ ↥Ref),
      J.length = (slice i.1.val i.2.val).card ∧
      (auxiliaryWindowContactFaces U s (slice i.1.val i.2.val) : Set Contact) =
        Set.range (fun k => (f k).val) ∧
      ∀ k, auxiliaryContactReferenceTile U s (f k) =
        projectPeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂ (J.tile k.val) := by
    have hi := (Finset.mem_filter.mp i.2.property).2
    exact auxiliaryOldIncidence_longFilter_eq_row U s i.1.val.val (W i.1.val) (hW i.1.val)
      i.2.val.1 i.2.val.2 (hL.trans hi)
  choose J f hlen hrange htile using hrow
  let oldAt : (G).Obj → Finset Contact := Sum.elim retained (fun _ => ∅)
  let V := g.support.biUnion oldAt
  refine ⟨ι, inferInstanceAs (Fintype (Σ B : ↥K, ↥(long B.val))), J, f, V,
    fun i => ⟨(hlen i).symm ▸ (Finset.mem_filter.mp i.2.property).2, ?_⟩,
    htile, ?_, hsub, hbudget, ?_, ?_⟩
  · let B := i.1.val
    let a := i.2.val
    have he := auxiliaryOldIncidence_filter_eq_ownerSlot U s B.val (W B) (hW B) a.1 a.2
    change ((slice B a : Finset _) : Set (CylOrientedFace (auxiliaryPeriodMap S₀))) = _ at he
    refine ⟨B, a.1, a.2, f i, Finset.mem_preimage.mp i.1.property, ?_, htile i⟩
    rw [← he]
    have h := hrange i
    unfold auxiliaryWindowContactFaces at h
    rw [Finset.coe_image] at h
    exact h
  · ext q
    simp only [V, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe]
    constructor
    · rintro ⟨B | x, hB, hq⟩
      · let b : ↥K := ⟨B, Finset.mem_preimage.mpr hB⟩
        change q ∈ (retained B : Set Contact) at hq
        have hret' : retained B = auxiliaryWindowContactFaces U s ((long B).biUnion (slice B)) :=
          hret B
        rw [hret', auxiliaryWindowContactFaces_biUnion] at hq
        obtain ⟨a, ha, hqa⟩ := Set.mem_iUnion₂.mp hq
        let i : ι := ⟨b, ⟨a, ha⟩⟩
        exact ⟨i, hrange i ▸ hqa⟩
      · exact (Finset.notMem_empty _ hq).elim
    · rintro ⟨i, hi⟩
      let B := i.1.val
      refine ⟨Sum.inl B, Finset.mem_preimage.mp i.1.property, ?_⟩
      change q ∈ retained B
      have hret' : retained B = auxiliaryWindowContactFaces U s ((long B).biUnion (slice B)) :=
        hret B
      have hq := (hrange i).symm ▸ hi
      rw [← Finset.mem_coe, hret', auxiliaryWindowContactFaces_biUnion]
      exact Set.mem_iUnion₂.mpr ⟨i.2.val, i.2.property, hq⟩
  · intro hg
    change (∑ i : ι, (J i).length) ≤ _
    simp only [hlen, ι, Fintype.sum_sigma]
    calc
      _ ≤ ∑ B : ↥K, 75 * (auxiliaryNormalizedBlockFootprint U s B.val).card := by
        apply Finset.sum_le_sum
        intro B _
        rw [Finset.sum_coe_sort (long B.val) (fun a => (slice B.val a).card)]
        have hsub' : long B.val ⊆ I B.val := Finset.filter_subset _ _
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub'
          (fun _ _ _ => Nat.zero_le _)).trans (hmass B.val)
      _ = 75 * ∑ B ∈ K, (auxiliaryNormalizedBlockFootprint U s B).card := by
        rw [Finset.mul_sum]
        exact Finset.sum_coe_sort K (fun b => 75 * (auxiliaryNormalizedBlockFootprint U s b).card)
      _ ≤ _ := Nat.mul_le_mul_left 75 (auxiliaryGas_blockFootprint_card_sum_le U s g hg)

  · intro B hB d j hlong
    let a : Σ d : AuxiliaryOldOwner B.val, AuxiliaryOldOwnerSlot B.val d := ⟨d, j⟩
    have he : (slice B a : Set (CylOrientedFace (auxiliaryPeriodMap S₀))) =
        {q ∈ auxiliaryOldOwnerFaces B.val d | auxiliaryOldOwnerSlot B.val d q = j} :=
      auxiliaryOldIncidence_filter_eq_ownerSlot U s B.val (W B) (hW B) d j
    rw [← he, Set.ncard_coe_finset] at hlong
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (slice B a).card)
    have hq' := (Finset.mem_filter.mp hq).2
    have ha : a ∈ I B := by
      change q ∈ auxiliaryOldOwnerFaces B.val d ∧ auxiliaryOldOwnerSlot B.val d q = j at hq'
      change (⟨d, j⟩ : Σ e : AuxiliaryOldOwner B.val, AuxiliaryOldOwnerSlot B.val e) ∈ I B
      rw [← hq'.2]
      exact hs B d q hq'.1
    let i : ι := ⟨⟨B, Finset.mem_preimage.mpr hB⟩, ⟨a, Finset.mem_filter.mpr ⟨ha, hlong⟩⟩⟩
    refine ⟨i, f i, ?_, htile i⟩
    rw [← he]
    have h := hrange i
    unfold auxiliaryWindowContactFaces at h
    rw [Finset.coe_image] at h
    exact h

end
end TiltedIsing.Impl.RG
