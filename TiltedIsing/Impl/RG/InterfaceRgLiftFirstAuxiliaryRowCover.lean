-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliarySlotRows
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryTiles
import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryOwnerMultiplicity
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorRowEnlargement
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationLiftGeometry
import Mathlib.Data.Fintype.Sigma

/-! # The retained rows of an actual marked lift-first term -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Ising TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem faceIn_expanded_of_base {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
    (B : AuxiliaryLiftFirstBaseComponent X) (q : OrientedReferenceFace)
    (hq : q ∈ (cylLiftFirstInterfaceBaseFootprintComponents X.history.lower X.history.verticalDefects B).1)
    (hr : q ∈ orientedReferenceFaces (auxiliaryReference S)) :
    cylOrientedFace (auxiliaryPeriodMap S) q ∈ auxiliaryLiftFirstExpandedFaces X := by
  let v := (plaquetteEdge q.1.1 q.1.2).1
  have hv : v ∈ projectedPlaquetteTriangles q.1 :=
    (mem_projectedPlaquetteTriangles_iff q.1 v).mpr (Or.inl rfl)
  refine Finset.mem_biUnion.mpr ⟨B, Finset.mem_univ _, ?_⟩
  rw [← Finset.mem_coe, auxiliaryLiftFirstExpandedFootprint, Set.Finite.coe_toFinset]
  exact ⟨q, ⟨hr, v, hv, Or.inl (Or.inl (Or.inl ⟨q, hq,
    (mem_projectedPlaquetteTriangles_iff _ _).mp hv⟩))⟩, rfl⟩

/-- Every retained owner orbit lies in the expanded window of its actual
history. Carried outer faces enter under their original owner. -/
theorem auxiliaryLiftFirst_retainedOwnerFaces_subset_expanded {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (d : AuxiliaryLiftFirstRawOwner X) :
    auxiliaryLiftFirstRetainedOwnerFaces X d ⊆ (auxiliaryLiftFirstExpandedFaces X : Set _) := by
  let H := X.history.lower
  let F := X.history.verticalDefects
  let G := auxiliaryPeriodMap S
  let φ := auxiliaryReference S
  let base := cylLiftFirstInterfaceBaseOverlapGraph H F
  intro v hv
  rcases d with (d | d) | d
  · change v ∈ (cylOrientedFace G '' cylLiftFirstHistoryOuterFootprint H d) ∩
      (cylOrientedFace G '' orientedReferenceFaces φ) at hv
    obtain ⟨q, hq, rfl⟩ := hv.1
    let a := cylLiftFirstInterfaceLowerBaseObject H F (.inl d)
    let B := base.connectedComponentMk a
    have hB : q ∈ (cylLiftFirstInterfaceBaseFootprintComponents H F B).1 := by
      rw [auxiliaryLiftFirst_baseFootprint_eq_originalOwners X B]
      exact Or.inl (Or.inl (Set.mem_iUnion₂.mpr
        ⟨d, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hq⟩))
    obtain ⟨r, _, hp⟩ := Set.mem_iUnion₂.mp hq
    exact faceIn_expanded_of_base X B q hB hp.1
  · change v ∈ (cylOrientedFace G '' cylLiftFirstHistoryInnerFootprint H d) ∩
      (cylOrientedFace G '' orientedReferenceFaces φ) at hv
    rw [liftFirst_cylFace_image_inter_reference (auxiliaryReference_periodic S)] at hv
    obtain ⟨q, hq, rfl⟩ := hv
    let a := cylLiftFirstInterfaceLowerBaseObject H F (.inr d)
    let B := base.connectedComponentMk a
    have hB : q ∈ (cylLiftFirstInterfaceBaseFootprintComponents H F B).1 := by
      rw [auxiliaryLiftFirst_baseFootprint_eq_originalOwners X B]
      exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr
        ⟨d, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hq⟩))
    exact faceIn_expanded_of_base X B q hB hq.2
  · change v ∈ (cylOrientedFace G '' cylLiftFirstInterfaceBaseAssignedFootprint H F (.inr d)) ∩
      (cylOrientedFace G '' orientedReferenceFaces φ) at hv
    obtain ⟨q, hq, rfl⟩ := hv.1
    let B := base.connectedComponentMk (Sum.inr d)
    have hB : q ∈ (cylLiftFirstInterfaceBaseFootprintComponents H F B).1 :=
      Set.mem_iUnion₂.mpr ⟨Sum.inr d, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hq⟩
    obtain ⟨r, _, hp⟩ := Set.mem_iUnion₂.mp hq
    exact faceIn_expanded_of_base X B q hB hp.1

/-- The complete retained faces at an occupied directional slot. -/
def auxiliaryLiftFirstRetainedSlot {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
    (d : AuxiliaryLiftFirstRawOwner X) (j : AuxiliaryOldOwnerSlot X d) :
    Set (CylOrientedFace (auxiliaryPeriodMap S)) :=
  {q ∈ auxiliaryLiftFirstRetainedOwnerFaces X d | auxiliaryOldOwnerSlot X d q = j}

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
local notation "S₀" => U.sectorEquiv s
local notation "Ref" => interfacePerturbedContactFaces U s (auxiliaryReference S₀)

private theorem retainedSlot_contact_injective (X : AuxiliaryInterfaceHistory S₀)
    (d : AuxiliaryLiftFirstRawOwner X) (j : AuxiliaryOldOwnerSlot X d) :
    Set.InjOn (auxiliaryOldIncidenceContact U s) (auxiliaryLiftFirstRetainedSlot X d j) := by
  intro q hq r hr he
  obtain ⟨f, hf, rfl⟩ := hq.1.2
  obtain ⟨g, hg, rfl⟩ := hr.1.2
  have hb := (auxiliaryBondOrbitEquiv S₀).injective ((U.auxiliaryPlaquetteEquiv s).symm.injective he)
  exact Prod.ext hb
    ((orientedReferenceFace_positive_of_monotone _ (auxiliaryReference_isMonotone S₀) f hf).1.trans
      (orientedReferenceFace_positive_of_monotone _ (auxiliaryReference_isMonotone S₀) g hg).1.symm)

private theorem retainedSlot_long_row (X : AuxiliaryInterfaceHistory S₀)
    (d : AuxiliaryLiftFirstRawOwner X) (j : AuxiliaryOldOwnerSlot X d)
    (L : ℕ) (hL : 2 ≤ L) (hlong : L ≤ (auxiliaryLiftFirstRetainedSlot X d j).ncard) :
    ∃ (J : StraightRow) (f : Fin J.length ↪ ↥Ref),
      J.length = (auxiliaryLiftFirstRetainedSlot X d j).ncard ∧
      auxiliaryOldIncidenceContact U s '' auxiliaryLiftFirstRetainedSlot X d j =
        Set.range (fun k => (f k).val) ∧
      ∀ k, auxiliaryContactReferenceTile U s (f k) =
        projectPeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂ (J.tile k.val) := by
  let V := auxiliaryLiftFirstRetainedSlot X d j
  have hcard : (auxiliaryOldIncidenceContact U s '' V).ncard = V.ncard :=
    (retainedSlot_contact_injective U s X d j).ncard_image
  rcases auxiliaryLiftFirst_retainedOwnerSlot_dot_or_row U s X d j with h | ⟨J, f, hf, ht⟩
  · have hle : (auxiliaryOldIncidenceContact U s '' V).ncard ≤ 1 :=
      (Set.ncard_le_one h.finite).mpr h
    rw [hcard] at hle
    have hlong' : L ≤ V.ncard := hlong
    omega
  · refine ⟨J, f, ?_, hf, ht⟩
    have he : (auxiliaryOldIncidenceContact U s '' V).ncard = (Set.range (fun k => (f k).val)).ncard :=
      congrArg Set.ncard hf
    have hinj : Function.Injective (fun k => (f k).val) :=
      Subtype.val_injective.comp f.injective
    rw [hcard, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin] at he
    exact he.symm

/-- All long directional slots, indexed by their actual block and original owner. -/
abbrev AuxiliaryLiftFirstLongSlots (t : ℝ) (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config)
    (L : ℕ) :=
  Σ (B : ↥(g.support.preimage Sum.inl Sum.inl_injective.injOn)),
    Σ d : AuxiliaryLiftFirstRawOwner B.val.val,
      {j : AuxiliaryOldOwnerSlot B.val.val d // L ≤ (auxiliaryLiftFirstRetainedSlot B.val.val d j).ncard}

/-- The row enumerates the entire contact slice, and reads its torus tile
codes. The length is the number of distinct retained face orbits. -/
def AuxiliaryLiftFirstRowReadsSlot (t : ℝ) (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config)
    (L : ℕ) (i : AuxiliaryLiftFirstLongSlots U s t g L) (J : StraightRow)
    (f : Fin J.length ↪ ↥Ref) : Prop :=
  J.length = (auxiliaryLiftFirstRetainedSlot i.1.val.val i.2.1 i.2.2.val).ncard ∧
    auxiliaryOldIncidenceContact U s '' auxiliaryLiftFirstRetainedSlot i.1.val.val i.2.1 i.2.2.val =
      Set.range (fun k => (f k).val) ∧
    ∀ k, auxiliaryContactReferenceTile U s (f k) =
      projectPeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂ (J.tile k.val)

/-- Every long slot of the history blocks in a concrete marked term has a
complete straight row with its actual contact and tile codes. The index set
is finite and contains exactly the long slots, including their owner multiplicity. -/
theorem auxiliaryLiftFirstGas_retainedRowCover (t : ℝ)
    (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config) (L : ℕ) (hL : 2 ≤ L) :
    let G := auxiliaryLiftFirstNormalizedGasData U s t
    let I := AuxiliaryLiftFirstLongSlots U s t g L
    ∃ (_ : Fintype I) (J : I → StraightRow) (f : ∀ i, Fin (J i).length ↪ ↥Ref),
      (∀ i, AuxiliaryLiftFirstRowReadsSlot U s t g L i (J i) (f i)) ∧
      ∀ i k, (f i k).val ∈ G.pattern g := by
  intro G I
  let K := g.support.preimage Sum.inl Sum.inl_injective.injOn
  let long (B : ↥K) (d : AuxiliaryLiftFirstRawOwner B.val.val) :=
    {j : AuxiliaryOldOwnerSlot B.val.val d | L ≤ (auxiliaryLiftFirstRetainedSlot B.val.val d j).ncard}
  have hfinite (B : ↥K) (d : AuxiliaryLiftFirstRawOwner B.val.val) : (long B d).Finite := by
    apply ((Finset.finite_toSet (auxiliaryLiftFirstExpandedFaces B.val.val)).image
      (auxiliaryOldOwnerSlot B.val.val d)).subset
    intro j hj
    have hn : (auxiliaryLiftFirstRetainedSlot B.val.val d j).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by change L ≤ _ at hj; omega)
    obtain ⟨q, hq, he⟩ := hn
    exact ⟨q, auxiliaryLiftFirst_retainedOwnerFaces_subset_expanded B.val.val d hq, he⟩
  haveI (B : ↥K) (d : AuxiliaryLiftFirstRawOwner B.val.val) : Finite ↥(long B d) :=
    (hfinite B d).to_subtype
  haveI (B : ↥K) : Finite (AuxiliaryLiftFirstRawOwner B.val.val) :=
    inferInstanceAs (Finite (AuxiliaryOldOwner B.val.val))
  have hfin : Finite I :=
    inferInstanceAs (Finite (Σ B : ↥K, Σ d : AuxiliaryLiftFirstRawOwner B.val.val, ↥(long B d)))
  let hI : Fintype I := @Fintype.ofFinite I hfin
  choose J f hlen hslot hcode using fun i : I =>
    retainedSlot_long_row U s i.1.val.val i.2.1 i.2.2.val L hL i.2.2.property
  refine ⟨hI, J, f, fun i => ⟨hlen i, hslot i, hcode i⟩, ?_⟩
  intro i k
  have hk : (f i k).val ∈ auxiliaryOldIncidenceContact U s '' auxiliaryLiftFirstRetainedSlot
      i.1.val.val i.2.1 i.2.2.val := (hslot i).symm ▸ ⟨k, rfl⟩
  obtain ⟨q, hq, hqk⟩ := hk
  have hqe := auxiliaryLiftFirst_retainedOwnerFaces_subset_expanded i.1.val.val i.2.1 hq.1
  exact Finset.mem_biUnion.mpr ⟨Sum.inl i.1.val, Finset.mem_preimage.mp i.1.property,
    hqk ▸ Finset.mem_image_of_mem _ hqe⟩

end
end TiltedIsing.Impl.RG
