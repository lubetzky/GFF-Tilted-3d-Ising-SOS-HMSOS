-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainCoordinates
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainUniqueness
import TiltedIsing.Impl.RG.JetKernelOneStepContraction
import Mathlib.Tactic

/-! # The native address relation before transporting the branch counts -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The original branch with its original number of pairs and external
slots realizes the given placement. The block maps and the word equations
are identities of occurrence labels. -/
@[expose] def PhysicalT3ChainRealizes {ι : Type*} (coord : ι → JetLeg × Pt)
    {output : Fin 4 → ι} {n q t : ℕ} (ht : t = 4)
    (a : GaussianOccurrenceFamily (Fin (n+1)) (q+q+t))
    {F : PhysicalT3PlaneShellCutoff} (v : PhysicalT3ProductionVertex a [] (F.internal q))
    (tag : Fin (n+1))
    (b : PhysicalT3ChainPlacements (fun i => decide ((coord i).1.1.val % 2 = 0)) output n) : Prop :=
  let ext (i : Fin t) := coord (output (Fin.cast ht i))
  let black (l : Fin 4) := decide ((coord (output l)).1.1.val % 2 = 0)
  let order := physicalT3ChainChildOrder black (physicalT3ChainLinkOrder b.1) b.2.2
  b.2.2.1 none = tag ∧
    ∃ (e : Fin (q+q+t) ≃ Fin (n+n+4)) (σ τ : Fin q ≃ Fin n)
      (degree : ∀ i, (a.words i).length = physicalT3ChainChildDegree b.2.2.1 i+2),
      (∀ i, e (Fin.castAdd t (Fin.castAdd q i)) = Fin.castAdd 4 (Fin.castAdd n (σ i))) ∧
      (∀ i, e (Fin.castAdd t (Fin.natAdd q i)) = Fin.castAdd 4 (Fin.natAdd n (τ i))) ∧
      (∀ i, e (Fin.natAdd (q+q) i) = Fin.natAdd (n+n) (Fin.cast ht (v.2.1 i))) ∧
      List.map σ (contractionHistoryBlack v.2.2.2.2.val) =
        List.map τ (contractionHistoryWhite v.2.2.2.2.val) ∧
      (∀ i j, e ((a.words i).get j) = order ⟨i,Fin.cast (degree i) j⟩) ∧
      physicalT3PlaneOccurrences (Prod.fst ∘ ext) (Prod.snd ∘ ext) v =
        coord ∘ physicalT3ChainCoordinates b ∘ e

/-- Equality of the two lists of selected labels is equivalent to the
equality on each selected pair. -/
theorem physicalT3_chainMatching_iff {q n r : ℕ} (h : ContractionHistory q r)
    (σ τ : Fin q ≃ Fin n) :
    List.map σ (contractionHistoryBlack h) = List.map τ (contractionHistoryWhite h) ↔
      ∀ i, σ (jetKernelOneStepHistoryBlackEmbedding h i) =
        τ (jetKernelOneStepHistoryWhiteEmbedding h i) := by
  have hb : (contractionHistoryBlack h).length = r := contractionHistoryBlack_length h
  have hw : (contractionHistoryWhite h).length = r := contractionHistoryWhite_length h
  constructor
  · intro hh i
    have eq := congrArg (fun l : List (Fin n) => l[i.val]?) hh
    rw [List.getElem?_map, List.getElem?_map,
      List.getElem?_eq_getElem (by rw [hb]; exact i.isLt),
      List.getElem?_eq_getElem (by rw [hw]; exact i.isLt)] at eq
    exact Option.some.inj eq
  · intro hh
    apply List.ext_getElem
    · simp only [List.length_map, hb, hw]
    · intro i hi hj
      rw [List.getElem_map, List.getElem_map]
      exact hh ⟨i, by simpa only [List.length_map,hb] using hi⟩

/-- Read the physical coordinates in the order prescribed by the full
labelled placement. -/
theorem physicalT3_chainPlacementMatches_iff_realizes {ι : Type*}
    (coord : ι → JetLeg × Pt) (inj : Function.Injective coord) (output : Fin 4 → ι)
    {n : ℕ} (a : GaussianOccurrenceFamily (Fin (n+1)) (n+n+4))
    (F : PhysicalT3PlaneShellCutoff) (v : PhysicalT3ProductionVertex a [] (F.internal n))
    (tag : Fin (n+1)) (coords : Fin (n+n+4) → ι)
    (b : PhysicalT3ChainPlacements (fun i => decide ((coord i).1.1.val % 2 = 0)) output n)
    (hcoords : physicalT3PlaneOccurrences (Prod.fst ∘ coord ∘ output)
      (Prod.snd ∘ coord ∘ output) v = coord ∘ coords) :
    PhysicalT3ChainPlacementMatches (fun i => decide ((coord i).1.1.val % 2 = 0))
      output a v.2.2.2 v.2.1 tag coords b ↔ PhysicalT3ChainRealizes coord rfl a (F := F) v tag b := by
  unfold PhysicalT3ChainPlacementMatches PhysicalT3ChainRealizes
  dsimp only
  let black (l : Fin 4) := decide ((coord (output l)).1.1.val % 2 = 0)
  let edge := physicalT3ChainLinkOrder b.1
  let E := physicalT3ChainGroupedSlots black edge
  let value := physicalT3ChainSlotValue b.1.val black b.2.1.start b.2.1.path
  constructor
  · rintro ⟨hp,hd,g,hword,hvalue⟩
    refine ⟨hp,g.slots,g.blackSlots,g.whiteSlots,hd,g.black_apply,g.white_apply,
      g.receiving_apply,(physicalT3_chainMatching_iff ..).mpr g.matching,hword,?_⟩
    change physicalT3PlaneOccurrences (Prod.fst ∘ coord ∘ output)
      (Prod.snd ∘ coord ∘ output) v = _
    rw [hcoords]
    funext j
    have h := congrFun hvalue (E (g.slots j))
    change coords (g.slots.symm (E.symm (E (g.slots j)))) = value (E (g.slots j)) at h
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
    exact congrArg coord h
  · rintro ⟨hp,e,σ,τ,hd,hB,hW,hE,hpair,hword,hvalue⟩
    let g : PhysicalT3ChainGrouping b.2.2.1 black edge a v.2.2.2 v.2.1 :=
      ⟨e,σ,τ,hB,hW,hE,(physicalT3_chainMatching_iff ..).mp hpair,
        physicalT3_chainGrouping_owner_of_word black edge b.2.2 a hd e hword⟩
    refine ⟨hp,hd,g,hword,?_⟩
    funext j
    apply inj
    have h := congrFun (hcoords.symm.trans hvalue) (e.symm (E.symm j))
    change coord (coords (e.symm (E.symm j))) = coord (value (E (e (e.symm (E.symm j))))) at h
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h

/-- A realized placement determines the native vertex over a fixed
canonical datum, including its receiving permutation and internal tuple. -/
theorem physicalT3_chainRealizes_unique_vertex {ι : Type*} (coord : ι → JetLeg × Pt)
    {output : Fin 4 → ι} {n q t : ℕ} (hq : q = n) (ht : t = 4)
    (a : GaussianOccurrenceFamily (Fin (n+1)) (q+q+t)) (F : PhysicalT3PlaneShellCutoff)
    (v v' : PhysicalT3ProductionVertex a [] (F.internal q)) (tag : Fin (n+1))
    (b : PhysicalT3ChainPlacements (fun i => decide ((coord i).1.1.val % 2 = 0)) output n)
    (h : PhysicalT3ChainRealizes coord ht a (F := F) v tag b)
    (h' : PhysicalT3ChainRealizes coord ht a (F := F) v' tag b) : v = v' := by
  subst q
  subst t
  rcases h with ⟨_,e,σ,τ,hd,hB,hW,hE,hpair,hword,hfull⟩
  rcases h' with ⟨_,e',σ',τ',hd',hB',hW',hE',hpair',hword',hfull'⟩
  have he : e = e' := by
    apply Equiv.ext
    intro j
    obtain ⟨⟨i,k⟩,rfl⟩ := (firstTreeOccurrenceSlot_bijective a).2 j
    exact (hword i k).trans (hword' i k).symm
  subst e'
  have hs : σ = σ' := Equiv.ext fun i => (Fin.castAdd_injective _ _)
    ((Fin.castAdd_injective _ _) ((hB i).symm.trans (hB' i)))
  have ht' : τ = τ' := Equiv.ext fun i => (Fin.natAdd_injective _ _)
    ((Fin.castAdd_injective _ _) ((hW i).symm.trans (hW' i)))
  subst σ'
  subst τ'
  have hp : v.2.1 = v'.2.1 := Equiv.ext fun i => (Fin.natAdd_injective _ _)
    ((hE i).symm.trans (hE' i))
  have hz : v.2.2.1.val = v'.2.2.1.val := by
    funext j
    have hh := congrFun (hfull.trans hfull'.symm) (Fin.castAdd 4 j)
    simpa only [physicalT3PlaneOccurrences, jetKernelOneStepOccurrences, Fin.append_left] using hh
  exact physicalT3_chainProduction_eq_of_groupedSlots v v' σ τ rfl hp hz hpair hpair'

end TiltedIsing.Impl.RG.Packet3
