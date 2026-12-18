-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchRequestEquiv
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchParentFactor

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryProjectedMass

/-! # Bound the original untouched cutoff by its rooted request rows -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel

open Item5BranchPlacementLabel (rootedBranchFactor)
open Item5RemainderSlot (trimOccurrenceMass)

variable {D : KernelChart} {r m : ℕ}

/-- Weighted mass of one untouched request. Move its occurrence from
the zero-anchor index before applying the original cutoff and tag. -/
@[expose] noncomputable def rootedRequestMass (X : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5UntouchedRootedLabel d.family m pivot) (F : Item5Cutoff) (κ τ : ℝ)
    (i : Fin (r + 2)) (keep : List (Option ℕ) → Prop) (u : Pt)
    (a : (rootedRequestFamily X j d pivot v 0 i).Ix) : ENNReal :=
  let p := (Item5UntouchedBranchLabel.rootedEquiv (u := u) pivot).symm v
  let slot := p.geometry.probeSlot
  let addr := (p.fieldAddress d).2
  let z := jetKernelOneStepOccurrences addr.2.2.1 slot.legs slot.positions
  let V := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
    (item5ChildSites d.family (infraredScale D.shell j) (Prod.snd ∘ z)
      (anchor ∘ slot.word.get) addr.1 i)))
  V * trimOccurrenceMass (rootedRequestFamily X j d pivot v u i) F
    (Item5AddressFamily.allSegmentsWeight D τ keep) 1 (rootedRequestEquiv X j d pivot v u i a)

private theorem pi_apply_heq {ι : Type*} {A B : ι → Type}
    (h : ∀ i, A i = B i) (a : ∀ i, A i) (b : ∀ i, B i) (hab : HEq a b) (i : ι) :
    HEq (a i) (b i) := by
  have he := funext h
  subst B
  exact heq_of_eq (congrFun (eq_of_heq hab) i)

/-- Both tag restrictions on the original cutoff admit the rooted
pointwise product with one independently restored index per child.
The parent factor is the modulus of the complete signed channel. -/
theorem originalColumn_row_le_rootedRequest_products (X : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5UntouchedRootedLabel d.family m pivot) (u : Pt)
    (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ b t : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (ht : 0 < t) (τ : ℝ) :
    let p₀ := (Item5UntouchedBranchLabel.rootedEquiv (u := 0) pivot).symm v
    let all := fun _ : List (Option ℕ) => True
    let tagged := fun ts : List (Option ℕ) => ∃ k ∈ ts, k ∈ tags
    ∀ i : (p₀.children X j d).Ix,
      let i₀ := cast (children_Ix_eq_rootedRequests X j d pivot v 0) i
      let row keep := item5RelativeOccurrenceRow (X.unchangedWickAddresses j false)
        (X.unchangedWickTransport j m) F (Item5AddressFamily.allSegmentsWeight D τ keep)
        κ b (infraredScale D.shell j) t u (p₀.originalColumn X j d i)
      let C := rootedBranchFactor X X j d pivot v.geometry κ b t τ u
      let mass k keep := rootedRequestMass X j d pivot v F κ τ k keep u (i₀ k)
      row all ≤ C * (∏ k, mass k all) ∧
        row tagged ≤ C * ∑ p, ∏ k, mass k (fun ts => k = p → tagged ts) := by
  intro p₀ all tagged i i₀ row C mass
  let p := (Item5UntouchedBranchLabel.rootedEquiv (u := u) pivot).symm v
  let slot := p.geometry.probeSlot
  let addr := (p.fieldAddress d).2
  let H : Hist j := fun k => X.history k.val
  let A := addr.requestFamily (D := D) H (X.source j) d.mask slot.legs slot.positions
    (X.addressRemainder j)
  let B := rootedRequestFamily X j d pivot v u
  let a : (k : Fin (r + 2)) → (A k).Ix := restoreChildren X j d pivot v u i
  let a' (k : Fin (r + 2)) := rootedRequestEquiv X j d pivot v u k (i₀ k)
  let z := jetKernelOneStepOccurrences addr.2.2.1 slot.legs slot.positions
  let V k := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
    (item5ChildSites d.family (infraredScale D.shell j) (Prod.snd ∘ z)
      (anchor ∘ slot.word.get) addr.1 k)))
  let w := Item5AddressFamily.allSegmentsWeight D τ
  let mass₀ k keep := V k * trimOccurrenceMass (A k) F (w keep) 1 (a k)
  have hfam (k : Fin (r + 2)) : A k = B k :=
    requestFamily_eq_rootedRequestFamily X j d pivot v u k
  have hmove : HEq a a' := restoreChildren_heq_rootedRequests X j d pivot v u i
  have hix (k : Fin (r + 2)) : HEq (a k) (a' k) :=
    pi_apply_heq (fun k => congrArg Item5AddressFamily.Ix (hfam k)) a a' hmove k
  have hmass (k : Fin (r + 2)) (keep : List (Option ℕ) → Prop) :
      mass₀ k keep = mass k keep :=
    congrArg (V k * ·) (Item5CenteredAddress.trimOccurrenceMass_eq_of_heq
      (hfam k) F (w keep) 1 (hix k))
  have hrow := originalColumn_row_le_joined_products X j d pivot v u F tags hκ hb ht τ i
  have hC := originalParentFactor_eq_rooted X j d pivot v u κ b t τ
  have hall : (∏ k, mass₀ k all) = ∏ k, mass k all :=
    Finset.prod_congr rfl fun k _ => hmass k all
  have htag : (∑ p, ∏ k, mass₀ k (fun ts => k = p → tagged ts)) =
      ∑ p, ∏ k, mass k (fun ts => k = p → tagged ts) :=
    Finset.sum_congr rfl fun p _ => Finset.prod_congr rfl fun k _ => hmass k _
  exact ⟨hrow.1.trans_eq (congrArg₂ (· * ·) hC hall),
    hrow.2.trans_eq (congrArg₂ (· * ·) hC htag)⟩

end TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel
