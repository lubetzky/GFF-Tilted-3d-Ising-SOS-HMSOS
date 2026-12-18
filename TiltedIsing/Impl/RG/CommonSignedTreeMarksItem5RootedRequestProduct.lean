-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestCover
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchOccurrenceUntagged
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryProjectedMass

/-! # Positive product bounds on the original rooted branch columns -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5RemainderSlot (trimOccurrenceMass)

private theorem childFamily_eq_rootedAddress {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (u : Pt) :
    let a := (rootedEquiv (u := u) pivot).symm v
    let p := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm v.2.2.2.2
    let c := item5BranchAddressAt v.2.1 p v.2.2.1 v.2.2.2.1.1 v.2.2.2.1.2
    let l := Prod.fst ∘ p.1 ∘ Fin.natAdd (d.pairs + d.pairs)
    let y := Prod.snd ∘ p.1 ∘ Fin.natAdd (d.pairs + d.pairs)
    childFamily X Y j d a =
      c.addressChildren (D := D) (fun k : Fin (j + 1) => X.history k.val)
        (fun k : Fin (j + 1) => Y.history k.val) (X.source j) (Y.source j)
        d.mask (X.paired j).value (Y.paired j).value l y (X.addressRemainder j)
        (Y.addressRemainder j) (X.addressRemainderChange Y j) := by
  intro a p c l y
  change Item5PrimitivePrefix.fieldMarksChildren X Y j (X.addressRemainder j)
    (Y.addressRemainder j) (X.addressRemainderChange Y j) a.probeSlot (fieldAddress d a) = _
  simp only [Item5PrimitivePrefix.fieldMarksChildren, fieldAddress, a, rootedEquiv,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm,
    Equiv.sigmaCongrRight_symm, probeSlot, Item5FieldColor.datum]
  rfl

private theorem childFamily_eq_rootedProduct {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (u : Pt) :
    let a := (rootedEquiv (u := u) pivot).symm v
    let q := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm v.2.2.2.2
    let addr := item5BranchAddressAt v.2.1 q v.2.2.1 v.2.2.2.1.1 v.2.2.2.1.2
    let l := Prod.fst ∘ q.1 ∘ Fin.natAdd (d.pairs + d.pairs)
    let x := Prod.snd ∘ q.1 ∘ Fin.natAdd (d.pairs + d.pairs)
    let H : Hist j := fun k => X.history k.val
    let K : Hist j := fun k => Y.history k.val
    let z := jetKernelOneStepOccurrences addr.2.2.1 l x
    let M := addr.wickFactor (D := D) H K (X.source j) (Y.source j)
      d.mask (X.paired j).value (Y.paired j).value l x
    let A (i : Fin (r + 2)) :=
      let R := rootedRequest X Y j d pivot v u i
      Item5ChildRequest.addressList (X.addressRemainder j) (Y.addressRemainder j)
        (X.addressRemainderChange Y j) R.1 R.2
    childFamily X Y j d a = ((Item5AddressFamily.product A).scale M).withWickLinks
      (item5WickLinks j addr.2.1.2.val (Prod.snd ∘ z)) := by
  intro a q addr l x H K z M A
  refine (childFamily_eq_rootedAddress X Y j d pivot v u).trans ?_
  unfold Item5CenteredAddress.addressChildren
  apply congrArg (fun B : Fin (r + 2) → Item5AddressFamily =>
    ((Item5AddressFamily.product B).scale M).withWickLinks
      (item5WickLinks j addr.2.1.2.val (Prod.snd ∘ z)))
  funext i
  unfold A rootedRequest childRequestTable
  dsimp only
  have sameSite (P : Prop) (d d' : Decidable P) :
      @ite (Option ℕ) P d (some j) none = @ite (Option ℕ) P d' (some j) none :=
    congrArg (fun inst => @ite (Option ℕ) P inst (some j) none) (Subsingleton.elim d d')
  congr 1
  generalize addr.2.2.2.2 = mark
  cases mark <;> exact sameSite _ _ _

private theorem rooted_probeSlot_eq {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (u : Pt) :
    let q := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm v.2.2.2.2
    ((rootedEquiv (u := u) pivot).symm v).probeSlot =
      ⟨List.ofFn q.2.val, d.external, Prod.fst ∘ q.1 ∘ Fin.natAdd (d.pairs + d.pairs),
        Prod.snd ∘ q.1 ∘ Fin.natAdd (d.pairs + d.pairs)⟩ := by
  intro q
  rfl

private theorem external_positions_eq {q n : ℕ} (z : Fin (q + q) → JetLeg × Pt)
    (l : Fin n → JetLeg) (x : Fin n → Pt) :
    (Prod.snd ∘ jetKernelOneStepOccurrences z l x) ∘ Fin.natAdd (q + q) = x := by
  funext i
  exact congrArg Prod.snd (Fin.append_right z (fun i => (l i, x i)) i)

/-- The engineering and jet weights and the parent-only part of the
rooted branch product, including the complete signed Wick factor. -/
@[expose] noncomputable def rootedBranchFactor {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (κ b t τ : ℝ) (u : Pt) : ENNReal :=
  let p := ((rootedEquiv (u := u) pivot).symm v).probeSlot
  let q := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm v.2.2.2.2
  let addr := item5BranchAddressAt v.2.1 q v.2.2.1 v.2.2.2.1.1 v.2.2.2.1.2
  let l := Prod.fst ∘ q.1 ∘ Fin.natAdd (d.pairs + d.pairs)
  let x := Prod.snd ∘ q.1 ∘ Fin.natAdd (d.pairs + d.pairs)
  let M := addr.wickFactor (D := D) (fun k : Fin (j + 1) => X.history k.val)
    (fun k : Fin (j + 1) => Y.history k.val) (X.source j) (Y.source j)
    d.mask (X.paired j).value (Y.paired j).value l x
  let z := jetKernelOneStepOccurrences addr.2.2.1 l x
  let L := ∏ k, ENNReal.ofReal (Real.exp ((κ + τ) * conditionalRGScaledEdgeLength
    (infraredScale D.shell j) (wickLineSites addr.2.1.2.val (Prod.snd ∘ z) k).1
      (wickLineSites addr.2.1.2.val (Prod.snd ∘ z) k).2))
  (d.external.factorial : ENNReal)⁻¹ *
    ENNReal.ofReal (b ^ p.degree / p.degree.factorial *
      t ^ (-engineeringDimension p.degree p.word.length) * t ^ jetWordOrder p.legs) * (‖M‖ₑ * L)

/-- An original branch column is dominated by the complete signed Wick
factor times the product of the restored request masses. The tag
restriction assigns the required endpoint to a child of that same product.
Both inequalities keep the original recursive cutoff and exterior factorial. -/
theorem originalColumn_row_le_rootedRequest_products {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (u : Pt) (F : Item5Cutoff)
    {κ b t : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (ht : 0 < t) (τ : ℝ) (tags : Set (Option ℕ)) :
    let a₀ := (rootedEquiv (u := 0) pivot).symm v
    let a := (rootedEquiv (u := u) pivot).symm v
    ∀ w₀ : (childFamily X Y j d a₀).Ix,
      let w := cast (childFamily_Ix_eq_rootedRequest X Y j d pivot v 0) w₀
      let moved := fun i => rootedRequestEquiv X Y j d pivot v u i (w i)
      let q := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm v.2.2.2.2
      let addr := item5BranchAddressAt v.2.1 q v.2.2.1 v.2.2.2.1.1 v.2.2.2.1.2
      let l := Prod.fst ∘ q.1 ∘ Fin.natAdd (d.pairs + d.pairs)
      let x := Prod.snd ∘ q.1 ∘ Fin.natAdd (d.pairs + d.pairs)
      let s := infraredScale D.shell j
      let z := jetKernelOneStepOccurrences addr.2.2.1 l x
      let old := X.addressRemainder j
      let new := Y.addressRemainder j
      let marked := X.addressRemainderChange Y j
      let A (i : Fin (r + 2)) :=
        let R := rootedRequest X Y j d pivot v u i
        Item5ChildRequest.addressList old new marked R.1 R.2
      let V i := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
        (item5ChildSites d.family s (Prod.snd ∘ z) (anchor ∘ (List.ofFn q.2.val).get) addr.1 i)))
      let row keep := item5RelativeOccurrenceRow (X.sourceWickAddresses Y j false)
        (D.item5PositiveAddressTransport.wick X Y j false m) F
        (Item5AddressFamily.allSegmentsWeight D τ keep) κ b s t u
        (originalColumn X Y j d a₀ w₀)
      let factor := rootedBranchFactor X Y j d pivot v κ b t τ u
      let mass i keep :=
        V i * trimOccurrenceMass (A i) F (Item5AddressFamily.allSegmentsWeight D τ keep) 1 (moved i)
      row (fun _ => True) ≤ factor * (∏ i, mass i (fun _ => True)) ∧
      row (fun ts => ∃ k ∈ ts, k ∈ tags) ≤
        factor * ∑ k, ∏ i, mass i (fun ts => i = k → ∃ k ∈ ts, k ∈ tags) := by
  intro a₀ a w₀ w moved q addr l x s z old new marked A V row factor mass
  let p := a.probeSlot
  let h := addr.2.1
  let M := addr.wickFactor (D := D) (fun k : Fin (j + 1) => X.history k.val)
    (fun k : Fin (j + 1) => Y.history k.val) (X.source j) (Y.source j)
    d.mask (X.paired j).value (Y.paired j).value l x
  let L := ∏ k, ENNReal.ofReal (Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
    (wickLineSites h.2.val (Prod.snd ∘ z) k).1 (wickLineSites h.2.val (Prod.snd ∘ z) k).2))
  let w' := cast (childFamily_Ix_eq_rootedRequest X Y j d pivot v u).symm moved
  let U := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
    (wickSpatialSites s (Fin.append x (anchor ∘ (List.ofFn q.2.val).get)))))
  let links := item5WickLinks j h.2.val (Prod.snd ∘ z)
  let G := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True) [] links []
  let B := ((Item5AddressFamily.product A).scale M).withWickLinks links
  have hfam : childFamily X Y j d a = B := childFamily_eq_rootedProduct X Y j d pivot v u
  have hocc : HEq w' (show B.Ix from moved) := cast_heq _ _
  have hcover := congrArg (fun p : Item5RemainderSlot => ENNReal.ofReal
    (Real.exp (κ * wickSpatialLength (wickSpatialSites s p.endpointPositions))))
    (rooted_probeSlot_eq d pivot v u)
  have hgeo := @item5_sourceBranch_exp_mul_links_le (r + 1) d.pairs d.external D j
    d.family h (Prod.snd ∘ z) (List.ofFn q.2.val) addr.1 κ hκ τ
  have hx := @external_positions_eq d.pairs d.external addr.2.2.1 l x
  have hspatial : U * G ≤ (∏ i, V i) * L := by
    change ENNReal.ofReal (Real.exp (κ * wickSpatialLength
      (wickSpatialSites s (Fin.append ((Prod.snd ∘ z) ∘ Fin.natAdd (d.pairs + d.pairs))
        (anchor ∘ (List.ofFn q.2.val).get))))) * G ≤ (∏ i, V i) * L at hgeo
    rw [show (Prod.snd ∘ z) ∘ Fin.natAdd (d.pairs + d.pairs) = x from hx] at hgeo
    exact hgeo
  have hcover' : ENNReal.ofReal (Real.exp (κ * wickSpatialLength
      (wickSpatialSites s p.endpointPositions))) = U := hcover
  have hraw (keep : List (Option ℕ) → Prop) :
      row keep ≤ factor * ((∏ i, V i) * trimOccurrenceMass (Item5AddressFamily.product A)
        F (Item5AddressFamily.allSegmentsWeight D τ keep) 1 moved) := by
    let W := Item5AddressFamily.allSegmentsWeight D τ keep
    let P := trimOccurrenceMass (Item5AddressFamily.product A) F W 1 moved
    have hrow := originalColumn_row_le_rootedRequest_cover X Y j d pivot v u F W κ b s t hb ht w₀
    have hmass := Item5CenteredAddress.trimOccurrenceMass_eq_of_heq hfam F W U hocc
    have hfactor := Item5AddressFamily.trimOccurrenceMass_withWickLinks_scale D τ keep links
      M (Item5AddressFamily.product A) F U moved
    have hm : trimOccurrenceMass (childFamily X Y j d a) F W
        (ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s p.endpointPositions)))) w' =
        U * (G * ‖M‖ₑ * P) := by
      rw [hcover']
      exact hmass.trans hfactor
    let C := (d.external.factorial : ENNReal)⁻¹ *
      ENNReal.ofReal (b ^ p.degree / p.degree.factorial *
        t ^ (-engineeringDimension p.degree p.word.length) * t ^ jetWordOrder p.legs)
    have hm' : U * (G * ‖M‖ₑ * P) ≤ (‖M‖ₑ * L) * ((∏ i, V i) * P) := calc
      _ = (U * G) * (‖M‖ₑ * P) := by ac_rfl
      _ ≤ ((∏ i, V i) * L) * (‖M‖ₑ * P) := mul_le_mul_left hspatial _
      _ = _ := by ac_rfl
    have hresult := hrow.trans (mul_le_mul_right (hm.trans_le hm') C)
    rw [← mul_assoc] at hresult
    exact hresult
  constructor
  · have hprod := trimOccurrenceMass_product_all_eq D τ A F moved
    have hout := hraw (fun _ => True)
    dsimp only at hprod
    rw [hprod, ← Finset.prod_mul_distrib] at hout
    exact hout
  · let keep (ts : List (Option ℕ)) := ∃ u ∈ ts, u ∈ tags
    have hprod := Item5AddressFamily.trimOccurrenceMass_product_tagged_le D τ tags A F moved
    let P (k i : Fin (r + 2)) := trimOccurrenceMass (A i) F
      (Item5AddressFamily.allSegmentsWeight D τ (fun ts => i = k → keep ts)) 1 (moved i)
    have hmid := mul_le_mul_right (mul_le_mul_right hprod (∏ i, V i)) factor
    refine (hraw keep).trans (hmid.trans_eq ?_)
    apply congrArg (factor * ·)
    change (∏ i, V i) * (∑ k, ∏ i, P k i) = ∑ k, ∏ i, V i * P k i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => Finset.prod_mul_distrib.symm)

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
