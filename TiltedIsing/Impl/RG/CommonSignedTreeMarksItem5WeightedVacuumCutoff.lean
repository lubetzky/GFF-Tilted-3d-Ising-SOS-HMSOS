-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WeightedScalarProjection
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveBranchWeight

/-! # Complete vacuum rows on the original weighted scalar cutoff -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

variable {D : KernelChart}

open Item5AddressFamily (allSegmentsWeight)

open Classical in
private theorem cutoffMass_sourceBranch_untagged_le {r q n j : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}
    (addr : Item5CenteredAddress a e) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff) {κ : ℝ} (hκ : 0 ≤ κ) (τ : ℝ) :
    let s := infraredScale D.shell j
    let z := jetKernelOneStepOccurrences addr.2.2.1 l x
    let h := addr.2.1
    let A (i : Fin (r + 1)) :=
      let selected : Bool := match addr.2.2.2.2 with
        | .inl k => decide (i = k)
        | .inr _ => false
      let site := if j ≠ 0 ∧ subword e addr.1 i = [] ∧ selected = false then some j else none
      Item5ChildRequest.addressList old new marked site
        (addr.childRequests (D := D) H H' Γ Γ' mask l x i)
    let w := allSegmentsWeight D τ (fun _ => True)
    ENNReal.ofReal (Real.exp (κ * wickSpatialLength
      (wickSpatialSites s (Fin.append x (anchor ∘ e.get))))) *
      (addr.addressChildren (D := D) H H' Γ Γ' mask g g' l x old new marked).cutoffMass F w ≤
      (‖addr.wickFactor (D := D) H H' Γ Γ' mask g g' l x‖ₑ *
        ∏ k, ENNReal.ofReal (Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
          (wickLineSites h.2.val (Prod.snd ∘ z) k).1
          (wickLineSites h.2.val (Prod.snd ∘ z) k).2))) *
        ∏ i, ENNReal.ofReal (Real.exp (κ * wickSpatialLength
          (item5ChildSites a s (Prod.snd ∘ z) (anchor ∘ e.get) addr.1 i))) * (A i).cutoffMass F w := by
  intro s z h A w
  let U := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
    (wickSpatialSites s (Fin.append x (anchor ∘ e.get)))))
  let Q := w [] (item5WickLinks j h.2.val (Prod.snd ∘ z)) []
  let L := ‖addr.wickFactor (D := D) H H' Γ Γ' mask g g' l x‖ₑ
  let W := ∏ k, ENNReal.ofReal (Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
    (wickLineSites h.2.val (Prod.snd ∘ z) k).1 (wickLineSites h.2.val (Prod.snd ∘ z) k).2))
  let V i := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
    (item5ChildSites a s (Prod.snd ∘ z) (anchor ∘ e.get) addr.1 i)))
  let P i := (A i).cutoffMass F w
  have hx : (Prod.snd ∘ z) ∘ Fin.natAdd (q + q) = x := by
    funext k
    simp only [z, Function.comp_apply, jetKernelOneStepOccurrences, Fin.append_right]
  have hgeom := item5_sourceBranch_exp_mul_links_le D j a h (Prod.snd ∘ z) e addr.1 hκ τ
  dsimp only at hgeom
  rw [hx] at hgeom
  have hg : U * Q ≤ (∏ i, V i) * W := hgeom
  have hmass := addr.cutoffMass_marked_allSegments (D := D) H H' Γ Γ' mask g g' l x old new marked F τ
  change U * _ ≤ (L * W) * ∏ i, V i * P i
  rw [hmass, Finset.prod_mul_distrib]
  calc
    U * (Q * L * ∏ i, P i) = (U * Q) * (L * ∏ i, P i) := by ac_rfl
    _ ≤ ((∏ i, V i) * W) * (L * ∏ i, P i) := mul_le_mul_left hg _
    _ = _ := by ac_rfl

open Classical in
/-- Complete signed parent factor times the allocated child masses.
A tagged row sums the children that could supply the ordinary tag. -/
@[expose] noncomputable def Item5CenteredAddress.weightedCutoffProduct {r q n j : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}
    (addr : Item5CenteredAddress a e) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff) (κ τ : ℝ) (tag : Bool) (tags : Set (Option ℕ)) : ENNReal :=
  let s := infraredScale D.shell j
  let z := jetKernelOneStepOccurrences addr.2.2.1 l x
  let child (i : Fin (r + 1)) :=
    let selected : Bool := match addr.2.2.2.2 with
      | .inl k => decide (i = k)
      | .inr _ => false
    let site := if j ≠ 0 ∧ subword e addr.1 i = [] ∧ selected = false then some j else none
    Item5ChildRequest.addressList old new marked site
      (addr.childRequests (D := D) H H' Γ Γ' mask l x i)
  let mass i keep :=
    ENNReal.ofReal (Real.exp (κ * wickSpatialLength
      (item5ChildSites a s (Prod.snd ∘ z) (anchor ∘ e.get) addr.1 i))) *
        (child i).cutoffMass F (allSegmentsWeight D τ keep)
  (‖addr.wickFactor (D := D) H H' Γ Γ' mask g g' l x‖ₑ *
    ∏ k, ENNReal.ofReal (Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
      (wickLineSites addr.2.1.2.val (Prod.snd ∘ z) k).1
      (wickLineSites addr.2.1.2.val (Prod.snd ∘ z) k).2))) *
    (if tag then ∑ k, ∏ i, mass i (fun ts => i = k → ∃ u ∈ ts, u ∈ tags)
      else ∏ i, mass i (fun _ => True))

open Classical in
private theorem cutoffMass_le_weightedCutoffProduct {r q n j : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}
    (addr : Item5CenteredAddress a e) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff) {κ : ℝ} (hκ : 0 ≤ κ) (τ : ℝ) (tag : Bool) (tags : Set (Option ℕ)) :
    let keep (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
    ENNReal.ofReal (Real.exp (κ * wickSpatialLength
      (wickSpatialSites (infraredScale D.shell j) (Fin.append x (anchor ∘ e.get))))) *
      (addr.addressChildren (D := D) H H' Γ Γ' mask g g' l x old new marked).cutoffMass
        F (allSegmentsWeight D τ keep) ≤
      addr.weightedCutoffProduct (D := D) H H' Γ Γ' mask g g' l x old new marked F κ τ tag tags := by
  intro keep
  cases tag
  · have hm := cutoffMass_sourceBranch_untagged_le (D := D) addr H H' Γ Γ' mask g g' l x
      old new marked F hκ τ
    simp only [Item5CenteredAddress.weightedCutoffProduct, keep, Bool.false_eq_true,
      false_implies, ite_false]
    convert hm using 1
    congr 1
  · have hm := addr.cutoffMass_sourceBranch_tagged_le (D := D) H H' Γ Γ' mask g g' l x
      old new marked F hκ τ tags
    simp only [Item5CenteredAddress.weightedCutoffProduct, keep, true_implies, ite_true]
    convert hm using 1

namespace Item5Observation

/-- Retain the allowed input components of every allocated child,
independently of the cutoff on its center. -/
@[expose] def vacuumComponentsSelected (D : KernelChart) (j : ℕ) (e : PosWord)
    (v : Item5VacuumRootAddress (e.1 :: e.2)) : Prop :=
  ∀ i, v.2.2.2.2.1 i (Finset.mem_univ i) ∈
    Item5CenteredState.selection D j (subword (e.1 :: e.2) v.2.1 i)

open Classical in
/-- The positive majorant for one actual source-pinned vacuum address.
The signed factor uses the original complete row before its modulus. -/
@[expose] noncomputable def weightedVacuumRow (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (F : Item5Cutoff) (κ τ : ℝ) (tag : Bool) (tags : Set (Option ℕ))
    (e : PosWord) (v : Item5VacuumRootAddress (e.1 :: e.2)) : ENNReal :=
  let d := v.1.2
  let H : Hist j := fun i => X.history i.val
  let H' : Hist j := fun i => Y.history i.val
  if vacuumComponentsSelected D j e v then
    v.2.weightedCutoffProduct (D := D) H H' (X.source j) (Y.source j) d.mask
      (X.paired j).value (Y.paired j).value
      (fun i => (Fin.cast d.vacuum i).elim0) (fun i => (Fin.cast d.vacuum i).elim0)
      (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j)
      F κ τ tag tags
  else 0

/-- Compare a complete vacuum address to the actual child request
products on the common cutoff, keeping the sibling and allocation
normalizations inside the signed parent factor. -/
theorem cutoffMass_vacuumAddr_le_weightedVacuumRow_of_selected (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (F : Item5Cutoff) {κ : ℝ} (hκ : 0 ≤ κ) (τ : ℝ) (tag : Bool) (tags : Set (Option ℕ))
    (e : PosWord) (v : Item5VacuumRootAddress (e.1 :: e.2))
    (hv : vacuumComponentsSelected D j e v) :
    let s := infraredScale D.shell j
    let d := v.1.2
    let addr := v.2
    let H : Hist j := fun i => X.history i.val
    let H' : Hist j := fun i => Y.history i.val
    let l := fun i => (Fin.cast d.vacuum i).elim0
    let x := fun i => (Fin.cast d.vacuum i).elim0
    let g := (X.paired j).value
    let g' := (Y.paired j).value
    let keep (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
    ENNReal.ofReal (Real.exp (κ * wickSpatialLength
      (wickSpatialSites s (Fin.append x (anchor ∘ (e.1 :: e.2).get))))) *
      (addr.addressChildren (D := D) H H' (X.source j) (Y.source j) d.mask g g' l x
        (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j)).cutoffMass
        F (allSegmentsWeight D τ keep) ≤ weightedVacuumRow X Y j F κ τ tag tags e v := by
  intro s d addr H H' l x g g' keep
  rw [weightedVacuumRow, ite_eq_left hv]
  exact cutoffMass_le_weightedCutoffProduct (D := D) addr H H' (X.source j) (Y.source j)
    d.mask g g' l x (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j)
    F hκ τ tag tags

end Item5Observation

end TiltedIsing.Impl.RG.Packet3
