-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedAddressMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchSpatial

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkJoin
import Mathlib.Tactic

/-! # Joined weights on the actual ordinary branch cutoff -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The outgoing joined weight and the current recorded links can be
paid by the children's joined weights and one current line weight at
rate `κ + τ`. Descendant link charges stay in the child masses. -/
theorem item5_ordinaryBranch_exp_mul_links_le {r q n : ℕ} (D : KernelChart) (j : ℕ)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (x : Fin (q + q + n) → Pt) {κ : ℝ} (hκ : 0 ≤ κ) (τ : ℝ) :
    let s := infraredScale D.shell j
    let child k := Real.exp (κ * wickSpatialLength
      (wickSpatialSites s (fun l => x ((a.words k).get l))))
    let line k := Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
      (wickLineSites h.2.val x k).1 (wickLineSites h.2.val x k).2)
    ENNReal.ofReal (Real.exp (κ * wickSpatialLength
      (wickSpatialSites s (x ∘ Fin.natAdd (q + q))))) *
      Item5AddressFamily.allSegmentsWeight D τ (fun _ => True) [] (item5WickLinks j h.2.val x) [] ≤
      (∏ k, ENNReal.ofReal (child k)) * ∏ k, ENNReal.ofReal (line k) := by
  intro s child line
  let e (k : Fin h.1.val.toList.length) := conditionalRGScaledEdgeLength s
    (wickLineSites h.2.val x k).1 (wickLineSites h.2.val x k).2
  let d (k : Fin (r + 1)) := wickSpatialLength
    (wickSpatialSites s (fun l => x ((a.words k).get l)))
  let L := wickSpatialLength (wickSpatialSites s (x ∘ Fin.natAdd (q + q)))
  have hs : 0 ≤ s := (div_pos D.shell.dStar.property (by positivity)).le
  have hjoin : L ≤ (∑ k, d k) + ∑ k, e k :=
    wickSpatialLength_external_le_of_history a h s hs x
  have hcast : Item5AddressFamily.allSegmentsWeight D τ (fun _ => True) []
      (item5WickLinks j h.2.val x) [] = ENNReal.ofReal (Real.exp (τ * ∑ k, e k)) := by
    simp only [Item5AddressFamily.allSegmentsWeight, ite_true, item5WickLinks, List.get_ofFn,
      List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact congrArg (fun y : ℝ => ENNReal.ofReal (Real.exp (τ * y)))
      ((finCongr List.length_ofFn).sum_comp e)
  rw [hcast, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _),
    ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simp only [← Real.exp_sum, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change κ * L + τ * ∑ k, e k ≤ (∑ k, κ * d k) + ∑ k, (κ + τ) * e k
  calc
    _ ≤ κ * ((∑ k, d k) + ∑ k, e k) + τ * ∑ k, e k :=
      add_le_add (mul_le_mul_of_nonneg_left hjoin hκ) le_rfl
    _ = _ := by simp only [mul_add, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

namespace Item5CenteredAddress

/-- The absolute mass at one original marked address factors on the
cutoff after grouping the signed Wick fibre. The unrestricted child
product is an equality. A prescribed endpoint is charged in the child
bearing that endpoint by `cutoffMass_tagged_le`. -/
theorem cutoffMass_marked_allSegments {r q n j : ℕ} {D : KernelChart}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}
    (addr : Item5CenteredAddress a e) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff) (τ : ℝ) :
    let z := jetKernelOneStepOccurrences addr.2.2.1 l x
    let links := item5WickLinks j addr.2.1.2.val (Prod.snd ∘ z)
    let A (i : Fin (r + 1)) :=
      let selected : Bool := match addr.2.2.2.2 with
        | .inl k => decide (i = k)
        | .inr _ => false
      let site := if j ≠ 0 ∧ subword e addr.1 i = [] ∧ selected = false then some j else none
      Item5ChildRequest.addressList old new marked site
        (addr.childRequests (D := D) H H' Γ Γ' mask l x i)
    let w := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
    (addr.addressChildren (D := D) H H' Γ Γ' mask g g' l x old new marked).cutoffMass F w =
      w [] links [] * ‖addr.wickFactor (D := D) H H' Γ Γ' mask g g' l x‖ₑ *
        ∏ i, (A i).cutoffMass F w := by
  intro z links A w
  change (((Item5AddressFamily.product A).scale
    (addr.wickFactor (D := D) H H' Γ Γ' mask g g' l x)).withWickLinks links).cutoffMass F w = _
  unfold w
  rw [Item5AddressFamily.cutoffMass_withWickLinks_allSegments, Item5AddressFamily.cutoffMass_scale,
    Item5AddressFamily.cutoffMass_product_allSegments, mul_assoc]

/-- On the same current history, the selected ordinary child of any
arity is precisely its masked, normalized earlier difference. The
restriction tests the descendants of that actual child. -/
theorem cutoffMass_ordinary_inheritedChild_eq {r q n j : ℕ} {D : KernelChart}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (addr : Item5CenteredAddress a []) (H H' : Hist j)
    (hh : H (Fin.last j) = H' (Fin.last j))
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (k : Fin (r + 1)) → (Fin (a.words k).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i : Fin (r + 1))
    (hi : addr.2.2.2.2 = .inl i)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) :
    let slot := addr.childSlot l x i
    ((Item5ChildRequest.addressList old new marked none
      (addr.childRequests (D := D) H H' Γ Γ' mask l x i))).cutoffMass F w =
      if addr.2.2.2.1 i (Finset.mem_univ i) = .regular ∧ mask i slot.legs then
        ‖(1 + KernelChart.z H)⁻¹ ^ (slot.degree / 2)‖ₑ * (marked slot).cutoffMass F w
      else 0 := by
  intro slot
  let normWeight := if addr.2.2.2.1 i (Finset.mem_univ i) = .regular ∧ mask i slot.legs then
    (1 + KernelChart.z H)⁻¹ ^ (slot.degree / 2) else 0
  let requests := [Item5ChildRequest.localTerm 0, .oldRemainder slot 0, .markedRemainder slot normWeight]
  have hRequests : addr.childRequests (D := D) H H' Γ Γ' mask l x i = requests :=
    addr.childRequests_ordinary_inherited H H' hh Γ Γ' mask l x i hi
  rw [hRequests, Item5ChildRequest.addressList, Item5AddressFamily.cutoffMass_bind]
  change (∑ k : Fin 3, (Item5ChildRequest.addressFamily old new marked none
    (requests.get k)).cutoffMass F w) = _
  have h0 : requests.get 0 = .localTerm 0 := rfl
  have h1 : requests.get 1 = .oldRemainder slot 0 := rfl
  have h2 : requests.get 2 = .markedRemainder slot normWeight := rfl
  rw [Fin.sum_univ_three, h0, h1, h2]
  simp only [Item5ChildRequest.addressFamily, Item5AddressFamily.cutoffMass_scale,
    enorm_zero, zero_mul, add_zero]
  have hzero : (Item5AddressFamily.single 0).cutoffMass F w = 0 := by
    simp [Item5AddressFamily.cutoffMass, Item5AddressFamily.single]
  rw [hzero, zero_add]
  unfold normWeight
  split_ifs <;> simp only [enorm_zero, zero_mul]

end Item5CenteredAddress

end TiltedIsing.Impl.RG.Packet3
