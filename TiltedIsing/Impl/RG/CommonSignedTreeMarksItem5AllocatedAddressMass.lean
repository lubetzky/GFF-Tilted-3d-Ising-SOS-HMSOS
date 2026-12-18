-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryPathMass

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-! # Finite products of allocated child address masses -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5AddressFamily

private theorem sum_get_eq {α : Type} (l : List α) (f : α → ℝ) :
    (∑ i : Fin l.length, f (l.get i)) = (l.map f).sum := by
  rw [← List.sum_ofFn]
  congr 1
  exact List.ofFn_getElem_eq_map l f

private theorem sum_flatten_map {α ι : Type} (l : List ι) (U : ι → List α) (f : α → ℝ) :
    ((l.map U).flatten.map f).sum = (l.map fun i => ((U i).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append, List.sum_cons,
      ih]

private theorem univ_sum_flatten_map {α ι : Type} [Fintype ι] (U : ι → List α) (f : α → ℝ) :
    (∑ l : Fin ((Finset.univ.toList.map U).flatten).length,
      f (((Finset.univ.toList.map U).flatten).get l)) =
      ∑ i, ∑ l : Fin (U i).length, f ((U i).get l) := by
  simp only [sum_get_eq]
  rw [sum_flatten_map, Finset.sum_map_toList]

private theorem allSegmentsWeight_product {ι : Type} [Fintype ι] (D : KernelChart) (τ : ℝ)
    (A : ι → Item5AddressFamily) (x : (i : ι) → (A i).Ix) :
    allSegmentsWeight D τ (fun _ => True) ((product A).ordinaryEndpoints x)
        ((product A).wickLinks x) ((product A).endpointLinks x) =
      ∏ i, allSegmentsWeight D τ (fun _ => True) ((A i).ordinaryEndpoints (x i))
        ((A i).wickLinks (x i)) ((A i).endpointLinks (x i)) := by
  simp only [allSegmentsWeight, ite_true, product]
  let L (e : Item5WickLink) :=
    conditionalRGScaledEdgeLength (infraredScale D.shell e.shell) e.black e.white
  let E (e : Pt × Pt) :=
    conditionalRGScaledEdgeLength (infraredScale D.shell 0) e.1 e.2
  let U i := (A i).wickLinks (x i)
  let V i := (A i).endpointLinks (x i)
  change ENNReal.ofReal (Real.exp (τ *
    ((∑ l : Fin ((Finset.univ.toList.map U).flatten).length,
      L (((Finset.univ.toList.map U).flatten).get l)) +
    ∑ l : Fin ((Finset.univ.toList.map V).flatten).length,
      E (((Finset.univ.toList.map V).flatten).get l)))) = _
  rw [univ_sum_flatten_map U L, univ_sum_flatten_map V E, ← Finset.sum_add_distrib, Finset.mul_sum,
    Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]

/-- After the complete signed coefficient at a fixed Wick label is
formed, the absolute child product on the common cutoff factors
exactly. Every descendant's recorded segments are still charged. -/
theorem cutoffMass_product_allSegments {ι : Type} [Fintype ι] (D : KernelChart) (τ : ℝ)
    (A : ι → Item5AddressFamily) (F : Item5Cutoff) :
    (product A).cutoffMass F (allSegmentsWeight D τ (fun _ => True)) =
      ∏ i, (A i).cutoffMass F (allSegmentsWeight D τ (fun _ => True)) := by
  let w := allSegmentsWeight D τ (fun _ => True)
  let f (i : ι) (u : (A i).Ix) :=
    ‖(A i).coefficient u‖ₑ * w ((A i).ordinaryEndpoints u) ((A i).wickLinks u) ((A i).endpointLinks u)
  change (∑ x ∈ Fintype.piFinset (fun i => (A i).select F),
    ‖∏ i, (A i).coefficient (x i)‖ₑ *
      w ((product A).ordinaryEndpoints x) ((product A).wickLinks x) ((product A).endpointLinks x)) =
    ∏ i, ∑ u ∈ (A i).select F, f i u
  rw [Finset.prod_univ_sum]
  apply Finset.sum_congr rfl
  intro x _
  calc
    _ = ‖∏ i, (A i).coefficient (x i)‖ₑ *
        ∏ i, w ((A i).ordinaryEndpoints (x i)) ((A i).wickLinks (x i)) ((A i).endpointLinks (x i)) :=
      congrArg (fun y => ‖∏ i, (A i).coefficient (x i)‖ₑ * y)
        (allSegmentsWeight_product D τ A x)
    _ = _ := by
      rw [← ofReal_norm, norm_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _),
        ← Finset.prod_mul_distrib]
      simp only [f, ofReal_norm]

private theorem tag_product_iff {ι : Type} [Fintype ι] (A : ι → Item5AddressFamily)
    (tags : Set (Option ℕ)) (x : (i : ι) → (A i).Ix) :
    (∃ u ∈ (product A).ordinaryEndpoints x, u ∈ tags) ↔
      ∃ i, ∃ u ∈ (A i).ordinaryEndpoints (x i), u ∈ tags := by
  simp only [product, List.mem_flatten, List.mem_map, Finset.mem_toList, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨u, ⟨xs, ⟨i, rfl⟩, hu⟩, ht⟩
    exact ⟨i, u, hu, ht⟩
  · rintro ⟨i, u, hu, ht⟩
    exact ⟨u, ⟨_, ⟨i, rfl⟩, hu⟩, ht⟩

/-- A product requiring an ordinary endpoint is bounded by the sum
over the child bearing that requirement. For each summand only that
child carries the restriction, with no division by its activity. -/
theorem cutoffMass_product_tagged_le {ι : Type} [Fintype ι] (D : KernelChart) (τ : ℝ)
    (tags : Set (Option ℕ)) (A : ι → Item5AddressFamily) (F : Item5Cutoff) :
    (product A).cutoffMass F (allSegmentsWeight D τ (fun ts => ∃ u ∈ ts, u ∈ tags)) ≤
      ∑ l, ∏ i, (A i).cutoffMass F (allSegmentsWeight D τ
        (fun ts => i = l → ∃ u ∈ ts, u ∈ tags)) := by
  let tag (ts : List (Option ℕ)) := ∃ u ∈ ts, u ∈ tags
  let w := allSegmentsWeight D τ (fun _ => True)
  let w' (l i : ι) := allSegmentsWeight D τ (fun ts => i = l → tag ts)
  let g (i : ι) (u : (A i).Ix) :=
    ‖(A i).coefficient u‖ₑ * w ((A i).ordinaryEndpoints u) ((A i).wickLinks u) ((A i).endpointLinks u)
  let f (l i : ι) (u : (A i).Ix) :=
    ‖(A i).coefficient u‖ₑ * w' l i ((A i).ordinaryEndpoints u)
      ((A i).wickLinks u) ((A i).endpointLinks u)
  let P := Fintype.piFinset (fun i => (A i).select F)
  change (∑ x ∈ P, ‖∏ i, (A i).coefficient (x i)‖ₑ *
    allSegmentsWeight D τ tag ((product A).ordinaryEndpoints x)
      ((product A).wickLinks x) ((product A).endpointLinks x)) ≤
    ∑ l, ∏ i, ∑ u ∈ (A i).select F, f l i u
  simp_rw [Finset.prod_univ_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  by_cases h : tag ((product A).ordinaryEndpoints x)
  · obtain ⟨l, hl⟩ := (tag_product_iff A tags x).mp h
    have hw : allSegmentsWeight D τ tag ((product A).ordinaryEndpoints x)
        ((product A).wickLinks x) ((product A).endpointLinks x) =
      w ((product A).ordinaryEndpoints x) ((product A).wickLinks x) ((product A).endpointLinks x) := by
      simp only [allSegmentsWeight, h, w, ite_true]
    have hProduct :
        ‖∏ i, (A i).coefficient (x i)‖ₑ *
          allSegmentsWeight D τ tag ((product A).ordinaryEndpoints x) ((product A).wickLinks x)
            ((product A).endpointLinks x) = ∏ i, g i (x i) := by
      calc
        _ = ‖∏ i, (A i).coefficient (x i)‖ₑ *
            ∏ i, w ((A i).ordinaryEndpoints (x i)) ((A i).wickLinks (x i)) ((A i).endpointLinks (x i)) :=
          congrArg (fun y => ‖∏ i, (A i).coefficient (x i)‖ₑ * y)
            (hw.trans (allSegmentsWeight_product D τ A x))
        _ = _ := by
          rw [← ofReal_norm, norm_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _),
            ← Finset.prod_mul_distrib]
          simp only [g, ofReal_norm]
    have he : ∏ i, g i (x i) = ∏ i, f l i (x i) := by
      apply Finset.prod_congr rfl
      intro i _
      have ht : i = l → tag ((A i).ordinaryEndpoints (x i)) := fun he => he.symm ▸ hl
      have hWeight : w' l i ((A i).ordinaryEndpoints (x i)) ((A i).wickLinks (x i))
          ((A i).endpointLinks (x i)) =
        w ((A i).ordinaryEndpoints (x i)) ((A i).wickLinks (x i)) ((A i).endpointLinks (x i)) := by
        unfold w' w allSegmentsWeight
        rw [ite_eq_left ht, ite_eq_left True.intro]
      exact congrArg (fun z => ‖(A i).coefficient (x i)‖ₑ * z) hWeight.symm
    exact (hProduct.trans he).le.trans
      (Finset.single_le_sum (f := fun k => ∏ i, f k i (x i))
        (fun _ _ => bot_le) (Finset.mem_univ l))
  · simp only [allSegmentsWeight, h, ite_false, mul_zero, zero_le]

/-- The current Wick lines multiply the charge of the descendant
segments. The ordinary endpoint test stays on the same descendants. -/
theorem cutoffMass_withWickLinks_allSegments (D : KernelChart) (τ : ℝ)
    (tag : List (Option ℕ) → Prop) (lines : List Item5WickLink)
    (A : Item5AddressFamily) (F : Item5Cutoff) :
    (A.withWickLinks lines).cutoffMass F (allSegmentsWeight D τ tag) =
      allSegmentsWeight D τ (fun _ => True) [] lines [] *
        A.cutoffMass F (allSegmentsWeight D τ tag) := by
  let L (e : Item5WickLink) :=
    conditionalRGScaledEdgeLength (infraredScale D.shell e.shell) e.black e.white
  have hSplit (ts : List (Option ℕ)) (ls : List Item5WickLink) (es : List (Pt × Pt)) :
      allSegmentsWeight D τ tag ts (lines ++ ls) es =
        allSegmentsWeight D τ (fun _ => True) [] lines [] * allSegmentsWeight D τ tag ts ls es := by
    by_cases ht : tag ts
    · simp only [allSegmentsWeight, ht, ite_true]
      change ENNReal.ofReal (Real.exp (τ * ((∑ i : Fin (lines ++ ls).length,
        L ((lines ++ ls).get i)) + _))) = _
      rw [sum_get_eq _ L, List.map_append, List.sum_append, ← sum_get_eq lines L, ← sum_get_eq ls L]
      have hEmpty (f : Fin ([] : List (Pt × Pt)).length → ℝ) : ∑ i, f i = 0 :=
        Finset.sum_eq_zero (fun i _ => Fin.elim0 i)
      rw [hEmpty, add_zero, add_assoc, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    · simp only [allSegmentsWeight, ht, ite_false, mul_zero]
  simp only [cutoffMass, withWickLinks, hSplit, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ac_rfl

end TiltedIsing.Impl.RG.Packet3.Item5AddressFamily

namespace TiltedIsing.Impl.RG.Packet3

/-- On one complete signed Wick address, the required second activity
is assigned to an actual allocated child. The coefficient outside the
child product is the signed Wick factor, with its allocation and field
factorials and with all sine displacements already summed. -/
theorem Item5CenteredAddress.cutoffMass_tagged_le
    {r q n j : ℕ} {D : KernelChart}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}
    (addr : Item5CenteredAddress a e) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff) (τ : ℝ) (tags : Set (Option ℕ)) :
    let z := jetKernelOneStepOccurrences addr.2.2.1 l x
    let links := item5WickLinks j addr.2.1.2.val (Prod.snd ∘ z)
    let A (i : Fin (r + 1)) :=
      let selected : Bool := match addr.2.2.2.2 with
        | .inl k => decide (i = k)
        | .inr _ => false
      let site := if j ≠ 0 ∧ subword e addr.1 i = [] ∧ selected = false then some j else none
      Item5ChildRequest.addressList old new marked site
        (addr.childRequests (D := D) H H' Γ Γ' mask l x i)
    let w := Item5AddressFamily.allSegmentsWeight D τ
    (addr.addressChildren (D := D) H H' Γ Γ' mask g g' l x old new marked).cutoffMass
        F (w (fun ts => ∃ u ∈ ts, u ∈ tags)) ≤
      w (fun _ => True) [] links [] *
        ‖addr.wickFactor (D := D) H H' Γ Γ' mask g g' l x‖ₑ *
        ∑ k, ∏ i, (A i).cutoffMass F (w (fun ts => i = k → ∃ u ∈ ts, u ∈ tags)) := by
  intro z links A w
  rw [addressChildren, Item5AddressFamily.cutoffMass_withWickLinks_allSegments,
    Item5AddressFamily.cutoffMass_scale, ← mul_assoc]
  exact mul_le_mul_right (Item5AddressFamily.cutoffMass_product_tagged_le D τ tags A F) _

/-- At an unchanged complete Wick address the mass of the actual
allocated children is an exact product, with the current Wick links
priced separately at the current shell. -/
theorem Item5CenteredUnmarkedAddress.cutoffMass_allSegments
    {r q n j : ℕ} {D : KernelChart}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}
    (addr : Item5CenteredUnmarkedAddress a e) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (earlier : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff) (τ : ℝ) :
    let z := jetKernelOneStepOccurrences addr.2.2.1 l x
    let links := item5WickLinks j addr.2.1.2.val (Prod.snd ∘ z)
    let A (i : Fin (r + 1)) :=
      let site := if j ≠ 0 ∧ subword e addr.1 i = [] then some j else none
      Item5ChildRequest.addressList earlier (fun _ => .single 0) (fun _ => .single 0) site
        (addr.childRequests (D := D) H Γ mask l x i)
    let w := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
    (addr.addressChildren (D := D) H Γ mask g l x earlier).cutoffMass F w =
      w [] links [] * ‖addr.wickFactor (D := D) H Γ mask g l x‖ₑ *
        ∏ i, (A i).cutoffMass F w := by
  intro z links A w
  change (((Item5AddressFamily.product A).scale
    (addr.wickFactor (D := D) H Γ mask g l x)).withWickLinks links).cutoffMass F w = _
  unfold w
  rw [Item5AddressFamily.cutoffMass_withWickLinks_allSegments, Item5AddressFamily.cutoffMass_scale,
    Item5AddressFamily.cutoffMass_product_allSegments, mul_assoc]

end TiltedIsing.Impl.RG.Packet3
