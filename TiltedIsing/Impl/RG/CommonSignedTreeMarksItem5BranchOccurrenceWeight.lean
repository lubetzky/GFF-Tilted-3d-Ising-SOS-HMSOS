-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveBranchWeight
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimCanonical

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedAddressMass
import Mathlib.Tactic

/-! # Joined branch weights before summing recursive occurrences -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open Item5RemainderSlot (trimOccurrenceMass)

namespace Item5AddressFamily

/-- Keep each selected child occurrence while assigning the required
tag to a child that actually bears it. Every descendant segment is
paid in that child's mass. -/
theorem trimOccurrenceMass_product_tagged_le {ι : Type} [Fintype ι] (D : KernelChart) (τ : ℝ)
    (tags : Set (Option ℕ)) (A : ι → Item5AddressFamily) (F : Item5Cutoff)
    (x : (i : ι) → (A i).Ix) :
    trimOccurrenceMass (product A) F (allSegmentsWeight D τ (fun ts => ∃ u ∈ ts, u ∈ tags))
        1 x ≤
      ∑ l, ∏ i, trimOccurrenceMass (A i) F
        (allSegmentsWeight D τ (fun ts => i = l → ∃ u ∈ ts, u ∈ tags)) 1 (x i) := by
  let tag (ts : List (Option ℕ)) := ∃ u ∈ ts, u ∈ tags
  have hsel (h : x ∈ (product A).select F) (i : ι) : x i ∈ (A i).select F :=
    Fintype.mem_piFinset.mp (show x ∈ Fintype.piFinset (fun i => (A i).select F) from h) i
  by_cases hx : x ∈ (product A).select F
  · by_cases ht : tag ((product A).ordinaryEndpoints x)
    · obtain ⟨l, hl⟩ := (tag_product_iff A tags x).mp ht
      let w := allSegmentsWeight D τ (fun _ => True)
      have hw : allSegmentsWeight D τ tag ((product A).ordinaryEndpoints x)
          ((product A).wickLinks x) ((product A).endpointLinks x) =
          ∏ i, w ((A i).ordinaryEndpoints (x i)) ((A i).wickLinks (x i)) ((A i).endpointLinks (x i)) := by
        have h := allSegmentsWeight_product D τ A x
        simpa only [allSegmentsWeight, ht, ite_true, w] using h
      have he (i : ι) : trimOccurrenceMass (A i) F
          (allSegmentsWeight D τ (fun ts => i = l → tag ts)) 1 (x i) =
            ‖(A i).coefficient (x i)‖ₑ *
              w ((A i).ordinaryEndpoints (x i)) ((A i).wickLinks (x i)) ((A i).endpointLinks (x i)) := by
        have hi : i = l → tag ((A i).ordinaryEndpoints (x i)) := fun he => he.symm ▸ hl
        have hw' : allSegmentsWeight D τ (fun ts => i = l → tag ts)
            ((A i).ordinaryEndpoints (x i)) ((A i).wickLinks (x i)) ((A i).endpointLinks (x i)) =
              w ((A i).ordinaryEndpoints (x i)) ((A i).wickLinks (x i)) ((A i).endpointLinks (x i)) :=
          (ite_eq_left hi).trans (ite_eq_left True.intro).symm
        exact (ite_eq_left (hsel hx i)).trans ((one_mul _).trans (congrArg (‖(A i).coefficient (x i)‖ₑ * ·) hw'))
      let f (l i : ι) := trimOccurrenceMass (A i) F
        (allSegmentsWeight D τ (fun ts => i = l → tag ts)) 1 (x i)
      change _ ≤ ∑ k, ∏ i, f k i
      refine le_trans ?_ (Finset.single_le_sum (f := fun k => ∏ i, f k i)
        (fun _ _ => bot_le) (Finset.mem_univ l))
      calc
        _ = ‖∏ i, (A i).coefficient (x i)‖ₑ * allSegmentsWeight D τ tag
            ((product A).ordinaryEndpoints x) ((product A).wickLinks x) ((product A).endpointLinks x) :=
          (ite_eq_left hx).trans (one_mul _)
        _ = ∏ i, ‖(A i).coefficient (x i)‖ₑ *
            w ((A i).ordinaryEndpoints (x i)) ((A i).wickLinks (x i)) ((A i).endpointLinks (x i)) := by
          rw [hw, ← ofReal_norm, norm_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _),
            ← Finset.prod_mul_distrib]
          simp only [ofReal_norm]
        _ ≤ _ := (Finset.prod_congr rfl fun i _ => (he i).symm).le
    · have hz : allSegmentsWeight D τ tag ((product A).ordinaryEndpoints x)
          ((product A).wickLinks x) ((product A).endpointLinks x) = 0 := ite_eq_right ht
      have he : trimOccurrenceMass (product A) F (allSegmentsWeight D τ tag) 1 x = 0 :=
        (ite_eq_left hx).trans (by rw [hz, mul_zero, mul_zero])
      exact he.trans_le zero_le
  · have hzero : trimOccurrenceMass (product A) F (allSegmentsWeight D τ tag) 1 x = 0 := ite_eq_right hx
    exact hzero.trans_le zero_le

/-- Appending the current Wick lines multiplies the selected occurrence's
weight by the current line charge, regardless of where its tag lies. -/
theorem trimOccurrenceMass_withWickLinks_scale (D : KernelChart) (τ : ℝ)
    (tag : List (Option ℕ) → Prop) (ls : List Item5WickLink) (c : ℂ)
    (A : Item5AddressFamily) (F : Item5Cutoff) (W : ENNReal) (i : A.Ix) :
    trimOccurrenceMass ((A.scale c).withWickLinks ls) F (allSegmentsWeight D τ tag) W i =
      W * (allSegmentsWeight D τ (fun _ => True) [] ls [] * ‖c‖ₑ *
        trimOccurrenceMass A F (allSegmentsWeight D τ tag) 1 i) := by
  let L (e : Item5WickLink) :=
    conditionalRGScaledEdgeLength (infraredScale D.shell e.shell) e.black e.white
  have hsplit (ts : List (Option ℕ)) (ws : List Item5WickLink) (es : List (Pt × Pt)) :
      allSegmentsWeight D τ tag ts (ls ++ ws) es =
        allSegmentsWeight D τ (fun _ => True) [] ls [] * allSegmentsWeight D τ tag ts ws es := by
    by_cases ht : tag ts
    · simp only [allSegmentsWeight, ht, ite_true]
      change ENNReal.ofReal (Real.exp (τ * ((∑ i : Fin (ls ++ ws).length,
        L ((ls ++ ws).get i)) + _))) = _
      rw [sum_get_eq _ L, List.map_append, List.sum_append, ← sum_get_eq ls L, ← sum_get_eq ws L]
      have hEmpty (f : Fin ([] : List (Pt × Pt)).length → ℝ) : ∑ i, f i = 0 :=
        Finset.sum_eq_zero (fun i _ => Fin.elim0 i)
      rw [hEmpty, add_zero, add_assoc, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    · simp only [allSegmentsWeight, ht, ite_false, mul_zero]
  by_cases hi : i ∈ A.select F
  · have he : trimOccurrenceMass A F (allSegmentsWeight D τ tag) 1 i =
        ‖A.coefficient i‖ₑ * allSegmentsWeight D τ tag
          (A.ordinaryEndpoints i) (A.wickLinks i) (A.endpointLinks i) :=
      (ite_eq_left hi).trans (one_mul _)
    calc
      _ = W * (‖c * A.coefficient i‖ₑ * allSegmentsWeight D τ tag
          (A.ordinaryEndpoints i) (ls ++ A.wickLinks i) (A.endpointLinks i)) := ite_eq_left hi
      _ = _ := by rw [he, enorm_mul, hsplit]; ac_rfl
  · have he : trimOccurrenceMass A F (allSegmentsWeight D τ tag) 1 i = 0 := ite_eq_right hi
    exact (ite_eq_right hi).trans (by rw [he, mul_zero, mul_zero])

end Item5AddressFamily

/-- The same joined-cover estimate as the finite branch sum, applied
before summing its actual ordered recursive occurrences. Price the
current lines at rate `κ + τ` and each descendant occurrence once. -/
theorem Item5CenteredAddress.trimOccurrenceMass_sourceBranch_tagged_le
    {r q n j : ℕ} {D : KernelChart}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}
    (addr : Item5CenteredAddress a e) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff) {κ : ℝ} (hκ : 0 ≤ κ) (τ : ℝ) (tags : Set (Option ℕ)) :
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
    let w := Item5AddressFamily.allSegmentsWeight D τ
    ∀ v : (i : Fin (r + 1)) → (A i).Ix,
      trimOccurrenceMass (addr.addressChildren (D := D) H H' Γ Γ' mask g g' l x old new marked)
        F (w (fun ts => ∃ u ∈ ts, u ∈ tags))
        (ENNReal.ofReal (Real.exp (κ * wickSpatialLength
          (wickSpatialSites s (Fin.append x (anchor ∘ e.get)))))) v ≤
      (‖addr.wickFactor (D := D) H H' Γ Γ' mask g g' l x‖ₑ *
        ∏ k, ENNReal.ofReal (Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
          (wickLineSites h.2.val (Prod.snd ∘ z) k).1
          (wickLineSites h.2.val (Prod.snd ∘ z) k).2))) *
        ∑ k, ∏ i, ENNReal.ofReal (Real.exp (κ * wickSpatialLength
          (item5ChildSites a s (Prod.snd ∘ z) (anchor ∘ e.get) addr.1 i))) *
            trimOccurrenceMass (A i) F (w (fun ts => i = k → ∃ u ∈ ts, u ∈ tags)) 1 (v i) := by
  intro s z h A w v
  let L := ‖addr.wickFactor (D := D) H H' Γ Γ' mask g g' l x‖ₑ
  let U := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
    (wickSpatialSites s (Fin.append x (anchor ∘ e.get)))))
  let links := item5WickLinks j h.2.val (Prod.snd ∘ z)
  let Q := w (fun _ => True) [] links []
  let W := ∏ k, ENNReal.ofReal (Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
    (wickLineSites h.2.val (Prod.snd ∘ z) k).1 (wickLineSites h.2.val (Prod.snd ∘ z) k).2))
  let V i := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
    (item5ChildSites a s (Prod.snd ∘ z) (anchor ∘ e.get) addr.1 i)))
  let tag (ts : List (Option ℕ)) := ∃ u ∈ ts, u ∈ tags
  let P k i := trimOccurrenceMass (A i) F (w (fun ts => i = k → tag ts)) 1 (v i)
  have hx : (Prod.snd ∘ z) ∘ Fin.natAdd (q + q) = x := by
    funext k
    simp only [z, Function.comp_apply, jetKernelOneStepOccurrences, Fin.append_right]
  have hgeom := item5_sourceBranch_exp_mul_links_le D j a h (Prod.snd ∘ z) e addr.1 hκ τ
  dsimp only at hgeom
  rw [hx] at hgeom
  change trimOccurrenceMass (((Item5AddressFamily.product A).scale
    (addr.wickFactor (D := D) H H' Γ Γ' mask g g' l x)).withWickLinks links) F (w tag) U v ≤
      (L * W) * ∑ k, ∏ i, V i * P k i
  calc
    _ = U * (Q * L * trimOccurrenceMass (Item5AddressFamily.product A) F (w tag) 1 v) :=
      Item5AddressFamily.trimOccurrenceMass_withWickLinks_scale D τ tag links
        (addr.wickFactor (D := D) H H' Γ Γ' mask g g' l x) (Item5AddressFamily.product A) F U v
    _ ≤ U * (Q * L * ∑ k, ∏ i, P k i) :=
      mul_le_mul_right (mul_le_mul_right
        (Item5AddressFamily.trimOccurrenceMass_product_tagged_le D τ tags A F v) _) _
    _ = (U * Q) * (L * ∑ k, ∏ i, P k i) := by ac_rfl
    _ ≤ ((∏ i, V i) * W) * (L * ∑ k, ∏ i, P k i) := mul_le_mul_left hgeom _
    _ = _ := by
      have hprod (k : Fin (r + 1)) : (∏ i, V i * P k i) =
          (∏ i, V i) * ∏ i, P k i := Finset.prod_mul_distrib
      simp_rw [hprod, ← Finset.mul_sum]
      ac_rfl

end TiltedIsing.Impl.RG.Packet3
