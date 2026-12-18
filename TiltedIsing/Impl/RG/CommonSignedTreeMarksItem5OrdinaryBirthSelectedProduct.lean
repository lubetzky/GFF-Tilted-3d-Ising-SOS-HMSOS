-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthSelected
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryRelativeBranch

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchCutoff
import Mathlib.Tactic

/-! # Recenter the selected-child contribution at an ordinary primitive birth -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3

open Item5BranchPlacementLabel (emptyBirthRelativeMass)

private theorem cutoffMass_ordinaryBirthSibling_eq
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) {j r q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (c : Fin (r + 1) → Item5InputComponent) (k i : Fin (r + 1)) (hi : i ≠ k)
    (z : Fin (q + q + n) → JetLeg × Pt)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) :
    let P := if i < k then Y else X
    let addr := Item5CenteredAddress.ordinaryInheritedAt h c k z
    let H : Hist j := fun u => X.history u.val
    let K : Hist j := fun u => Y.history u.val
    let l := Prod.fst ∘ z ∘ Fin.natAdd (q + q)
    let x := Prod.snd ∘ z ∘ Fin.natAdd (q + q)
    (Item5ChildRequest.addressList (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j) (some j)
      (addr.childRequests (D := D) H K (X.source j) (Y.source j) mask l x i)).cutoffMass
      F (Item5AddressFamily.allSegmentsWeight D τ keep) =
      P.ordinaryInheritedChildMass P j F τ keep a mask c k i z := by
  intro P addr H K l x
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  let slot := addr.childSlot l x i
  let pos := jetKernelOneStepOccurrences addr.2.2.1 l x
  let v (G : Hist j) Γ :=
    (Item5CenteredState.localState D).childPart G Γ slot.word (c i) a mask i pos (.inr ())
  let g (G : Hist j) : ℂ := if c i = .regular ∧ mask i slot.legs then
    (1 + KernelChart.z G)⁻¹ ^ (slot.degree / 2) else 0
  have requests (G G' : Hist j) Γ Γ' :
      addr.childRequests (D := D) G G' Γ Γ' mask l x i =
        if i < k then [.localTerm (v G' Γ'), .newRemainder slot (g G')]
        else [.localTerm (v G Γ), .oldRemainder slot (g G)] := by
    simp only [Item5CenteredAddress.childRequests,
      show addr.2.2.2.2 = .inl k from rfl, hi, ite_false]
    rfl
  have same (P Q R U V W : Item5RemainderSlot → Item5AddressFamily)
      (req : Item5ChildRequest) (v : ℂ)
      (he : Item5ChildRequest.addressFamily P Q R (some j) req =
        Item5ChildRequest.addressFamily U V W (some j) req) :
      (Item5ChildRequest.addressList P Q R (some j) [.localTerm v, req]).cutoffMass F w =
        (Item5ChildRequest.addressList U V W (some j) [.localTerm v, req]).cutoffMass F w := by
    simp only [Item5ChildRequest.addressList, Item5AddressFamily.cutoffMass_bind]
    change (∑ u : Fin 2, _) = ∑ u : Fin 2, _
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    change _ + (Item5ChildRequest.addressFamily P Q R (some j) req).cutoffMass F w =
      _ + (Item5ChildRequest.addressFamily U V W (some j) req).cutoffMass F w
    rw [he]
    rfl
  change _ = P.ordinaryInheritedChildMass P j F τ keep a mask c k i z
  by_cases hlt : i < k
  · have hd := Item5CenteredAddress.cutoffMass_ordinaryInheritedChild_eq (j := j)
      Y Y rfl h mask c k i z F τ keep
    dsimp only at hd
    rw [ite_eq_right hi, requests K K (Y.source j) (Y.source j), ite_eq_left hlt] at hd
    rw [requests, ite_eq_left hlt, show P = Y from ite_eq_left hlt, ← hd]
    exact same _ _ _ _ _ _ _ _ rfl
  · have hd := Item5CenteredAddress.cutoffMass_ordinaryInheritedChild_eq (j := j)
      X X rfl h mask c k i z F τ keep
    dsimp only at hd
    rw [ite_eq_right hi, requests H H (X.source j) (X.source j), ite_eq_right hlt] at hd
    rw [requests, ite_eq_right hlt, show P = X from ite_eq_right hlt, ← hd]
    exact same _ _ _ _ _ _ _ _ rfl

/-- At a positive-shell primitive birth the original selected-child row
is bounded by independently recentered actual child masses. The selected
child pays the local and ratio difference. Each other child stays on
its chronological side and the tag can be supplied by any child. -/
theorem item5_ordinaryBirthSelected_le_relativeProduct
    {D : KernelChart} (P Q : Item5PrimitivePrefix D) {r q n j : ℕ} (hj : j ≠ 0)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (c : Fin (r + 1) → Item5InputComponent) (k root : Fin (r + 1))
    (pivot : ∀ i, Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot)
    (x : {x : Fin (r + 1) → Pt // x root = 0})
    (F : Item5Cutoff) {κ : ℝ} (hκ : 0 ≤ κ) (τ : ℝ) (tags : Set (Option ℕ)) (tag : Bool) :
    let X := P.replaceBefore Q j
    let Y := P.replaceBefore Q (j + 1)
    let H : Hist j := fun i => X.history i.val
    let K : Hist j := fun i => Y.history i.val
    let s := infraredScale D.shell j
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm (y, x)).val
    let l := Prod.fst ∘ z ∘ Fin.natAdd (q + q)
    let v := Prod.snd ∘ z ∘ Fin.natAdd (q + q)
    let α i := (jetKernelOneStepRelativeOccurrence a pivot y i).1
    let addr := Item5CenteredAddress.ordinaryInheritedAt h c k z
    let select (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
    let keep (p i : Fin (r + 1)) (ts : List (Option ℕ)) := i = p → select ts
    let w := Item5AddressFamily.allSegmentsWeight D τ
    let wick := addr.wickFactor (D := D) H K (X.source j) (Y.source j) mask
      (X.paired j).value (Y.paired j).value l v
    let line i := ENNReal.ofReal (Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
      (wickLineSites h.2.val (Prod.snd ∘ z) i).1 (wickLineSites h.2.val (Prod.snd ∘ z) i).2))
    let B (p i : Fin (r + 1)) :=
      if i = k then emptyBirthRelativeMass X H K (X.source j) (Y.source j) a mask k (c k)
        α (Prod.snd ∘ (y k).val) F κ τ (keep p k)
      else
        let V := if i < k then Y else X
        V.ordinaryPinnedBranchInput V j F κ τ (keep p i) a mask c k i α (y i).val
    (95 / 96 : ℝ) ≤ ‖1 + KernelChart.z H‖ → (95 / 96 : ℝ) ≤ ‖1 + KernelChart.z K‖ →
    ‖1 + KernelChart.z H‖ ≤ 97 / 96 →
    ENNReal.ofReal (s ^ (∑ i, jetWordOrder (α ∘ (a.words i).get)) *
      Real.exp (κ * wickSpatialLength (wickSpatialSites s v))) *
      (addr.addressChildren (D := D) H K (X.source j) (Y.source j) mask
        (X.paired j).value (Y.paired j).value l v
        (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j)
        ).cutoffMass F (w select) ≤
      (‖wick‖ₑ * ∏ i, line i) * ∑ p, ∏ i, B p i := by
  intro X Y H K s z l v α addr select keep w wick line B hH hK hmax
  let links := w (fun _ => True) [] (item5WickLinks j h.2.val (Prod.snd ∘ z)) []
  let J (i : Fin (r + 1)) := ENNReal.ofReal (s ^ jetWordOrder (α ∘ (a.words i).get))
  let C (i : Fin (r + 1)) := ENNReal.ofReal (Real.exp (κ *
    wickSpatialLength (wickSpatialSites s (Prod.snd ∘ z ∘ (a.words i).get))))
  let child (i : Fin (r + 1)) :=
    Item5ChildRequest.addressList (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j) (if i = k then none else some j)
      (addr.childRequests (D := D) H K (X.source j) (Y.source j) mask l v i)
  let mass (p i : Fin (r + 1)) := (child i).cutoffMass F (w (keep p i))
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hz : jetKernelOneStepOccurrences addr.2.2.1 l v = z := by
    funext u
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) u
    · simp only [jetKernelOneStepOccurrences, addr, Item5CenteredAddress.ordinaryInheritedAt,
        Fin.append_left, Function.comp_apply]
    · simp only [jetKernelOneStepOccurrences, l, v, Fin.append_right, Function.comp_apply]
  have hα : Prod.fst ∘ z = α := by
    funext i
    have he := jetKernelOneStepSpatialEquiv_symm_occurrence a root pivot y x i
    have hlegs := congrArg (fun u : JetLeg × Pt => u.1) he
    exact hlegs
  have hsite (i : Fin (r + 1)) :
      (if j ≠ 0 ∧ subword [] addr.1 i = [] ∧ (decide (i = k) : Bool) = false
        then some j else none) = (if i = k then none else some j) := by
    by_cases hi : i = k <;> simp [hj, hi, subword]
  let A := (addr.addressChildren (D := D) H K (X.source j) (Y.source j) mask
      (X.paired j).value (Y.paired j).value l v (X.addressRemainder j)
      (Y.addressRemainder j) (X.addressRemainderChange Y j))
  have hsplit : A.cutoffMass F (w select) ≤ links * ‖wick‖ₑ * ∑ p, ∏ i, mass p i := by
    have hm : addr.2.2.2.2 = .inl k := rfl
    cases tag
    · have hu := addr.cutoffMass_marked_allSegments (D := D) H K (X.source j) (Y.source j)
        mask (X.paired j).value (Y.paired j).value l v (X.addressRemainder j)
        (Y.addressRemainder j) (X.addressRemainderChange Y j) F τ
      dsimp only at hu
      rw [hz, show addr.2.1.2.val = h.2.val from rfl] at hu
      simp only [hm, hsite] at hu
      have hselect : select = (fun _ => True) := by funext ts; simp [select]
      have hkeep (p i : Fin (r + 1)) : keep p i = (fun _ => True) := by
        funext ts
        simp [keep, hselect]
      have hsum : (∏ i, mass 0 i) ≤ ∑ p, ∏ i, mass p i :=
        Finset.single_le_sum (f := fun p : Fin (r + 1) => ∏ i, mass p i)
          (fun _ _ => zero_le) (Finset.mem_univ 0)
      rw [hselect]
      have he : A.cutoffMass F (w (fun _ => True)) =
          links * ‖wick‖ₑ * ∏ i, (child i).cutoffMass F (w (fun _ => True)) := hu
      rw [he]
      exact mul_le_mul_right (by simpa only [mass, hkeep] using hsum) _
    · have ht := addr.cutoffMass_tagged_le (D := D) H K (X.source j) (Y.source j)
        mask (X.paired j).value (Y.paired j).value l v (X.addressRemainder j)
        (Y.addressRemainder j) (X.addressRemainderChange Y j) F τ tags
      dsimp only at ht
      rw [hz, show addr.2.1.2.val = h.2.val from rfl] at ht
      simp only [hm, hsite] at ht
      have hselect : select = (fun ts => ∃ u ∈ ts, u ∈ tags) := by
        funext ts
        simp [select]
      rw [hselect]
      have hkeep (p i : Fin (r + 1)) : keep p i = (fun ts => i = p → ∃ u ∈ ts, u ∈ tags) := by
        unfold keep
        rw [hselect]
      simp only [mass, hkeep]
      exact ht
  have hB (p i : Fin (r + 1)) : J i * C i * mass p i ≤ B p i := by
    by_cases hi : i = k
    · subst i
      unfold B
      rw [ite_eq_left rfl]
      have hpos (u : Fin (a.words k).length) :
          (z ((a.words k).get u)).2 = ((y k).val u).2 + x.val k :=
        congrArg Prod.snd (jetKernelOneStepSpatialEquiv_symm_word a root pivot y x k u)
      have hr (u : Fin (a.words k).length) :
          (z ((a.words k).get u)).2 - (z ((a.words k).get (pivot k))).2 = ((y k).val u).2 := by
        rw [hpos u, hpos (pivot k), (y k).property, zero_add, add_sub_cancel_right]
      have hb := addr.cutoffMass_ordinaryBirthChild_le_relativeMass P Q mask l v k rfl
        (pivot k) F κ τ (keep p k) hH hK hmax
      dsimp only at hb
      rw [hz] at hb
      simp only [show (fun u => (z ((a.words k).get u)).2 -
        (z ((a.words k).get (pivot k))).2) = Prod.snd ∘ (y k).val from funext hr] at hb
      have he : (if k = k then none else some j) = (none : Option ℕ) := ite_eq_left rfl
      unfold J C mass child
      rw [he, ← ENNReal.ofReal_mul (pow_nonneg hs.le _), ← hα]
      exact hb
    · let V := if i < k then Y else X
      have hc : mass p i = V.ordinaryInheritedChildMass V j F τ (keep p i) a mask c k i z := by
        unfold mass child
        rw [ite_eq_right hi]
        exact cutoffMass_ordinaryBirthSibling_eq X Y h mask c k i hi z F τ (keep p i)
      unfold B
      rw [ite_eq_right hi, ← hα, V.ordinaryPinnedBranchInput_eq_of_spatial V j F κ τ _
        a mask c k i root pivot y x, hc]
      unfold J C
      rw [hα, ENNReal.ofReal_mul (pow_nonneg hs.le _)]
  have hjoin := item5_ordinaryBranch_exp_mul_links_le D j a h (Prod.snd ∘ z) hκ τ
  have hjet : ENNReal.ofReal (s ^ (∑ i, jetWordOrder (α ∘ (a.words i).get))) = ∏ i, J i := by
    unfold J
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => pow_nonneg hs.le _),
      Finset.prod_pow_eq_pow_sum]
  change ENNReal.ofReal (_ * _) * A.cutoffMass F (w select) ≤ _
  rw [ENNReal.ofReal_mul (pow_nonneg hs.le _), hjet]
  calc
    _ ≤ (∏ i, J i) * (ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s v))) *
        links) * (‖wick‖ₑ * ∑ p, ∏ i, mass p i) :=
      (mul_le_mul_right hsplit _).trans_eq (by ac_rfl)
    _ ≤ (∏ i, J i) * ((∏ i, C i) * ∏ i, line i) * (‖wick‖ₑ * ∑ p, ∏ i, mass p i) :=
      mul_le_mul' (mul_le_mul_right hjoin _) le_rfl
    _ = (‖wick‖ₑ * ∏ i, line i) * ∑ p, ∏ i, J i * C i * mass p i := by
      simp only [Finset.prod_mul_distrib, ← Finset.mul_sum]
      ac_rfl
    _ ≤ _ := mul_le_mul_right (Finset.sum_le_sum fun p _ =>
      Finset.prod_le_prod fun i _ => hB p i) _

end TiltedIsing.Impl.RG.Packet3
