-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchUnits

import Mathlib.Tactic

/-! # Recentered child masses at a complete ordinary branch -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem item5_centeredChild_enorm_translate_of_regular {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (U : Item5InputComponent.Value) (i : Fin (r + 1)) (z : Fin (q + q + n) → JetLeg × Pt)
    (t : Pt)
    (hU : ∀ d l x, ‖U.regular d l (fun k => x k + t)‖ₑ = ‖U.regular d l x‖ₑ) :
    ‖(item5CenteredChild a mask U i (fun k => ((z k).1, (z k).2 + t))).2‖ₑ =
      ‖(item5CenteredChild a mask U i z).2‖ₑ := by
  unfold item5CenteredChild
  dsimp only [Function.comp_apply]
  cases U.slope with
  | none =>
    split_ifs
    · exact hU _ _ _
    · rfl
  | some s =>
    obtain ⟨⟨w, axis⟩, c⟩ := s
    simp only [add_left_inj]
    rfl

/-- The prescribed ordinary component has the same centered modulus
after a common shift. Its moved slot and the sign of the centered
amplitude are kept at the original complete label. -/
theorem item5_ordinaryLocalChild_enorm_translate {D : KernelChart} {j r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (c : Item5InputComponent) (i : Fin (r + 1))
    (z : Fin (q + q + n) → JetLeg × Pt) (t : Pt) :
    let U := (Item5CenteredState.localState D).component H Γ [] c
    ‖(item5CenteredChild a mask U i (fun k => ((z k).1, (z k).2 + t))).2‖ₑ =
      ‖(item5CenteredChild a mask U i z).2‖ₑ := by
  intro U
  apply item5_centeredChild_enorm_translate_of_regular
  intro d l x
  cases c with
  | regular =>
    by_cases h : D.loc = .sine ∧ j ≠ 0
    · have hj : j ≠ 0 := h.2
      simpa only [U, Item5CenteredState.component, h.1, true_and, and_true, ite_eq_left hj] using
        item5_ordinaryEnorm_translate
          ((Item5CenteredState.localState D).ordinary.normalize (1 + KernelChart.z H)) d l x t
    · simpa only [U, Item5CenteredState.component, and_true, h, ite_false,
        Item5CenteredState.prepared, KernelChart.sourceInput] using
        item5_ordinaryEnorm_translate
          (D.input H ((Item5CenteredState.localState D).ordinaryInput H)) d l x t
  | mass w =>
    exact item5_ordinaryEnorm_translate
      ((jetLocalQuadratic D.p w JetMultiIndex.zero
        ((infraredScale D.shell j : ℂ) * (H (Fin.last j)).1.1 w)).normalize
        (1 + KernelChart.z H)) d l x t
  | oldSlope w v => rfl
  | kinetic w v => rfl
  | quartic => exact item5_ordinaryEnorm_translate (jetLocalQuartic D.p (H (Fin.last j)).1.2.2) d l x t

/-- In the ordinary selected branch, the two untouched sides are read
in the order of the telescoping product. The local part is charged on
the tag of the current shell, and the recursive part retains the
descendant tags and segments selected on the common cutoff. -/
@[expose] noncomputable def Item5PrimitivePrefix.ordinaryInheritedChildMass {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (F : Item5Cutoff) (τ : ℝ)
    (keep : List (Option ℕ) → Prop)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (c : Fin (r + 1) → Item5InputComponent) (k i : Fin (r + 1))
    (z : Fin (q + q + n) → JetLeg × Pt) : ENNReal :=
  let P := if i < k then Y else X
  let H : Hist j := fun k => P.history k.val
  let H₀ : Hist j := fun k => X.history k.val
  let l := fun v => (z ((a.words i).get v)).1
  let x := fun v => (z ((a.words i).get v)).2
  let slot : Item5RemainderSlot := ⟨[], _, l, x⟩
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  let U := (Item5CenteredState.localState D).component H (P.source j) [] (c i)
  let R := if c i = .regular ∧ mask i l then ‖(1 + KernelChart.z H₀)⁻¹ ^ (slot.degree / 2)‖ₑ else 0
  if i = k then R * (X.addressRemainderChange Y j slot).cutoffMass F w
  else ‖(item5CenteredChild a mask U i z).2‖ₑ * w [some j] [] [] +
    R * (P.addressRemainder j slot).cutoffMass F w

/-- The actual requests have exactly the local and earlier-occurrence
masses in the inherited child. The equality is on the original cutoff,
for any restriction on ordinary endpoint tags. -/
theorem Item5CenteredAddress.cutoffMass_ordinaryInheritedChild_eq
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) {j r q n : ℕ}
    (hh : X.history j = Y.history j)
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (c : Fin (r + 1) → Item5InputComponent) (k i : Fin (r + 1))
    (z : Fin (q + q + n) → JetLeg × Pt)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) :
    let addr := ordinaryInheritedAt h c k z
    let H : Hist j := fun k => X.history k.val
    let H' : Hist j := fun k => Y.history k.val
    let l := Prod.fst ∘ z ∘ Fin.natAdd (q + q)
    let x := Prod.snd ∘ z ∘ Fin.natAdd (q + q)
    (Item5ChildRequest.addressList (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j) (if i = k then none else some j)
      (addr.childRequests (D := D) H H' (X.source j) (Y.source j) mask l x i)).cutoffMass
      F (Item5AddressFamily.allSegmentsWeight D τ keep) =
      X.ordinaryInheritedChildMass Y j F τ keep a mask c k i z := by
  intro addr H H' l x
  have hpos : jetKernelOneStepOccurrences addr.2.2.1 l x = z := by
    funext v
    refine Fin.addCases (fun u => ?_) (fun u => ?_) v
    · simp [jetKernelOneStepOccurrences, addr, ordinaryInheritedAt]
    · simp [jetKernelOneStepOccurrences, l, x]
  have hw : (addr.childSlot l x i).word = [] := by simp [childSlot, subword]
  have hz : KernelChart.z H' = KernelChart.z H := by
    unfold KernelChart.z
    exact congrArg Prod.snd hh.symm
  by_cases hik : i = k
  · subst k
    rw [ite_eq_left rfl, cutoffMass_ordinary_inheritedChild_eq addr H H' (congrArg id hh)
      (X.source j) (Y.source j) mask l x i rfl]
    dsimp only [Item5PrimitivePrefix.ordinaryInheritedChildMass]
    rw [ite_eq_left rfl]
    simp only [childSlot, hpos, subword, List.length_nil, List.ofFn_zero]
    let P := c i = .regular ∧ mask i (fun v => (z ((a.words i).get v)).1)
    let M := (X.addressRemainderChange Y j
      ⟨[], (a.words i).length, fun v => (z ((a.words i).get v)).1,
        fun v => (z ((a.words i).get v)).2⟩).cutoffMass F
          (Item5AddressFamily.allSegmentsWeight D τ keep)
    let R := ‖(1 + KernelChart.z H)⁻¹ ^ ((a.words i).length / 2)‖ₑ
    change (if P then R * M else 0) = (if P then R else 0) * M
    by_cases hP : P <;> simp only [hP, ite_true, ite_false, zero_mul]
  · rw [ite_eq_right hik]
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let s := addr.childSlot l x i
    let V (G : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) :=
      (item5CenteredChild a mask ((Item5CenteredState.localState D).component G Γ [] (c i)) i z).2
    let R := if c i = .regular ∧ mask i s.legs then (1 + KernelChart.z H)⁻¹ ^ (s.degree / 2) else 0
    have hrequest :
        addr.childRequests (D := D) H H' (X.source j) (Y.source j) mask l x i =
          if i < k then [.localTerm (V H' (Y.source j)), .newRemainder s R]
          else [.localTerm (V H (X.source j)), .oldRemainder s R] := by
      unfold childRequests
      simp only [show addr.2.2.2.2 = .inl k from rfl, hik, ite_false, hz, hw, hpos]
      rfl
    rw [hrequest]
    have hlist (v : ℂ) (req : Item5ChildRequest) :
        (Item5ChildRequest.addressList (X.addressRemainder j) (Y.addressRemainder j)
          (X.addressRemainderChange Y j) (some j) [.localTerm v, req]).cutoffMass F w =
          ‖v‖ₑ * w [some j] [] [] +
            (Item5ChildRequest.addressFamily (X.addressRemainder j) (Y.addressRemainder j)
              (X.addressRemainderChange Y j) (some j) req).cutoffMass F w := by
      rw [Item5ChildRequest.addressList, Item5AddressFamily.cutoffMass_bind]
      change (∑ t : Fin 2, _) = _
      rw [Fin.sum_univ_two]
      simp [Item5ChildRequest.addressFamily, Item5AddressFamily.cutoffMass,
        Item5AddressFamily.atOrdinaryEndpoint, Item5AddressFamily.single]
    change _ = X.ordinaryInheritedChildMass Y j F τ keep a mask c k i z
    unfold Item5PrimitivePrefix.ordinaryInheritedChildMass
    simp only [hik, ite_false]
    by_cases hlt : i < k
    · rw [ite_eq_left hlt, hlist, Item5ChildRequest.addressFamily, Item5AddressFamily.cutoffMass_scale]
      simp only [hlt, ite_true, V, R, s, childSlot, hpos, subword, List.length_nil, List.ofFn_zero]
      split_ifs <;> first | rfl | (simp only [enorm_zero, zero_mul]; rfl)
    · rw [ite_eq_right hlt, hlist, Item5ChildRequest.addressFamily, Item5AddressFamily.cutoffMass_scale]
      simp only [hlt, ite_false, V, R, s, childSlot, hpos, subword, List.length_nil, List.ofFn_zero]
      split_ifs <;> first | rfl | (simp only [enorm_zero, zero_mul]; rfl)

/-- The actual child mass at a complete placement can be read after
shifting the field pivot to zero. Both the marked and the ordered
unchanged recursive coefficients retain the original cutoff. -/
theorem Item5PrimitivePrefix.ordinaryInheritedChildMass_translate
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (c : Fin (r + 1) → Item5InputComponent) (k i : Fin (r + 1))
    (z : Fin (q + q + n) → JetLeg × Pt) (t : Pt) :
    X.ordinaryInheritedChildMass Y j F τ keep a mask c k i
      (fun u => ((z u).1, (z u).2 + t)) =
    X.ordinaryInheritedChildMass Y j F τ keep a mask c k i z := by
  let P := if i < k then Y else X
  let H : Hist j := fun k => P.history k.val
  let l := fun v => (z ((a.words i).get v)).1
  let x := fun v => (z ((a.words i).get v)).2
  have hlocal := item5_ordinaryLocalChild_enorm_translate (D := D) a mask H (P.source j) (c i) i z t
  have hmarked := X.addressRemainderChange_ordinary_recenter Y j F τ keep l x t
  have hother := P.addressRemainder_ordinary_recenter j F τ keep l x t
  unfold Item5PrimitivePrefix.ordinaryInheritedChildMass
  dsimp only
  rw [hlocal, hmarked, hother]

private theorem item5_centeredChild_snd_congr {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (U : Item5InputComponent.Value) (i : Fin (r + 1)) {z z' : Fin (q + q + n) → JetLeg × Pt}
    (hα : Prod.fst ∘ z = Prod.fst ∘ z')
    (hx : Prod.snd ∘ z ∘ (a.words i).get = Prod.snd ∘ z' ∘ (a.words i).get) :
    (item5CenteredChild a mask U i z).2 = (item5CenteredChild a mask U i z').2 := by
  have hl : (fun k => (z ((a.words i).get k)).1) = fun k => (z' ((a.words i).get k)).1 :=
    congrArg (fun u => u ∘ (a.words i).get) hα
  unfold item5CenteredChild
  change _ = _
  have hpos (k : Fin (a.words i).length) :
      (z ((a.words i).get k)).2 = (z' ((a.words i).get k)).2 := congrFun hx k
  simp only [hl, hα, hpos]

/-- The complete labels fix the orientation. Once those labels are
fixed, the child mass sees only its own original field slots. -/
theorem Item5PrimitivePrefix.ordinaryInheritedChildMass_congr
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (c : Fin (r + 1) → Item5InputComponent) (k i : Fin (r + 1))
    {z z' : Fin (q + q + n) → JetLeg × Pt}
    (hα : Prod.fst ∘ z = Prod.fst ∘ z')
    (hx : Prod.snd ∘ z ∘ (a.words i).get = Prod.snd ∘ z' ∘ (a.words i).get) :
    X.ordinaryInheritedChildMass Y j F τ keep a mask c k i z =
      X.ordinaryInheritedChildMass Y j F τ keep a mask c k i z' := by
  let P := if i < k then Y else X
  let H : Hist j := fun t => P.history t.val
  let U := (Item5CenteredState.localState D).component H (P.source j) [] (c i)
  have hl : (fun k => (z ((a.words i).get k)).1) = fun k => (z' ((a.words i).get k)).1 :=
    congrArg (fun u => u ∘ (a.words i).get) hα
  have hx' : (fun k => (z ((a.words i).get k)).2) = fun k => (z' ((a.words i).get k)).2 := hx
  unfold ordinaryInheritedChildMass
  dsimp only
  rw [item5_centeredChild_snd_congr a mask U i hα hx, hl, hx']

end TiltedIsing.Impl.RG.Packet3
