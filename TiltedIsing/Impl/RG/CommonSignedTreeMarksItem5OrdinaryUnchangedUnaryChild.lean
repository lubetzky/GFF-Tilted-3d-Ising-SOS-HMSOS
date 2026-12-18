-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnchangedUnaryCount
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryTaylorLocal

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthRequestMass
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressChildren
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryOccurrence
import Mathlib.Tactic

/-! # Local and recursive requests of an unchanged unary row -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5CenteredUnmarkedAddress

/-- In a unary row the current Wick link list is empty. The two request
occurrences retain their own restrictions and their coefficients in
the original incoming field units. -/
theorem cutoffMass_unary_child {q n j : ℕ} {D : KernelChart}
    {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)}
    (addr : Item5CenteredUnmarkedAddress a []) (H : Hist j) (hj : j ≠ 0)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (earlier : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff) (τ : ℝ)
    (keep : List (Option ℕ) → Prop) :
    let z := jetKernelOneStepOccurrences addr.2.2.1 l x
    let slot := addr.childSlot l x 0
    let c := addr.2.2.2 0 (Finset.mem_univ 0)
    let ζ := 1 + KernelChart.z H
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let V := (Item5CenteredState.localState D).component H Γ [] c
    (addr.addressChildren (D := D) H Γ mask g l x earlier).cutoffMass F w =
      ‖addr.wickFactor (D := D) H Γ mask g l x‖ₑ *
        (‖(item5CenteredChild a mask V 0 z).2‖ₑ * w [some j] [] [] +
          if c = .regular ∧ mask 0 slot.legs then ‖ζ⁻¹ ^ (slot.degree / 2)‖ₑ *
            (earlier slot).cutoffMass F w else 0) := by
  intro z slot c ζ w V
  let B (i : Fin 1) := Item5ChildRequest.addressList earlier (fun _ => .single 0) (fun _ => .single 0)
    (if j ≠ 0 ∧ subword [] addr.1 i = [] then some j else none)
    (addr.childRequests (D := D) H Γ mask l x i)
  let W := addr.wickFactor (D := D) H Γ mask g l x
  let A := (Item5AddressFamily.product B).scale W
  have hlen := (renormalizedVertexBBF_residual_degree addr.2.1.1.property addr.2.1.2.val).1
  have hlinks : item5WickLinks j addr.2.1.2.val (Prod.snd ∘ z) = [] :=
    List.length_eq_zero_iff.mp (List.length_ofFn.trans hlen)
  have hA : A.cutoffMass F w = ‖W‖ₑ * (B 0).cutoffMass F w := by
    rw [← one_mul (A.cutoffMass F w), ← tsum_trimOccurrenceMass_eq A F w 1]
    let e : ((i : Fin 1) → (B i).Ix) ≃ (B 0).Ix := Equiv.piUnique fun i => (B i).Ix
    let f := fun v => Item5RemainderSlot.trimOccurrenceMass (B 0) F w 1 v
    calc
      _ = ∑' v : (i : Fin 1) → (B i).Ix, ‖W‖ₑ * f (v 0) := by
        exact tsum_congr (Item5CenteredAddress.unaryProduct_occurrenceMass B W F w 1)
      _ = _ := by
        rw [ENNReal.tsum_mul_left, show (∑' v : (i : Fin 1) → (B i).Ix, f (v 0)) = ∑' v, f v
          from e.tsum_eq f]
        unfold f
        rw [tsum_trimOccurrenceMass_eq, one_mul]
  change (A.withWickLinks (item5WickLinks j addr.2.1.2.val (Prod.snd ∘ z))).cutoffMass F w = _
  rw [hlinks, show A.withWickLinks [] = A by cases A; rfl, hA]
  apply congrArg (fun v : ENNReal => ‖W‖ₑ * v)
  have hword : slot.word = [] := by simp [slot, childSlot, subword]
  have hsite : (if j ≠ 0 ∧ subword [] addr.1 0 = [] then some j else none) = some j := by
    simp [hj, subword]
  unfold B
  rw [hsite, childRequests]
  change (Item5ChildRequest.addressList earlier (fun _ => .single 0) (fun _ => .single 0) (some j)
    [.localTerm ((Item5CenteredState.localState D).childPart H Γ slot.word c a mask 0 z (.inr ())),
      .oldRemainder slot (if c = .regular ∧ mask 0 slot.legs then ζ⁻¹ ^ (slot.degree / 2) else 0)]
      ).cutoffMass F w = _
  rw [hword, Item5ChildRequest.addressList, Item5AddressFamily.cutoffMass_bind]
  change (∑ t : Fin 2, _) = _
  rw [Fin.sum_univ_two]
  let L := (item5CenteredChild a mask V 0 z).2
  let T := c = .regular ∧ mask 0 slot.legs
  let V₀ := ζ⁻¹ ^ (slot.degree / 2)
  change ((Item5AddressFamily.single L).atOrdinaryEndpoint (some j)).cutoffMass F w +
    ((earlier slot).scale (if T then V₀ else 0)).cutoffMass F w =
    ‖L‖ₑ * w [some j] [] [] + if T then ‖V₀‖ₑ * (earlier slot).cutoffMass F w else 0
  have hLocal (v : ℂ) :
      ((Item5AddressFamily.single v).atOrdinaryEndpoint (some j)).cutoffMass F w =
        ‖v‖ₑ * w [some j] [] [] := by
    simp [Item5AddressFamily.atOrdinaryEndpoint, Item5AddressFamily.single, Item5AddressFamily.cutoffMass]
  rw [hLocal, Item5AddressFamily.cutoffMass_scale]
  by_cases ht : T
  · rw [ite_eq_left ht, ite_eq_left ht]
  · rw [ite_eq_right ht, ite_eq_right ht, enorm_zero, zero_mul]

end Item5CenteredUnmarkedAddress

/-- The unnormalized kernel for the only local unary request that can
survive on a positive sine shell. The Taylor input uses its existing
old-unit kernel. -/
@[expose] noncomputable def KernelChart.item5OrdinaryUnaryOldLocal (D : KernelChart)
    {j : ℕ} (H : Hist j) : JetKernel D.p :=
  match D.loc with
  | .taylor => D.item5TaylorOldLocal H
  | .sine => jetLocalQuartic D.p ((1 + KernelChart.z H) ^ 2 * (H (Fin.last j)).1.2.2)

private theorem item5OrientedSlope_eq_none_of_length_ne_two {q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin 1) (q + q + n)) (i : Fin 1)
    (l : Fin (q + q + n) → JetLeg) (w axis : Fin 2) (hn : (a.words i).length ≠ 2) :
    item5OrientedSlope a i l w axis = none := by
  unfold item5OrientedSlope
  dsimp only
  split
  · rename_i h
    obtain ⟨L, -⟩ := h
    exact (hn L.length_eq).elim
  · rfl

/-- At a genuine self-contraction the child has degree greater than
two. The prescribed quadratic requests therefore supply neither a
coefficient nor a moved field. The quartic is charged in its original
field units at the same component where it occurs. -/
theorem item5_centeredChild_unary_of_selection {D : KernelChart} {q n j : ℕ}
    (a : GaussianOccurrenceFamily (Fin 1) (q + q + n)) (i : Fin 1)
    (hdegree : 2 < (a.words i).length)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (H : Hist j) (hj : j ≠ 0) (hζ : 1 + KernelChart.z H ≠ 0)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (c : Item5InputComponent) (hc : c ∈ Item5CenteredState.selection D j [])
    (z : Fin (q + q + n) → JetLeg × Pt) :
    let l := Prod.fst ∘ z ∘ (a.words i).get
    let x := Prod.snd ∘ z ∘ (a.words i).get
    let ζ := 1 + KernelChart.z H
    let localComponent := if D.loc = .taylor then Item5InputComponent.regular else .quartic
    item5CenteredChild a mask ((Item5CenteredState.localState D).component H Γ [] c) i z =
      (none, if c = localComponent ∧ mask i l then
        ζ⁻¹ ^ ((a.words i).length / 2) * (D.item5OrdinaryUnaryOldLocal H).value _ l x else 0) := by
  intro l x ζ localComponent
  cases hD : D.loc with
  | taylor =>
    have hreg : c = .regular := by simpa [Item5CenteredState.selection, hD] using hc
    subst c
    unfold item5CenteredChild
    simp only [show ((Item5CenteredState.localState D).component H Γ [] .regular).slope =
      none from rfl]
    rw [D.item5TaylorOldLocal_normalize H hj hζ Γ hD]
    simp only [localComponent, hD, ite_true, true_and,
      KernelChart.item5OrdinaryUnaryOldLocal, JetKernel.normalize, ζ, l, x]
    rfl
  | sine =>
    have hne : (a.words i).length ≠ 2 := ne_of_gt hdegree
    cases c with
    | regular =>
      simp [item5CenteredChild, Item5CenteredState.component, Item5CenteredState.localState,
        JetKernel.zero, JetKernel.normalize, localComponent, hj, hD]
    | mass w =>
      simp [item5CenteredChild, Item5CenteredState.component, JetKernel.normalize,
        jetLocalQuadratic, JetKernel.onsite, hne, localComponent, hD]
    | oldSlope w v =>
      simp [item5CenteredChild, Item5CenteredState.component,
        item5OrientedSlope_eq_none_of_length_ne_two a i _ w v hne, localComponent, hD]
    | kinetic w v =>
      simp [item5CenteredChild, Item5CenteredState.component,
        item5OrientedSlope_eq_none_of_length_ne_two a i _ w v hne, localComponent, hD]
    | quartic =>
      have hquartic (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt) :
          (jetLocalQuartic D.p (H (Fin.last j)).1.2.2).value n l x =
            ζ⁻¹ ^ (n / 2) * (jetLocalQuartic D.p (ζ ^ 2 * (H (Fin.last j)).1.2.2)).value n l x := by
        by_cases hn : n = 4
        · subst n
          simp only [jetLocalQuartic, JetKernel.onsite_value, show (4 : ℕ) / 2 = 2 by decide]
          split_ifs
          · have hζpow : ζ⁻¹ ^ 2 * ζ ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hζ, one_pow]
            rw [← mul_assoc, ← mul_assoc, hζpow, one_mul]
          · rw [mul_zero]
        · simp [jetLocalQuartic, JetKernel.onsite, hn]
      simp only [item5CenteredChild, Item5CenteredState.component, hquartic, localComponent,
        hD, reduceCtorEq, ite_false, true_and, KernelChart.item5OrdinaryUnaryOldLocal,
        l, x]
      rfl

end TiltedIsing.Impl.RG.Packet3
