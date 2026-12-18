-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedAddressMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryChildBudget

import Mathlib.Tactic

/-! # The inherited one-child mass at an actual positive-shell address -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5CenteredAddress

/-- The unary inherited mark at equal current data is the cutoff mass
of its actual allocated predecessor slot. The determinant has no
tree-link charge, and the normalization is applied once. -/
theorem cutoffMass_inheritedUnary {q n j : ℕ} {D : KernelChart} {e : SourceWord}
    {a : GaussianOccurrenceFamily (Fin (0 + 1)) (q + q + n)}
    (addr : Item5CenteredAddress a e) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (hm : addr.2.2.2.2 = .inl 0)
    (hc : addr.2.2.2.1 0 (Finset.mem_univ 0) = .regular) :
    let s := addr.childSlot l x 0
    let ζ := 1 + KernelChart.z H
    (addr.addressChildren (D := D) H H Γ Γ mask g g l x old new marked).cutoffMass F w =
      ‖addr.wickFactor (D := D) H H Γ Γ mask g g l x‖ₑ *
        (if mask 0 s.legs then ‖ζ⁻¹ ^ (s.degree / 2)‖ₑ * (marked s).cutoffMass F w else 0) := by
  intro s ζ
  have hlen : addr.2.1.1.val.toList.length = 0 :=
    (renormalizedVertexBBF_residual_degree addr.2.1.1.property addr.2.1.2.val).1
  have hlinks :
      item5WickLinks j addr.2.1.2.val
        (Prod.snd ∘ jetKernelOneStepOccurrences addr.2.2.1 l x) = [] := by
    apply List.length_eq_zero_iff.mp
    exact (List.length_ofFn).trans hlen
  let A := Item5ChildRequest.addressList old new marked none
    (addr.childRequests (D := D) H H Γ Γ mask l x 0)
  let requests : List Item5ChildRequest :=
    [.localTerm 0, .oldRemainder s 0,
      .markedRemainder s (if mask 0 s.legs then ζ⁻¹ ^ (s.degree / 2) else 0)]
  have hRequests : addr.childRequests (D := D) H H Γ Γ mask l x 0 = requests := by
    simp only [childRequests, hm, hc, true_and, ite_true, sub_self, requests, s, ζ]
  have hA :
      A.cutoffMass F w =
        if mask 0 s.legs then ‖ζ⁻¹ ^ (s.degree / 2)‖ₑ * (marked s).cutoffMass F w else 0 := by
    change (Item5ChildRequest.addressList old new marked none
      (addr.childRequests (D := D) H H Γ Γ mask l x 0)).cutoffMass F w = _
    rw [hRequests, Item5ChildRequest.addressList, Item5AddressFamily.cutoffMass_bind]
    change (∑ i : Fin 3, (Item5ChildRequest.addressFamily old new marked none
      (requests.get i)).cutoffMass F w) = _
    have h0 : requests.get 0 = .localTerm 0 := rfl
    have h1 : requests.get 1 = .oldRemainder s 0 := rfl
    have h2 : requests.get 2 =
        .markedRemainder s (if mask 0 s.legs then ζ⁻¹ ^ (s.degree / 2) else 0) := rfl
    rw [Fin.sum_univ_three, h0, h1, h2]
    simp only [Item5ChildRequest.addressFamily]
    have hzero : (Item5AddressFamily.single 0).cutoffMass F w = 0 := by
      simp [Item5AddressFamily.cutoffMass, Item5AddressFamily.single]
    rw [hzero, zero_add]
    by_cases hMask : mask 0 s.legs <;>
      simp only [hMask, ite_true, ite_false, Item5AddressFamily.cutoffMass_scale,
        enorm_zero, zero_mul, zero_add]
  unfold addressChildren
  simp only [hlinks, hm]
  have hprod (B : Fin 1 → Item5AddressFamily) :
      (Item5AddressFamily.product B).cutoffMass F w = (B 0).cutoffMass F w := by
    letI unaryDecidableEq : DecidableEq (Fin 1) := Classical.decEq _
    let e : ((i : Fin 1) → (B i).Ix) ≃ (B 0).Ix := Equiv.piUnique fun i => (B i).Ix
    unfold Item5AddressFamily.cutoffMass
    apply Finset.sum_bij (fun u _ => e u)
    · intro u hu
      exact (Fintype.mem_piFinset.mp hu) 0
    · intro u _ v _ h
      exact e.injective h
    · intro v hv
      refine ⟨e.symm v, Fintype.mem_piFinset.mpr ?_, e.apply_symm_apply v⟩
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      have he : e.symm v 0 = v := e.apply_symm_apply v
      rw [he]
      exact hv
    · intro u _
      have huniv : (Finset.univ : Finset (Fin 1)) = {0} :=
        Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Finset.mem_univ _, fun i _ => Subsingleton.elim i 0⟩
      simp only [Item5AddressFamily.product, huniv, Finset.prod_singleton,
        Finset.toList_singleton, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil]
      rfl
  rw [show ∀ B : Item5AddressFamily, B.withWickLinks [] = B by
    intro B
    cases B
    rfl, Item5AddressFamily.cutoffMass_scale, hprod]
  congr 1
  have hs : (if j ≠ 0 ∧ subword e addr.1 0 = [] ∧
      decide ((0 : Fin 1) = 0) = false then some j else none) = none := by simp
  rw [hs]
  exact hA

end Item5CenteredAddress

end TiltedIsing.Impl.RG.Packet3
