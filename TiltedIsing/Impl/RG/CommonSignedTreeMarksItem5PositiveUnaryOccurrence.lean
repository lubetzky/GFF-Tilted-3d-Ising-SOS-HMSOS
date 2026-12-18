-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryStep
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimCanonical

import Mathlib.Tactic

/-! # Occurrence-level inherited unary contraction -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3
namespace Item5CenteredAddress

open Item5RemainderSlot (trimOccurrenceMass)

variable {D : KernelChart} {q n j : ℕ}
  {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)} {e : SourceWord}

/-- The inherited unary request list at equal current data. Only the
third request can contribute. -/
theorem unaryRequests_eq (addr : Item5CenteredAddress a e) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt)
    (hm : addr.2.2.2.2 = .inl 0) (hc : addr.2.2.2.1 0 (Finset.mem_univ 0) = .regular) :
    let s := addr.childSlot l x 0
    addr.childRequests (D := D) H H Γ Γ mask l x 0 =
      [.localTerm 0, .oldRemainder s 0,
        .markedRemainder s (if mask 0 s.legs then (1 + KernelChart.z H)⁻¹ ^ (s.degree / 2) else 0)] := by
  simp only [childRequests, hm, hc, true_and, ite_true, sub_self]

private theorem occurrenceMass_cast {A B : Item5AddressFamily} (h : A = B)
    (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) (v : A.Ix) :
    trimOccurrenceMass A F w W v =
      trimOccurrenceMass B F w W (Equiv.cast (congrArg Item5AddressFamily.Ix h) v) := by
  subst B
  rfl

private theorem occurrenceMass_selected (A : Item5AddressFamily) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) (v : A.Ix) (hv : v ∈ A.select F) :
    trimOccurrenceMass A F w W v =
      W * (‖A.coefficient v‖ₑ * w (A.ordinaryEndpoints v) (A.wickLinks v) (A.endpointLinks v)) :=
  ite_eq_left hv

private theorem occurrenceMass_excluded (A : Item5AddressFamily) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) (v : A.Ix) (hv : v ∉ A.select F) :
    trimOccurrenceMass A F w W v = 0 :=
  ite_eq_right hv

/-- A unary child product has no new Wick links and its unique child
supplies all three parts of the address weight. -/
theorem unaryProduct_occurrenceMass (B : Fin 1 → Item5AddressFamily) (z : ℂ)
    (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) (v : ∀ i, (B i).Ix) :
    trimOccurrenceMass ((Item5AddressFamily.product B).scale z) F w W v =
      ‖z‖ₑ * trimOccurrenceMass (B 0) F w W (v 0) := by
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun i _ => Subsingleton.elim _ _⟩
  let P := (Item5AddressFamily.product B).scale z
  have hselect : v ∈ P.select F ↔ v 0 ∈ (B 0).select F := by
    letI unaryDecidableEq : DecidableEq (Fin 1) := Classical.decEq _
    change v ∈ Fintype.piFinset (fun i => (B i).select F) ↔ _
    constructor
    · intro h
      exact (Fintype.mem_piFinset.mp h) 0
    · intro h
      apply Fintype.mem_piFinset.mpr
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact h
  change trimOccurrenceMass P F w W v = _
  by_cases hv : v ∈ P.select F
  · have h0 : v 0 ∈ (B 0).select F := hselect.mp hv
    refine (occurrenceMass_selected P F w W v hv).trans ?_
    rw [occurrenceMass_selected (B 0) F w W (v 0) h0]
    simp only [P, Item5AddressFamily.scale, Item5AddressFamily.product, huniv,
      Finset.prod_singleton, Finset.toList_singleton, List.map_cons,
      List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, enorm_mul]
    ac_rfl
  · have h0 : v 0 ∉ (B 0).select F := hselect.not.mp hv
    refine (occurrenceMass_excluded P F w W v hv).trans ?_
    rw [occurrenceMass_excluded (B 0) F w W (v 0) h0, mul_zero]

/-- Read the weight of a single inherited unary occurrence through
the original three request indices. Both zero requests remain in the
index type, and the last request retains the exact predecessor. -/
theorem unary_occurrenceMass_eq (addr : Item5CenteredAddress a e) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) (hm : addr.2.2.2.2 = .inl 0)
    (hc : addr.2.2.2.1 0 (Finset.mem_univ 0) = .regular) :
    let s := addr.childSlot l x 0
    let ζ := 1 + KernelChart.z H
    let R : List Item5ChildRequest :=
      [.localTerm 0, .oldRemainder s 0,
        .markedRemainder s (if mask 0 s.legs then ζ⁻¹ ^ (s.degree / 2) else 0)]
    let B := Item5ChildRequest.addressList old new marked none R
    let A := addr.addressChildren (D := D) H H Γ Γ mask g g l x old new marked
    ∃ (pull : A.Ix ≃ B.Ix), ∀ v,
      trimOccurrenceMass A F w W v =
        ‖addr.wickFactor (D := D) H H Γ Γ mask g g l x‖ₑ *
          trimOccurrenceMass B F w W (pull v) := by
  intro s ζ R B A
  let C (i : Fin 1) :=
    Item5ChildRequest.addressList old new marked none (addr.childRequests (D := D) H H Γ Γ mask l x i)
  let z := addr.wickFactor (D := D) H H Γ Γ mask g g l x
  have hC : C 0 = B := by
    dsimp only [C]
    exact congrArg (Item5ChildRequest.addressList old new marked none)
      (addr.unaryRequests_eq (D := D) H Γ mask l x hm hc)
  have hl : item5WickLinks j addr.2.1.2.val
      (Prod.snd ∘ jetKernelOneStepOccurrences addr.2.2.1 l x) = [] := by
    apply List.length_eq_zero_iff.mp
    exact List.length_ofFn.trans
      (renormalizedVertexBBF_residual_degree addr.2.1.1.property addr.2.1.2.val).1
  have hA : A = (Item5AddressFamily.product C).scale z := by
    dsimp only [A, addressChildren]
    rw [hl]
    have hNil (P : Item5AddressFamily) : P.withWickLinks [] = P := by cases P; rfl
    rw [hNil]
    apply congrArg (Item5AddressFamily.scale z)
    apply congrArg Item5AddressFamily.product
    funext i
    have hi : i = 0 := Fin.ext (by omega)
    subst i
    simp only [hm, decide_true, Bool.true_eq_false, and_false, ite_false, C]
  have hpoint (v : A.Ix) :
      trimOccurrenceMass A F w W v =
        ‖z‖ₑ * trimOccurrenceMass (C 0) F w W
          ((Equiv.cast (congrArg Item5AddressFamily.Ix hA) v) 0) := by
    rw [occurrenceMass_cast hA]
    exact unaryProduct_occurrenceMass C z F w W _
  refine ⟨(Equiv.cast (congrArg Item5AddressFamily.Ix hA)).trans
      ((Equiv.piUnique (fun i => (C i).Ix)).trans (Equiv.cast (congrArg Item5AddressFamily.Ix hC))), ?_⟩
  intro v
  rw [hpoint]
  congr 1
  exact occurrenceMass_cast hC F w W _

end Item5CenteredAddress
end TiltedIsing.Impl.RG.Packet3
