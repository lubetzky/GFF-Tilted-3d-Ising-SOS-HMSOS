-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryProjectedMass

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryProjectedMass
import Mathlib.Tactic

/-! # A cutoff-independent partial projection to the inherited unary child -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress

open Item5RemainderSlot (trimOccurrenceMass)
open Item5ChildRequest

open Classical in
/-- The original third-request injection gives a partial inverse that
is independent of the cutoff, weight and anchor used to evaluate the row. -/
private noncomputable def markedRequestProjection
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (s : Item5RemainderSlot) (ζ : ℂ)
    (v : (addressList old new marked none (unaryInheritedRequests s ζ)).Ix) :
    Option (marked s).Ix :=
  if h : v ∈ Set.range (unaryInheritedMarkedIndex old new marked s ζ)
  then some (Classical.choose h)
  else none

private theorem markedRequestProjection_mass
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (s : Item5RemainderSlot) (ζ : ℂ) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) (v : (addressList old new marked none (unaryInheritedRequests s ζ)).Ix) :
    trimOccurrenceMass (addressList old new marked none (unaryInheritedRequests s ζ)) F w W v =
      (markedRequestProjection old new marked s ζ v).elim 0
        (fun i => ‖ζ‖ₑ * trimOccurrenceMass (marked s) F w W i) := by
  unfold markedRequestProjection
  rcases unaryInheritedRequests_mass_cases old new marked s ζ F w W v with h | ⟨i, hi, he⟩
  · rw [dite_eq_right h.2, h.1]
    rfl
  · have hr : v ∈ Set.range (unaryInheritedMarkedIndex old new marked s ζ) := ⟨i, hi.symm⟩
    rw [dite_eq_left hr]
    have hidx : Classical.choose hr = i := by
      have h := (Classical.choose_spec hr).trans hi
      exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
    rw [hidx]
    exact he

private theorem markedRequestProjection_some_iff
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (s : Item5RemainderSlot) (ζ : ℂ)
    (v : (addressList old new marked none (unaryInheritedRequests s ζ)).Ix)
    (i : (marked s).Ix) :
    markedRequestProjection old new marked s ζ v = some i ↔
      v = unaryInheritedMarkedIndex old new marked s ζ i := by
  unfold markedRequestProjection
  by_cases h : v ∈ Set.range (unaryInheritedMarkedIndex old new marked s ζ)
  · rw [dite_eq_left h, Option.some.injEq]
    have hs : unaryInheritedMarkedIndex old new marked s ζ (Classical.choose h) = v :=
      Classical.choose_spec h
    exact ⟨fun he => hs.symm.trans (congrArg _ he), fun he =>
      eq_of_heq (Sigma.mk.inj_iff.mp (hs.trans he)).2⟩
  · rw [dite_eq_right h]
    constructor
    · intro he
      cases he
    · intro he
      exact (h ⟨i, he.symm⟩).elim

private theorem exists_projection_of_unaryProduct
    (C : Fin 1 → Item5AddressFamily) (K : ℂ)
    (links : List Item5WickLink) (hnil : links = [])
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (s : Item5RemainderSlot) (ζ : ℂ)
    (hC : C 0 = addressList old new marked none (unaryInheritedRequests s ζ)) :
    let A := ((Item5AddressFamily.product C).scale K).withWickLinks links
    ∃ out : A.Ix → Option (marked s).Ix,
      (∀ (v : A.Ix) (i : (marked s).Ix),
        out v = some i ↔ HEq (v 0) (unaryInheritedMarkedIndex old new marked s ζ i)) ∧
      ∀ (F : Item5Cutoff)
        (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
        (W : ENNReal) (v : A.Ix),
        trimOccurrenceMass A F w W v = (out v).elim 0
          (fun i => ‖K‖ₑ * (‖ζ‖ₑ * trimOccurrenceMass (marked s) F w W i)) := by
  intro A
  let B := addressList old new marked none (unaryInheritedRequests s ζ)
  let hIx : (C 0).Ix = B.Ix := congrArg Item5AddressFamily.Ix hC
  let φ (v : A.Ix) : B.Ix := cast hIx (v 0)
  have hproj (v : A.Ix) : HEq (φ v) (v 0) := cast_heq hIx (v 0)
  refine ⟨fun v => markedRequestProjection old new marked s ζ (φ v), ?_, ?_⟩
  · intro v i
    rw [markedRequestProjection_some_iff]
    exact ⟨fun h => (hproj v).symm.trans (heq_of_eq h), fun h =>
      eq_of_heq ((hproj v).trans h)⟩
  · intro F w W v
    have hchild : trimOccurrenceMass (C 0) F w W (v 0) = trimOccurrenceMass B F w W (φ v) :=
      trimOccurrenceMass_eq_of_heq hC F w W (hproj v).symm
    calc
      _ = ‖K‖ₑ * trimOccurrenceMass (C 0) F w W (v 0) :=
        unaryProductWithLinks_occurrenceMass_eq C K links hnil F w W v
      _ = ‖K‖ₑ * trimOccurrenceMass B F w W (φ v) := congrArg (‖K‖ₑ * ·) hchild
      _ = _ := by
        have he := markedRequestProjection_mass old new marked s ζ F w W (φ v)
        change trimOccurrenceMass B F w W (φ v) = _ at he
        let out := markedRequestProjection old new marked s ζ (φ v)
        let mass (i : (marked s).Ix) := ‖ζ‖ₑ * trimOccurrenceMass (marked s) F w W i
        have hopt (b : Option (marked s).Ix) :
            ‖K‖ₑ * b.elim 0 mass = b.elim 0 (fun i => ‖K‖ₑ * mass i) := by
          cases b <;> simp only [Option.elim, mul_zero]
        exact (congrArg (‖K‖ₑ * ·) he).trans (hopt out)

/-- For an actual inherited unary Wick label, retain the exact
predecessor if the occurrence selects the third request. The fibers
over these predecessors are singletons. The other requests have
zero mass on every cutoff and for every segment weight. -/
theorem exists_unaryOccurrenceProjection_of_requests
    {D : KernelChart} {j q n : ℕ} {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)}
    {e : SourceWord} (addr : Item5CenteredAddress a e)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (hk : addr.2.2.2.2 = .inl 0) (s : Item5RemainderSlot) (ζ : ℂ)
    (ha : addr.childRequests (D := D) H H Γ Γ mask l x 0 = unaryInheritedRequests s ζ) :
    let A := addr.addressChildren (D := D) H H Γ Γ mask g g l x old new marked
    ∃ out : A.Ix → Option (marked s).Ix,
      (∀ (v : A.Ix) (i : (marked s).Ix),
        out v = some i ↔ HEq (v 0) (unaryInheritedMarkedIndex old new marked s ζ i)) ∧
      ∀ (F : Item5Cutoff)
        (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
        (W : ENNReal) (v : A.Ix),
        trimOccurrenceMass A F w W v = (out v).elim 0
          (fun i => ‖addr.wickFactor (D := D) H H Γ Γ mask g g l x‖ₑ *
            (‖ζ‖ₑ * trimOccurrenceMass (marked s) F w W i)) := by
  let links := item5WickLinks j addr.2.1.2.val
    (Prod.snd ∘ jetKernelOneStepOccurrences addr.2.2.1 l x)
  have hnil : links = [] :=
    List.length_eq_zero_iff.mp
      (List.length_ofFn.trans
        (renormalizedVertexBBF_residual_degree addr.2.1.1.property addr.2.1.2.val).1)
  unfold addressChildren
  dsimp only
  refine exists_projection_of_unaryProduct _ _ links hnil old new marked s ζ ?_
  simp only [hk, decide_true, Bool.true_eq_false, and_false, ite_false, ha]

end TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress
