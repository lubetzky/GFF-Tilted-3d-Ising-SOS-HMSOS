-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthVanishing
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryAddressMass

import Mathlib.Tactic

/-! # The selected child at its own chronological birth -/

public section

open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress

open Classical Item5ChildRequest

/-- The actual selected request list at a chronological birth contains
the local difference and the incoming ratio mark. Its recursive marked
request vanishes on every cutoff. Both surviving requests keep their
original weights and predecessor selection. -/
theorem cutoffMass_birthChild_eq {D : KernelChart} {j r q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}
    (addr : Item5CenteredAddress a e) (X Y : Item5PrimitivePrefix D)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (k : Fin (r + 1)) (hk : addr.2.2.2.2 = .inl k)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) :
    let old := X.replaceBefore Y j
    let new := X.replaceBefore Y (j + 1)
    let H : Hist j := fun i => old.history i.val
    let K : Hist j := fun i => new.history i.val
    let s := addr.childSlot l x k
    let c := addr.2.2.2.1 k (Finset.mem_univ k)
    let pos := jetKernelOneStepOccurrences addr.2.2.1 l x
    let G := Item5CenteredState.localState D
    let localValue (h : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) :=
      G.childPart h Γ s.word c a mask k pos (.inr ())
    let z (h : Hist j) := if c = .regular ∧ mask k s.legs then
      (1 + KernelChart.z h)⁻¹ ^ (s.degree / 2) else 0
    let requests := addr.childRequests (D := D) H K (old.source j) (new.source j) mask l x k
    (addressList (old.addressRemainder j) (new.addressRemainder j)
      (old.addressRemainderChange new j) none requests).cutoffMass F w =
      (Item5AddressFamily.single (localValue K (new.source j) -
        localValue H (old.source j))).cutoffMass F w +
      ‖z K - z H‖ₑ * (old.addressRemainder j s).cutoffMass F w := by
  classical
  intro old new H K s c pos G localValue z requests
  let O := old.addressRemainder j
  let N := new.addressRemainder j
  let B := old.addressRemainderChange new j
  let R := [Item5ChildRequest.localTerm (localValue K (new.source j) - localValue H (old.source j)),
    .oldRemainder s (z K - z H), .markedRemainder s (z K)]
  have hr : requests = R := by
    simp only [requests, childRequests, hk, ite_true, R, localValue, G, s, c, pos, z]
  have hz : (B s).cutoffMass F w = 0 := by
    have he (i : (B s).Ix) : (B s).coefficient i = 0 :=
      X.coefficient_addressRemainderChange_eq_zero_at_birth Y j s i
    simp only [Item5AddressFamily.cutoffMass, he, enorm_zero, zero_mul, Finset.sum_const_zero]
  rw [hr, addressList, Item5AddressFamily.cutoffMass_bind]
  change (∑ i : Fin 3, (addressFamily O N B none (R.get i)).cutoffMass F w) = _
  have h₀ : R.get 0 = .localTerm (localValue K (new.source j) - localValue H (old.source j)) := rfl
  have h₁ : R.get 1 = .oldRemainder s (z K - z H) := rfl
  have h₂ : R.get 2 = .markedRemainder s (z K) := rfl
  rw [Fin.sum_univ_three, h₀, h₁, h₂]
  simp only [addressFamily, Item5AddressFamily.cutoffMass_scale, hz, mul_zero, add_zero, O]

end TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress
