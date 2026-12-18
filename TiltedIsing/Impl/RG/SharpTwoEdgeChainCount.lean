-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdgeChainWalk
import Mathlib.Tactic

/-! # The chain count for paired two-source contractions

§5.7.2 [`sec:height-covariance`]. Every ordering of the `r` interaction vertices gives
one chirality-compatible connected pairing, the chain that visits the
vertices in that order; its ports are fixed by alternating chirality.
Conversely every connected compatible pairing arises from exactly one
ordering. Hence a sum over connected pairings that vanishes on
incompatible ones is a sum over the `r!` orderings.
-/

public section

open Classical

namespace TiltedIsing.Impl.RG

/-- The chirality on step `k` of a chain starting with chirality `a`.
Each interaction flips the chirality. -/
@[expose] def chainChirality (a : Bool) (k : ℕ) : Bool := if k % 2 = 0 then a else !a

@[simp] theorem chainChirality_zero (a : Bool) : chainChirality a 0 = a := rfl

theorem chainChirality_succ (a : Bool) (k : ℕ) :
    chainChirality a (k + 1) = !chainChirality a k := by
  unfold chainChirality
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have h' : (k + 1) % 2 = 1 := by omega
    simp [h, h']
  · have h' : (k + 1) % 2 = 0 := by omega
    simp [h, h']

theorem chainChirality_succ_left (a : Bool) (k : ℕ) :
    chainChirality a (k + 1) = chainChirality (!a) k := by
  unfold chainChirality
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have h' : (k + 1) % 2 = 1 := by omega
    simp [h, h']
  · have h' : (k + 1) % 2 = 0 := by omega
    simp [h, h']

namespace TwoSourceChainPorts

variable {V : Type*} {q r : ℕ} (C : TwoSourceChainPorts V q r)

/-- The occurrences along the chain with ordering `π`. Pair `k` joins the
outgoing end `(k, false)` of the previous step to the incoming end
`(k, true)` of vertex `π k`; the first and last ends are the sources. -/
@[expose] noncomputable def chainSlot (a : Bool) (π : Equiv.Perm (Fin r)) :
    Fin (r + 1) × Bool → Fin q
  | (k, true) => if h : k.val < r then C.port (π ⟨k.val, h⟩) (chainChirality a k.val) else C.s₁
  | (k, false) => if h : k.val = 0 then C.s₀ else
      C.port (π ⟨k.val - 1, by omega⟩) (!chainChirality a (k.val - 1))

theorem chainSlot_true_of_lt (a : Bool) (π : Equiv.Perm (Fin r)) (k : Fin (r + 1))
    (h : k.val < r) :
    C.chainSlot a π (k, true) = C.port (π ⟨k.val, h⟩) (chainChirality a k.val) := by
  simp [chainSlot, h]

theorem chainSlot_true_last (a : Bool) (π : Equiv.Perm (Fin r)) :
    C.chainSlot a π (Fin.last r, true) = C.s₁ := by
  simp [chainSlot]

theorem chainSlot_false_zero (a : Bool) (π : Equiv.Perm (Fin r)) :
    C.chainSlot a π (0, false) = C.s₀ := by
  simp [chainSlot]

theorem chainSlot_false_of_ne (a : Bool) (π : Equiv.Perm (Fin r)) (k : Fin (r + 1))
    (h : k.val ≠ 0) :
    C.chainSlot a π (k, false) =
      C.port (π ⟨k.val - 1, by omega⟩) (!chainChirality a (k.val - 1)) := by
  simp [chainSlot, h]

theorem chainSlot_injective (a : Bool) (π : Equiv.Perm (Fin r)) :
    Function.Injective (C.chainSlot a π) := by
  have hπ := π.injective
  rintro ⟨k, b⟩ ⟨k', b'⟩ h
  have hval (x y : Fin r) (hxy : π x = π y) : x.val = y.val := congrArg Fin.val (hπ hxy)
  cases b <;> cases b'
  · -- false, false
    by_cases hk : k.val = 0 <;> by_cases hk' : k'.val = 0
    · exact Prod.ext (Fin.ext (show k.val = k'.val by omega)) rfl
    · rw [C.chainSlot_false_of_ne a π k' hk', show k = 0 from Fin.ext hk,
        C.chainSlot_false_zero] at h
      exact False.elim (C.port_ne_s₀ _ _ h.symm)
    · rw [C.chainSlot_false_of_ne a π k hk, show k' = 0 from Fin.ext hk',
        C.chainSlot_false_zero] at h
      exact False.elim (C.port_ne_s₀ _ _ h)
    · rw [C.chainSlot_false_of_ne a π k hk, C.chainSlot_false_of_ne a π k' hk'] at h
      have h2 : k.val - 1 = k'.val - 1 := by simpa using hval _ _ (C.port_inj h).1
      exact Prod.ext (Fin.ext (show k.val = k'.val by omega)) rfl
  · -- false, true
    exfalso
    by_cases hk : k.val = 0 <;> by_cases hk' : k'.val < r
    · rw [show k = 0 from Fin.ext hk, C.chainSlot_false_zero, C.chainSlot_true_of_lt a π k' hk'] at h
      exact C.port_ne_s₀ _ _ h.symm
    · rw [show k = 0 from Fin.ext hk, C.chainSlot_false_zero,
        show k' = Fin.last r from Fin.ext (by have := k'.isLt; simp; omega),
        C.chainSlot_true_last] at h
      exact C.s₀_ne_s₁ h
    · rw [C.chainSlot_false_of_ne a π k hk, C.chainSlot_true_of_lt a π k' hk'] at h
      obtain ⟨h₁, h₂⟩ := C.port_inj h
      have h3 : k.val - 1 = k'.val := by simpa using hval _ _ h₁
      have hk2 : k.val = k'.val + 1 := by omega
      rw [hk2, Nat.add_sub_cancel] at h₂
      cases hc : chainChirality a k'.val <;> simp [hc] at h₂
    · rw [C.chainSlot_false_of_ne a π k hk,
        show k' = Fin.last r from Fin.ext (by have := k'.isLt; simp; omega),
        C.chainSlot_true_last] at h
      exact C.port_ne_s₁ _ _ h
  · -- true, false
    exfalso
    by_cases hk' : k'.val = 0 <;> by_cases hk : k.val < r
    · rw [show k' = 0 from Fin.ext hk', C.chainSlot_false_zero, C.chainSlot_true_of_lt a π k hk] at h
      exact C.port_ne_s₀ _ _ h
    · rw [show k' = 0 from Fin.ext hk', C.chainSlot_false_zero,
        show k = Fin.last r from Fin.ext (by have := k.isLt; simp; omega),
        C.chainSlot_true_last] at h
      exact C.s₀_ne_s₁ h.symm
    · rw [C.chainSlot_false_of_ne a π k' hk', C.chainSlot_true_of_lt a π k hk] at h
      obtain ⟨h₁, h₂⟩ := C.port_inj h
      have h3 : k.val = k'.val - 1 := by simpa using hval _ _ h₁
      have hk2 : k'.val = k.val + 1 := by omega
      rw [hk2, Nat.add_sub_cancel] at h₂
      cases hc : chainChirality a k.val <;> simp [hc] at h₂
    · rw [C.chainSlot_false_of_ne a π k' hk',
        show k = Fin.last r from Fin.ext (by have := k.isLt; simp; omega),
        C.chainSlot_true_last] at h
      exact C.port_ne_s₁ _ _ h.symm
  · -- true, true
    by_cases hk : k.val < r <;> by_cases hk' : k'.val < r
    · rw [C.chainSlot_true_of_lt a π k hk, C.chainSlot_true_of_lt a π k' hk'] at h
      have := hval _ _ (C.port_inj h).1
      exact Prod.ext (Fin.ext (show k.val = k'.val by simpa using this)) rfl
    · rw [C.chainSlot_true_of_lt a π k hk,
        show k' = Fin.last r from Fin.ext (by have := k'.isLt; simp; omega),
        C.chainSlot_true_last] at h
      exact False.elim (C.port_ne_s₁ _ _ h)
    · rw [C.chainSlot_true_of_lt a π k' hk',
        show k = Fin.last r from Fin.ext (by have := k.isLt; simp; omega),
        C.chainSlot_true_last] at h
      exact False.elim (C.port_ne_s₁ _ _ h.symm)
    · exact Prod.ext (Fin.ext (show k.val = k'.val by have := k.isLt; have := k'.isLt; omega)) rfl

theorem chainSlot_bijective (a : Bool) (π : Equiv.Perm (Fin r)) :
    Function.Bijective (C.chainSlot a π) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨C.chainSlot_injective a π, ?_⟩
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, C.card]
  ring

/-- The slots of the chain as an equivalence with the occurrences. -/
@[expose] noncomputable def chainSlotEquiv (a : Bool) (π : Equiv.Perm (Fin r)) :
    (Fin (r + 1) × Bool) ≃ Fin q :=
  Equiv.ofBijective _ (C.chainSlot_bijective a π)

/-- Exchange of the two ends of each chain pair. -/
@[expose] def chainSideSwap : Bool ≃ Bool := ⟨not, not, Bool.not_not, Bool.not_not⟩

/-- The chain pairing with ordering `π`: each pair of chain ends is contracted. -/
@[expose] noncomputable def chainPairing (a : Bool) (π : Equiv.Perm (Fin r)) :
    Equiv.Perm (Fin q) :=
  (C.chainSlotEquiv a π).symm.trans
    (((Equiv.refl (Fin (r + 1))).prodCongr chainSideSwap).trans (C.chainSlotEquiv a π))

theorem chainPairing_slot (a : Bool) (π : Equiv.Perm (Fin r)) (k : Fin (r + 1)) (b : Bool) :
    C.chainPairing a π (C.chainSlot a π (k, b)) = C.chainSlot a π (k, !b) := by
  change (C.chainSlotEquiv a π) (((Equiv.refl (Fin (r + 1))).prodCongr chainSideSwap)
      ((C.chainSlotEquiv a π).symm (C.chainSlotEquiv a π (k, b)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem chainSlot_surjective (a : Bool) (π : Equiv.Perm (Fin r)) (x : Fin q) :
    ∃ k b, C.chainSlot a π (k, b) = x := by
  obtain ⟨⟨k, b⟩, h⟩ := (C.chainSlot_bijective a π).2 x
  exact ⟨k, b, h⟩

theorem chainPairing_involutive (a : Bool) (π : Equiv.Perm (Fin r)) :
    Function.Involutive (C.chainPairing a π) := by
  intro x
  obtain ⟨k, b, rfl⟩ := C.chainSlot_surjective a π x
  rw [C.chainPairing_slot, C.chainPairing_slot, Bool.not_not]

theorem chainPairing_ne_self (a : Bool) (π : Equiv.Perm (Fin r)) (x : Fin q) :
    C.chainPairing a π x ≠ x := by
  obtain ⟨k, b, rfl⟩ := C.chainSlot_surjective a π x
  rw [C.chainPairing_slot]
  intro h
  have := C.chainSlot_injective a π h
  cases b <;> simp at this

section Chirality

variable (χ : Fin q → Bool) (hχ : ∀ j c, χ (C.port j c) = c)
include hχ

/-- Chirality of the incoming end of pair `k`. -/
theorem chirality_chainSlot_true_of_lt (π : Equiv.Perm (Fin r)) (k : Fin (r + 1))
    (h : k.val < r) :
    χ (C.chainSlot (χ C.s₀) π (k, true)) = chainChirality (χ C.s₀) k.val := by
  rw [C.chainSlot_true_of_lt _ π k h, hχ]

/-- Chirality of the outgoing end of pair `k`. -/
theorem chirality_chainSlot_false (π : Equiv.Perm (Fin r)) (k : Fin (r + 1)) :
    χ (C.chainSlot (χ C.s₀) π (k, false)) = chainChirality (χ C.s₀) k.val := by
  by_cases hk : k.val = 0
  · rw [show k = 0 from Fin.ext hk, C.chainSlot_false_zero]
    simp
  · rw [C.chainSlot_false_of_ne _ π k hk, hχ]
    obtain ⟨m, hm⟩ : ∃ m, k.val = m + 1 := ⟨k.val - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel, chainChirality_succ]

/-- The chain pairing preserves chirality exactly when the last step
arrives with the chirality of the second source. -/
theorem chainPairing_compatible (π : Equiv.Perm (Fin r))
    (hb : χ C.s₁ = chainChirality (χ C.s₀) r) (x : Fin q) :
    χ (C.chainPairing (χ C.s₀) π x) = χ x := by
  have hpair (k : Fin (r + 1)) :
      χ (C.chainSlot (χ C.s₀) π (k, true)) = χ (C.chainSlot (χ C.s₀) π (k, false)) := by
    rw [C.chirality_chainSlot_false χ hχ]
    by_cases hk : k.val < r
    · exact C.chirality_chainSlot_true_of_lt χ hχ π k hk
    · rw [show k = Fin.last r from Fin.ext (by have := k.isLt; simp; omega),
        C.chainSlot_true_last, hb]
      simp
  obtain ⟨k, b, rfl⟩ := C.chainSlot_surjective (χ C.s₀) π x
  rw [C.chainPairing_slot]
  cases b
  · rw [Bool.not_false]
    exact hpair k
  · rw [Bool.not_true]
    exact (hpair k).symm

/-- If the parity condition fails, the last pair of every chain is
incompatible. -/
theorem chainPairing_incompatible (π : Equiv.Perm (Fin r))
    (hb : χ C.s₁ ≠ chainChirality (χ C.s₀) r) :
    χ (C.chainPairing (χ C.s₀) π C.s₁) ≠ χ C.s₁ := by
  rw [← C.chainSlot_true_last (χ C.s₀) π, C.chainPairing_slot, Bool.not_true,
    C.chirality_chainSlot_false χ hχ, C.chainSlot_true_last]
  simpa using hb.symm

end Chirality

/-- The chain pairing is connected: it joins the first source to the
vertices in the order `π` and then to the second source. -/
theorem chainPairing_connected (a : Bool) (π : Equiv.Perm (Fin r)) :
    (diracWickContractionGraph C.owner C.owner (C.chainPairing a π)).Connected := by
  let G := diracWickContractionGraph C.owner C.owner (C.chainPairing a π)
  have hadj (k : Fin (r + 1))
      (hne : C.owner (C.chainSlot a π (k, false)) ≠ C.owner (C.chainSlot a π (k, true))) :
      G.Adj (C.owner (C.chainSlot a π (k, false))) (C.owner (C.chainSlot a π (k, true))) := by
    refine ⟨hne, C.chainSlot a π (k, true), Or.inl ⟨?_, rfl⟩⟩
    rw [C.chainPairing_slot]
    rfl
  have hvtx : ∀ (k : ℕ) (hk : k < r), G.Reachable C.v₀ (C.vtx (π ⟨k, hk⟩)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h := hadj 0 (by
        rw [C.chainSlot_false_zero, C.chainSlot_true_of_lt a π 0 (by simpa using hk),
          C.owner_s₀, C.owner_port]
        exact (C.vtx_ne_v₀ _).symm)
      rw [C.chainSlot_false_zero, C.chainSlot_true_of_lt a π 0 (by simpa using hk),
        C.owner_s₀, C.owner_port] at h
      exact h.reachable
    | succ k ih =>
      intro hk
      have hk' : k < r := by omega
      let K : Fin (r + 1) := ⟨k + 1, by omega⟩
      have hf : C.owner (C.chainSlot a π (K, false)) = C.vtx (π ⟨k, hk'⟩) := by
        rw [C.chainSlot_false_of_ne a π K (by simp [K]), C.owner_port]
        rfl
      have ht : C.owner (C.chainSlot a π (K, true)) = C.vtx (π ⟨k + 1, hk⟩) := by
        rw [C.chainSlot_true_of_lt a π K (by simpa [K] using hk), C.owner_port]
      have hne : C.owner (C.chainSlot a π (K, false)) ≠ C.owner (C.chainSlot a π (K, true)) := by
        rw [hf, ht]
        intro he
        have := congrArg Fin.val (π.injective (C.vtx_injective he))
        simp at this
      have h := hadj K hne
      rw [hf, ht] at h
      exact (ih hk').trans h.reachable
  have hv₁ : G.Reachable C.v₀ C.v₁ := by
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr
      have h := hadj 0 (by
        rw [C.chainSlot_false_zero, show (0 : Fin 1) = Fin.last 0 from rfl,
          C.chainSlot_true_last, C.owner_s₀, C.owner_s₁]
        exact C.v₀_ne_v₁)
      rw [C.chainSlot_false_zero, show (0 : Fin 1) = Fin.last 0 from rfl,
        C.chainSlot_true_last, C.owner_s₀, C.owner_s₁] at h
      exact h.reachable
    · have hf : C.owner (C.chainSlot a π (Fin.last r, false)) = C.vtx (π ⟨r - 1, by omega⟩) := by
        rw [C.chainSlot_false_of_ne a π (Fin.last r) (by simp; omega), C.owner_port]
        rfl
      have hne : C.owner (C.chainSlot a π (Fin.last r, false)) ≠
          C.owner (C.chainSlot a π (Fin.last r, true)) := by
        rw [hf, C.chainSlot_true_last, C.owner_s₁]
        exact C.vtx_ne_v₁ _
      have h := hadj (Fin.last r) hne
      rw [hf, C.chainSlot_true_last, C.owner_s₁] at h
      exact (hvtx (r - 1) (by omega)).trans h.reachable
  have hall (v : V) : G.Reachable C.v₀ v := by
    rcases C.vertex_cover v with rfl | rfl | ⟨j, rfl⟩
    · exact SimpleGraph.Reachable.refl _
    · exact hv₁
    · have h := hvtx (π.symm j).val (π.symm j).isLt
      simpa using h
  have : Nonempty V := ⟨C.v₀⟩
  exact ⟨fun u v => (hall u).symm.trans (hall v)⟩

/-- The walk of the chain pairing reads the incoming ends in order. -/
theorem walk_chainPairing_pow (a : Bool) (π : Equiv.Perm (Fin r)) (k : ℕ) (hk : k ≤ r) :
    (C.walk (C.chainPairing a π) ^ (k + 1)) C.s₀ = C.chainSlot a π (⟨k, by omega⟩, true) := by
  induction k with
  | zero =>
    rw [zero_add, pow_one, walk_apply, C.other_s₀, ← C.chainSlot_false_zero a π,
      C.chainPairing_slot]
    rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), walk_apply,
      C.chainSlot_true_of_lt a π ⟨k, by omega⟩ (by simp; omega), C.other_port]
    have h : C.port (π ⟨k, by omega⟩) (!chainChirality a k) =
        C.chainSlot a π (⟨k + 1, by omega⟩, false) := by
      rw [C.chainSlot_false_of_ne a π ⟨k + 1, by omega⟩ (by simp)]
      rfl
    rw [h, C.chainPairing_slot]
    rfl

/-- The vertex order read off a pairing by walking from the first source. -/
@[expose] noncomputable def chainOrder (σ : Equiv.Perm (Fin q)) (i : Fin r) : Fin r :=
  if h : ∃ j c, (C.walk σ ^ (i.val + 1)) C.s₀ = C.port j c then h.choose else i

theorem chainOrder_spec (σ : Equiv.Perm (Fin q)) (i : Fin r) {j : Fin r} {c : Bool}
    (h : (C.walk σ ^ (i.val + 1)) C.s₀ = C.port j c) : C.chainOrder σ i = j := by
  have hex : ∃ j c, (C.walk σ ^ (i.val + 1)) C.s₀ = C.port j c := ⟨j, c, h⟩
  unfold chainOrder
  rw [dif_pos hex]
  obtain ⟨c', hc'⟩ := hex.choose_spec
  exact (C.port_inj (hc'.symm.trans h)).1

theorem chainOrder_chainPairing (a : Bool) (π : Equiv.Perm (Fin r)) (i : Fin r) :
    C.chainOrder (C.chainPairing a π) i = π i := by
  apply C.chainOrder_spec _ i (c := chainChirality a i.val)
  rw [C.walk_chainPairing_pow a π i.val i.isLt.le,
    C.chainSlot_true_of_lt a π ⟨i.val, by omega⟩ i.isLt]

theorem chainPairing_injective (a : Bool) : Function.Injective (C.chainPairing a) := by
  intro π π' h
  apply Equiv.ext
  intro i
  rw [← C.chainOrder_chainPairing a π i, ← C.chainOrder_chainPairing a π' i, h]

section Recover

variable {σ : Equiv.Perm (Fin q)} (hinv : Function.Involutive σ) (hfix : ∀ i, σ i ≠ i)
  (hconn : (diracWickContractionGraph C.owner C.owner σ).Connected)
  (χ : Fin q → Bool) (hχ : ∀ j c, χ (C.port j c) = c) (hcompat : ∀ x, χ (σ x) = χ x)
include hinv hconn hχ hcompat

/-- A compatible connected pairing alternates chirality along its walk. -/
theorem chirality_walk_pow (k : ℕ) (hk : k ≤ r) :
    χ ((C.walk σ ^ (k + 1)) C.s₀) = chainChirality (χ C.s₀) k := by
  induction k with
  | zero => rw [zero_add, pow_one, walk_apply, C.other_s₀, hcompat, chainChirality_zero]
  | succ k ih =>
    obtain ⟨j, c, hjc⟩ := C.walk_pow_isPort hinv hconn (n := k + 1) (by omega) (by omega)
    rw [pow_succ', Equiv.Perm.mul_apply, walk_apply, hcompat, hjc, C.other_port, hχ,
      chainChirality_succ, ← ih (by omega), hjc, hχ]

/-- The parity condition holds for every compatible connected pairing. -/
theorem chirality_s₁_eq : χ C.s₁ = chainChirality (χ C.s₀) r := by
  rw [← C.walk_pow_half hinv hconn]
  exact C.chirality_walk_pow hinv hconn χ hχ hcompat r le_rfl

theorem chainOrder_injective : Function.Injective (C.chainOrder σ) := by
  intro i i' h
  obtain ⟨j, c, hjc⟩ := C.walk_pow_isPort hinv hconn (n := i.val + 1) (by omega) i.isLt
  obtain ⟨j', c', hjc'⟩ := C.walk_pow_isPort hinv hconn (n := i'.val + 1) (by omega) i'.isLt
  rw [C.chainOrder_spec σ i hjc, C.chainOrder_spec σ i' hjc'] at h
  subst h
  have := C.walk_pow_owner_injOn hinv hconn (by omega) i.isLt (by omega) i'.isLt
    (by rw [hjc, hjc', C.owner_port, C.owner_port])
  exact Fin.ext (by omega)

/-- The recovered ordering as a permutation. -/
@[expose] noncomputable def chainOrderPerm : Equiv.Perm (Fin r) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp
    (C.chainOrder_injective hinv hconn χ hχ hcompat))

theorem chainOrderPerm_apply (i : Fin r) :
    C.chainOrderPerm hinv hconn χ hχ hcompat i = C.chainOrder σ i := rfl

/-- Every compatible connected pairing is the chain pairing of its walk order. -/
theorem chainPairing_chainOrderPerm :
    C.chainPairing (χ C.s₀) (C.chainOrderPerm hinv hconn χ hχ hcompat) = σ := by
  let π := C.chainOrderPerm hinv hconn χ hχ hcompat
  have htrue (k : Fin (r + 1)) :
      C.chainSlot (χ C.s₀) π (k, true) = (C.walk σ ^ (k.val + 1)) C.s₀ := by
    by_cases hk : k.val < r
    · rw [C.chainSlot_true_of_lt _ π k hk]
      obtain ⟨j, c, hjc⟩ := C.walk_pow_isPort hinv hconn (n := k.val + 1) (by omega) hk
      have hπ : π ⟨k.val, hk⟩ = j := C.chainOrder_spec σ ⟨k.val, hk⟩ hjc
      have hc : c = chainChirality (χ C.s₀) k.val := by
        rw [← hχ j c, ← hjc]
        exact C.chirality_walk_pow hinv hconn χ hχ hcompat k.val hk.le
      rw [hπ, hjc, hc]
    · have hk' : k.val = r := by have := k.isLt; omega
      rw [show k = Fin.last r from Fin.ext (by simpa using hk'), C.chainSlot_true_last]
      simp only [Fin.val_last]
      exact (C.walk_pow_half hinv hconn).symm
  have hfalse (k : Fin (r + 1)) :
      C.chainSlot (χ C.s₀) π (k, false) = C.other ((C.walk σ ^ k.val) C.s₀) := by
    by_cases hk : k.val = 0
    · rw [show k = 0 from Fin.ext hk, C.chainSlot_false_zero]
      simp [C.other_s₀]
    · obtain ⟨m, hm⟩ : ∃ m, k.val = m + 1 := ⟨k.val - 1, by omega⟩
      have hmr : m < r := by have := k.isLt; omega
      have h := htrue ⟨m, by omega⟩
      rw [C.chainSlot_true_of_lt _ π ⟨m, by omega⟩ hmr] at h
      dsimp only at h
      rw [C.chainSlot_false_of_ne _ π k hk]
      have e1 : (⟨k.val - 1, by omega⟩ : Fin r) = ⟨m, hmr⟩ := Fin.ext (by simp; omega)
      have e2 : k.val - 1 = m := by omega
      rw [e1, e2, hm, ← h, C.other_port]
  have hσ (k : Fin (r + 1)) (b : Bool) :
      σ (C.chainSlot (χ C.s₀) π (k, b)) = C.chainSlot (χ C.s₀) π (k, !b) := by
    cases b
    · rw [Bool.not_false, htrue, hfalse, pow_succ', Equiv.Perm.mul_apply, walk_apply]
    · rw [Bool.not_true, htrue, hfalse, pow_succ', Equiv.Perm.mul_apply,
        C.contract_walk hinv]
  apply Equiv.ext
  intro x
  obtain ⟨k, b, rfl⟩ := C.chainSlot_surjective (χ C.s₀) π x
  rw [C.chainPairing_slot, hσ]

end Recover

/-- Sum over connected pairings, for a summand vanishing on pairings that
do not preserve chirality, as a sum over the orderings of the
interaction vertices. -/
theorem sum_connectedPairings_eq_sum_chainPairing {M : Type*} [AddCommMonoid M]
    (χ : Fin q → Bool) (hχ : ∀ j c, χ (C.port j c) = c)
    (F : Equiv.Perm (Fin q) → M)
    (hF : ∀ σ : Equiv.Perm (Fin q),
      (diracWickContractionGraph C.owner C.owner σ).Connected →
      Function.Involutive σ → (∀ i, σ i ≠ i) → (∃ x, χ (σ x) ≠ χ x) → F σ = 0) :
    (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin q))).filter (fun σ =>
        (diracWickContractionGraph C.owner C.owner σ).Connected ∧
          Function.Involutive σ ∧ ∀ i, σ i ≠ i), F σ) =
      ∑ π : Equiv.Perm (Fin r), F (C.chainPairing (χ C.s₀) π) := by
  let D := (Finset.univ : Finset (Equiv.Perm (Fin q))).filter (fun σ =>
    (diracWickContractionGraph C.owner C.owner σ).Connected ∧
      Function.Involutive σ ∧ ∀ i, σ i ≠ i)
  by_cases hb : χ C.s₁ = chainChirality (χ C.s₀) r
  · let E := D.filter (fun σ => ∀ x, χ (σ x) = χ x)
    have hDE : (∑ σ ∈ D, F σ) = ∑ σ ∈ E, F σ := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro σ hσD hσE
      have hD := (Finset.mem_filter.mp hσD).2
      have hnot : ¬ ∀ x, χ (σ x) = χ x := fun h => hσE (Finset.mem_filter.mpr ⟨hσD, h⟩)
      exact hF σ hD.1 hD.2.1 hD.2.2 (not_forall.mp hnot)
    change (∑ σ ∈ D, F σ) = _
    rw [hDE]
    symm
    apply Finset.sum_bij (fun π _ => C.chainPairing (χ C.s₀) π)
    · intro π _
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        C.chainPairing_connected _ π, C.chainPairing_involutive _ π,
        C.chainPairing_ne_self _ π⟩, C.chainPairing_compatible χ hχ π hb⟩
    · intro π _ π' _ h
      exact C.chainPairing_injective _ h
    · intro σ hσ
      obtain ⟨hσD, hcompat⟩ := Finset.mem_filter.mp hσ
      obtain ⟨_, hconn, hinv, hfix⟩ := Finset.mem_filter.mp hσD
      exact ⟨C.chainOrderPerm hinv hconn χ hχ hcompat, Finset.mem_univ _,
        C.chainPairing_chainOrderPerm hinv hconn χ hχ hcompat⟩
    · intro π _
      rfl
  · change (∑ σ ∈ D, F σ) = _
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro π _
      exact hF _ (C.chainPairing_connected _ π) (C.chainPairing_involutive _ π)
        (C.chainPairing_ne_self _ π) ⟨C.s₁, C.chainPairing_incompatible χ hχ π hb⟩
    · intro σ hσ
      obtain ⟨_, hconn, hinv, hfix⟩ := Finset.mem_filter.mp hσ
      apply hF σ hconn hinv hfix
      by_contra hall
      push_neg at hall
      exact hb (C.chirality_s₁_eq hinv hconn χ hχ hall)

end TwoSourceChainPorts

end TiltedIsing.Impl.RG
