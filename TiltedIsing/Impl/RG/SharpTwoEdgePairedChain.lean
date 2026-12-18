-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdgeChainCount
public import TiltedIsing.Impl.RG.SharpTwoEdgeLocalizedTrees
import Mathlib.Tactic

/-! # The paired two-source Wick weight is the ordered chain

§5.7.2 [`sec:height-covariance`]. On the finite torus at fixed cutoff, the part of the
connected two-source Wick expansion whose cycles are all free current pairs
is evaluated exactly. A pair of density insertions contributes the negative
bubble when the chiralities agree and the transfers cancel; the connected
pairings are the chains of `chainPairing`, one for each ordering of the
interaction vertices; along a chain the transfers are all fixed by the first
source. Summed over the interaction transfers this gives `r!` times the
alternating chain, which cancels the exponential factor `1/r!`.
-/

public section

open Classical

namespace TiltedIsing.Impl.RG

/-- The Wick weight of a single free pair of density insertions. It vanishes
unless the chiralities agree and the transfers cancel; then it is the
negative bubble with one inverse area. -/
theorem referenceDensityGroupedCycleWeight_pair
    {A : Type*} [Fintype A] [DecidableEq A]
    (L : ℝ) (hL : 0 < L) (N : ℕ) (χ : A → Bool) (p : A → ℤ × ℤ)
    (i j : A) (hij : i ≠ j) (hall : ∀ k, k = i ∨ k = j) :
    referenceDensityGroupedCycleWeight
      (fun k => referenceDensityTorusDensityMatrix L hL N (χ k) (p k))
      (fun k => (L : ℂ)^2 * referenceDensityPropagatorMultiplier L hL N
        (referenceDensityTorusDecode L hL N k).1 (referenceDensityTorusDecode L hL N k).2) =
      if χ i = χ j ∧ p i + p j = 0 then
        -(((L : ℂ)^2)⁻¹ * referenceDensityTorusBubble L hL N (χ i) (p i)) else 0 := by
  have huniv : (Finset.univ : Finset A) = {i, j} := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hall k
  have hcard : Fintype.card A = 2 := by
    rw [← Finset.card_univ, huniv, Finset.card_pair hij]
  have hsum : (∑ k, p k) = p i + p j := by
    rw [huniv, Finset.sum_pair hij]
  split_ifs with h
  · obtain ⟨hχ, hp⟩ := h
    have hfun : (fun k => referenceDensityTorusDensityMatrix L hL N (χ k) (p k)) =
        (fun k => referenceDensityTorusDensityMatrix L hL N (χ i)
          (if k = i then p i else -p i)) := by
      funext k
      rcases hall k with rfl | rfl
      · simp
      · rw [if_neg hij.symm, ← hχ, eq_neg_of_add_eq_zero_right hp]
    rw [hfun]
    exact referenceDensityGroupedCycleWeight_eq_pairBubble L hL N (χ i) hcard i j hij (p i)
  · by_cases hp : p i + p j = 0
    · have hχ : χ i ≠ χ j := fun hχ => h ⟨hχ, hp⟩
      unfold referenceDensityGroupedCycleWeight
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro σ _
      have he := referenceDensityCycleOrderWeight_eq_zero_of_mixedChirality L hL N χ
        σ.val σ.property p ⟨i, j, hχ⟩
      dsimp only at he
      rw [he, mul_zero]
    · exact referenceDensityGroupedCycleWeight_eq_zero_of_totalTransfer_ne_zero L hL N χ p
        (by rw [hsum]; exact hp)

/-- A partition into pairs has just one permutation representative. -/
theorem referenceDensity_pairPermutation_eq_of_setoid_eq
    {q : ℕ} (σ τ : Equiv.Perm (Fin q))
    (hInv : Function.Involutive σ) (hFixed : ∀ i, σ i ≠ i)
    (hSame : Equiv.Perm.SameCycle.setoid σ = Equiv.Perm.SameCycle.setoid τ) :
    σ = τ := by
  apply Equiv.ext
  intro i
  have hτ₁ : τ.SameCycle i (σ i) := by
    change (Equiv.Perm.SameCycle.setoid τ).r i (σ i)
    rw [← hSame]
    exact (Equiv.Perm.SameCycle.refl σ i).apply_right
  have hτ₂ : σ.SameCycle i (τ i) := by
    change (Equiv.Perm.SameCycle.setoid σ).r i (τ i)
    rw [hSame]
    exact (Equiv.Perm.SameCycle.refl τ i).apply_right
  obtain ⟨n, hn⟩ := hτ₂
  rcases Equiv.Perm.zpow_apply_eq_of_apply_apply_eq_self (hInv i) n with h | h
  · exact False.elim (hFixed i (hτ₁.eq_of_left (hn.symm.trans h)).symm)
  · exact (hn.symm.trans h).symm

/-- The paired Wick weight as a sum over connected pairings. Each pairing
is counted once, through its cycle partition. -/
theorem referenceDensityTorusPairedWickWeight_eq_sum_pairings
    (L : ℝ) (hL : 0 < L) (N : ℕ) {r q : ℕ}
    (owner : Fin q → Fin 2 ⊕ₗ Fin r) (χ : Fin q → Bool) (p : Fin q → ℤ × ℤ) :
    referenceDensityTorusPairedWickWeight L hL N owner χ p =
      ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin q))).filter (fun σ =>
          (diracWickContractionGraph owner owner σ).Connected ∧
            Function.Involutive σ ∧ ∀ i, σ i ≠ i),
        ∏ j : Quotient (Equiv.Perm.SameCycle.setoid σ), referenceDensityGroupedCycleWeight
          (fun i : {i : Fin q // Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = j} =>
            referenceDensityTorusDensityMatrix L hL N (χ i.val) (p i.val))
          (fun k => (L : ℂ)^2 * referenceDensityPropagatorMultiplier L hL N
            (referenceDensityTorusDecode L hL N k).1 (referenceDensityTorusDecode L hL N k).2) := by
  let P := Equiv.Perm.SameCycle.setoid (α := Fin q)
  let D := (Finset.univ : Finset (Equiv.Perm (Fin q))).filter (fun σ =>
    (diracWickContractionGraph owner owner σ).Connected ∧ Function.Involutive σ ∧ ∀ i, σ i ≠ i)
  let f : Setoid (Fin q) → ℂ := fun S => ∏ j : Quotient S, referenceDensityGroupedCycleWeight
    (fun i : {i : Fin q // Quotient.mk S i = j} =>
      referenceDensityTorusDensityMatrix L hL N (χ i.val) (p i.val))
    (fun k => (L : ℂ)^2 * referenceDensityPropagatorMultiplier L hL N
      (referenceDensityTorusDecode L hL N k).1 (referenceDensityTorusDecode L hL N k).2)
  have hinj : Set.InjOn P D := by
    intro σ hσ τ _ h
    have hσ' := (Finset.mem_filter.mp hσ).2
    exact referenceDensity_pairPermutation_eq_of_setoid_eq σ τ hσ'.2.1 hσ'.2.2 h
  unfold referenceDensityTorusPairedWickWeight
  change (∑ S ∈ (Finset.univ : Finset (Equiv.Perm (Fin q))).image P,
    if ∃ σ, P σ = S ∧ (diracWickContractionGraph owner owner σ).Connected ∧
      Function.Involutive σ ∧ ∀ i, σ i ≠ i then f S else 0) = ∑ σ ∈ D, f (P σ)
  rw [← Finset.sum_image hinj, ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext S
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, D]
  constructor
  · rintro ⟨_, σ, hS, hσ⟩
    exact ⟨σ, hσ, hS⟩
  · rintro ⟨σ, hσ, hS⟩
    exact ⟨⟨σ, hS⟩, σ, hS, hσ⟩

namespace TwoSourceChainPorts

variable {V : Type*} {q r : ℕ} (C : TwoSourceChainPorts V q r)

/-- The class of pair `k` of a chain pairing. -/
@[expose] noncomputable def chainPairClass (a : Bool) (π : Equiv.Perm (Fin r))
    (k : Fin (r + 1)) : Quotient (Equiv.Perm.SameCycle.setoid (C.chainPairing a π)) :=
  Quotient.mk _ (C.chainSlot a π (k, false))

theorem chainPairClass_true (a : Bool) (π : Equiv.Perm (Fin r)) (k : Fin (r + 1)) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid (C.chainPairing a π)) (C.chainSlot a π (k, true)) =
      C.chainPairClass a π k := by
  apply Quotient.sound
  change (C.chainPairing a π).SameCycle _ _
  have h := (Equiv.Perm.SameCycle.refl (C.chainPairing a π) (C.chainSlot a π (k, true))).apply_right
  rwa [C.chainPairing_slot, Bool.not_true] at h

theorem mem_chainPairClass (a : Bool) (π : Equiv.Perm (Fin r)) (k : Fin (r + 1)) (x : Fin q)
    (hx : Quotient.mk (Equiv.Perm.SameCycle.setoid (C.chainPairing a π)) x =
      C.chainPairClass a π k) :
    x = C.chainSlot a π (k, false) ∨ x = C.chainSlot a π (k, true) := by
  have h : (C.chainPairing a π).SameCycle (C.chainSlot a π (k, false)) x :=
    (Quotient.exact hx).symm
  obtain ⟨n, hn⟩ := h
  rcases Equiv.Perm.zpow_apply_eq_of_apply_apply_eq_self
      (C.chainPairing_involutive a π (C.chainSlot a π (k, false))) n with h | h
  · exact Or.inl (hn.symm.trans h)
  · rw [C.chainPairing_slot, Bool.not_false] at h
    exact Or.inr (hn.symm.trans h)

theorem chainPairClass_bijective (a : Bool) (π : Equiv.Perm (Fin r)) :
    Function.Bijective (C.chainPairClass a π) := by
  constructor
  · intro k k' h
    rcases C.mem_chainPairClass a π k (C.chainSlot a π (k', false)) h.symm with h' | h'
    · exact ((Prod.ext_iff.mp (C.chainSlot_injective a π h')).1).symm
    · have := (Prod.ext_iff.mp (C.chainSlot_injective a π h')).2
      simp at this
  · intro c
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    obtain ⟨k, b, rfl⟩ := C.chainSlot_surjective a π x
    refine ⟨k, ?_⟩
    cases b
    · rfl
    · exact (C.chainPairClass_true a π k).symm

/-- The Wick weight of a chain pairing is the product of its pair weights. -/
theorem chainPairing_cycleWeight (L : ℝ) (hL : 0 < L) (N : ℕ) (χ : Fin q → Bool)
    (p : Fin q → ℤ × ℤ) (a : Bool) (π : Equiv.Perm (Fin r)) :
    let σ := C.chainPairing a π
    (∏ j : Quotient (Equiv.Perm.SameCycle.setoid σ), referenceDensityGroupedCycleWeight
      (fun i : {i : Fin q // Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = j} =>
        referenceDensityTorusDensityMatrix L hL N (χ i.val) (p i.val))
      (fun k => (L : ℂ)^2 * referenceDensityPropagatorMultiplier L hL N
        (referenceDensityTorusDecode L hL N k).1 (referenceDensityTorusDecode L hL N k).2)) =
      ∏ k : Fin (r + 1),
        let x := C.chainSlot a π (k, false)
        let y := C.chainSlot a π (k, true)
        if χ x = χ y ∧ p x + p y = 0 then
          -(((L : ℂ)^2)⁻¹ * referenceDensityTorusBubble L hL N (χ x) (p x)) else 0 := by
  intro σ
  rw [← (Fintype.prod_bijective _ (C.chainPairClass_bijective a π) _ _ (fun _ => rfl))]
  apply Finset.prod_congr rfl
  intro k _
  let A := {i : Fin q // Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = C.chainPairClass a π k}
  let i₀ : A := ⟨C.chainSlot a π (k, false), rfl⟩
  let i₁ : A := ⟨C.chainSlot a π (k, true), C.chainPairClass_true a π k⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    have h' : C.chainSlot a π (k, false) = C.chainSlot a π (k, true) := congrArg Subtype.val h
    have := (Prod.ext_iff.mp (C.chainSlot_injective a π h')).2
    simp at this
  have hall (z : A) : z = i₀ ∨ z = i₁ := by
    rcases C.mem_chainPairClass a π k z.val z.property with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  exact referenceDensityGroupedCycleWeight_pair L hL N (fun z : A => χ z.val)
    (fun z : A => p z.val) i₀ i₁ hne hall

end TwoSourceChainPorts

end TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.RG

/-- The difference set of retained modes is symmetric. -/
theorem referenceDensityTorusDifferenceSet_neg (L : ℝ) (hL : 0 < L) (N : ℕ) {p : ℤ × ℤ}
    (hp : p ∈ referenceDensityTorusDifferenceSet L hL N) :
    -p ∈ referenceDensityTorusDifferenceSet L hL N := by
  unfold referenceDensityTorusDifferenceSet at hp ⊢
  obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hp
  refine Finset.mem_image.mpr ⟨(j, i), Finset.mem_univ _, ?_⟩
  ext <;> simp

/-- The bubble vanishes at a transfer which is not a difference of retained modes. -/
theorem referenceDensityTorusBubble_eq_zero_of_not_mem (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool)
    {p : ℤ × ℤ} (hp : p ∉ referenceDensityTorusDifferenceSet L hL N) :
    referenceDensityTorusBubble L hL N ω p = 0 := by
  unfold referenceDensityTorusBubble
  rw [Finset.sum_eq_zero, mul_zero]
  intro k _
  have hk : k.1 + p ∉ referenceDensityRetainedModeSet L N := by
    intro hk
    apply hp
    unfold referenceDensityTorusDifferenceSet
    refine Finset.mem_image.mpr ⟨(⟨k.1 + p, hk⟩, k), Finset.mem_univ _, ?_⟩
    ext <;> simp
  have hz : referenceDensityCutoffMultiplier L N (k.1 + p) = 0 := by
    simpa only [referenceDensityRetainedModeSet, Set.mem_setOf_eq, not_not] using hk
  simp [referenceDensityRawPropagatorMultiplier, hz]

/-- The alternating chain is the product of its bubbles along the
chirality sequence, with one interaction factor per step, provided the
last chirality is the requested one. -/
theorem referenceDensityAlternatingChain_eq_prod (B : Bool → ℂ) (v : ℂ) (r : ℕ) (a b : Bool) :
    referenceDensityAlternatingChain B v r a b =
      if b = chainChirality a r then v ^ r * ∏ k : Fin (r + 1), B (chainChirality a k.val)
      else 0 := by
  induction r generalizing a with
  | zero =>
    simp only [referenceDensityAlternatingChain, chainChirality_zero, pow_zero, one_mul,
      Fin.prod_univ_one, Fin.val_zero]
    by_cases h : a = b
    · rw [if_pos h, if_pos h.symm]
      simp [Fin.prod_univ_succ]
    · rw [if_neg h, if_neg (Ne.symm h)]
  | succ r ih =>
    rw [referenceDensityAlternatingChain, ih, chainChirality_succ_left]
    split_ifs with h
    · conv_rhs => rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, chainChirality_zero, Fin.val_succ, chainChirality_succ_left]
      ring
    · rw [mul_zero]

/-- The transfer forced on interaction `j` by a chain with ordering `π`:
its incoming end carries the negative of the first source transfer. -/
@[expose] noncomputable def twoSourceChainTransfer {r : ℕ} (a : Bool) (π : Equiv.Perm (Fin r))
    (k₀ : ℤ × ℤ) (j : Fin r) : ℤ × ℤ :=
  if chainChirality a (π.symm j).val then -k₀ else k₀

namespace TwoSourceChainPorts

variable {q r : ℕ} (C : TwoSourceChainPorts (Fin 2 ⊕ₗ Fin r) q r)

section Labels

variable (L : ℝ) (hL : 0 < L) (N : ℕ) (χ : Fin q → Bool) (hχ : ∀ j c, χ (C.port j c) = c)
  (k₀ k₁ : ℤ × ℤ) (t : Fin r → ℤ × ℤ) (p : Fin q → ℤ × ℤ)
  (hp₀ : p C.s₀ = k₀) (hp₁ : p C.s₁ = k₁) (hpp : ∀ j c, p (C.port j c) = if c then t j else -t j)
include hχ hp₀ hp₁ hpp

/-- Along a chain the pair weights are all nonzero exactly when the
interaction transfers are the forced ones, the external transfers cancel,
and the last chirality is that of the second source. Then every bubble is
evaluated at the first source transfer. -/
theorem chain_pairWeights_eq (π : Equiv.Perm (Fin r)) :
    (∏ k : Fin (r + 1),
        let x := C.chainSlot (χ C.s₀) π (k, false)
        let y := C.chainSlot (χ C.s₀) π (k, true)
        if χ x = χ y ∧ p x + p y = 0 then
          -(((L : ℂ)^2)⁻¹ * referenceDensityTorusBubble L hL N (χ x) (p x)) else 0) =
      if χ C.s₁ = chainChirality (χ C.s₀) r ∧ (∀ j, t j = twoSourceChainTransfer (χ C.s₀) π k₀ j) ∧
          k₀ + k₁ = 0 then
        ∏ k : Fin (r + 1), -(((L : ℂ)^2)⁻¹ *
          referenceDensityTorusBubble L hL N (chainChirality (χ C.s₀) k.val) k₀)
      else 0 := by
  set a := χ C.s₀ with ha
  have hflip (j : Fin r) (c : Bool) : p (C.port j (!c)) = -p (C.port j c) := by
    rw [hpp, hpp]
    cases c <;> simp
  have hχf (k : Fin (r + 1)) : χ (C.chainSlot a π (k, false)) = chainChirality a k.val :=
    C.chirality_chainSlot_false χ hχ π k
  have hχt (k : Fin (r + 1)) (hk : k.val < r) :
      χ (C.chainSlot a π (k, true)) = chainChirality a k.val :=
    C.chirality_chainSlot_true_of_lt χ hχ π k hk
  -- momentum of the incoming end before the last pair
  have hpt (k : Fin (r + 1)) (hk : k.val < r) :
      p (C.chainSlot a π (k, true)) =
        if chainChirality a k.val then t (π ⟨k.val, hk⟩) else -t (π ⟨k.val, hk⟩) := by
    rw [C.chainSlot_true_of_lt a π k hk, hpp]
  -- momentum of the outgoing end in terms of the previous incoming end
  have hpf (k : Fin (r + 1)) (hk : k.val < r) :
      p (C.chainSlot a π (⟨k.val + 1, by omega⟩, false)) = -p (C.chainSlot a π (k, true)) := by
    rw [C.chainSlot_false_of_ne a π ⟨k.val + 1, by omega⟩ (by simp),
      C.chainSlot_true_of_lt a π k hk]
    simp only [Nat.add_sub_cancel]
    exact hflip _ _
  by_cases hcond : χ C.s₁ = chainChirality a r ∧ (∀ j, t j = twoSourceChainTransfer a π k₀ j) ∧
      k₀ + k₁ = 0
  · obtain ⟨hb, ht, hk₁⟩ := hcond
    rw [if_pos ⟨hb, ht, hk₁⟩]
    have hin (k : Fin (r + 1)) (hk : k.val < r) : p (C.chainSlot a π (k, true)) = -k₀ := by
      rw [hpt k hk, ht, twoSourceChainTransfer, Equiv.symm_apply_apply]
      cases chainChirality a k.val <;> simp
    have hout (k : Fin (r + 1)) : p (C.chainSlot a π (k, false)) = k₀ := by
      by_cases hk : k.val = 0
      · rw [show k = 0 from Fin.ext hk, C.chainSlot_false_zero, hp₀]
      · obtain ⟨m, hm⟩ : ∃ m, k.val = m + 1 := ⟨k.val - 1, by omega⟩
        have hmr : m < r := by have := k.isLt; omega
        have hkm : k = ⟨(⟨m, by omega⟩ : Fin (r + 1)).val + 1, by simp; omega⟩ :=
          Fin.ext (by simp [hm])
        rw [hkm, hpf ⟨m, by omega⟩ hmr, hin ⟨m, by omega⟩ hmr, neg_neg]
    have hinL : p (C.chainSlot a π (Fin.last r, true)) = -k₀ := by
      rw [C.chainSlot_true_last, hp₁]
      exact eq_neg_of_add_eq_zero_right hk₁
    apply Finset.prod_congr rfl
    intro k _
    dsimp only
    have hpair : χ (C.chainSlot a π (k, false)) = χ (C.chainSlot a π (k, true)) ∧
        p (C.chainSlot a π (k, false)) + p (C.chainSlot a π (k, true)) = 0 := by
      by_cases hk : k.val < r
      · exact ⟨by rw [hχf, hχt k hk], by rw [hout, hin k hk, add_neg_cancel]⟩
      · have hkl : k = Fin.last r := Fin.ext (by have := k.isLt; simp; omega)
        subst hkl
        exact ⟨by rw [hχf, C.chainSlot_true_last, hb]; simp,
          by rw [hout, hinL, add_neg_cancel]⟩
    rw [if_pos hpair, hχf, hout]
  · rw [if_neg hcond]
    apply Finset.prod_eq_zero_iff.mpr
    by_contra hall
    push_neg at hall
    have hc (k : Fin (r + 1)) : χ (C.chainSlot a π (k, false)) = χ (C.chainSlot a π (k, true)) ∧
        p (C.chainSlot a π (k, false)) + p (C.chainSlot a π (k, true)) = 0 := by
      have h := hall k (Finset.mem_univ _)
      dsimp only at h
      by_contra hn
      exact h (if_neg hn)
    have hout : ∀ (m : ℕ) (hm : m ≤ r), p (C.chainSlot a π (⟨m, by omega⟩, false)) = k₀ := by
      intro m
      induction m with
      | zero => intro _; exact (congrArg p (C.chainSlot_false_zero a π)).trans hp₀
      | succ m ih =>
        intro hm
        have hmr : m < r := by omega
        have h := hpf ⟨m, by omega⟩ hmr
        have hcm := (hc ⟨m, by omega⟩).2
        rw [ih (by omega)] at hcm
        simp only at h
        rw [h, eq_neg_of_add_eq_zero_right hcm, neg_neg]
    apply hcond
    refine ⟨?_, ?_, ?_⟩
    · have h := (hc (Fin.last r)).1
      rw [hχf, C.chainSlot_true_last] at h
      simpa using h.symm
    · intro j
      have hcm := (hc ⟨(π.symm j).val, by omega⟩).2
      rw [hout (π.symm j).val (by omega), hpt ⟨(π.symm j).val, by omega⟩ (π.symm j).isLt] at hcm
      dsimp only at hcm
      have hj : π ⟨(π.symm j).val, (π.symm j).isLt⟩ = j := by simp
      rw [hj] at hcm
      unfold twoSourceChainTransfer
      cases hcc : chainChirality a (π.symm j).val
      · simp only [hcc, Bool.false_eq_true, if_false] at hcm ⊢
        exact neg_inj.mp (eq_neg_of_add_eq_zero_right hcm)
      · simp only [hcc, if_true] at hcm ⊢
        exact eq_neg_of_add_eq_zero_right hcm
    · have h := (hc ⟨r, by omega⟩).2
      rw [hout r le_rfl, show (⟨r, by omega⟩ : Fin (r + 1)) = Fin.last r from rfl,
        C.chainSlot_true_last, hp₁] at h
      exact h

end Labels

end TwoSourceChainPorts

end TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.RG

/-- In a pairing, a pair whose chiralities disagree kills the whole
product of free-current weights. -/
theorem referenceDensityPairingCycleWeight_eq_zero_of_mixed
    (L : ℝ) (hL : 0 < L) (N : ℕ) {q : ℕ} (σ : Equiv.Perm (Fin q))
    (hinv : Function.Involutive σ) (hfix : ∀ i, σ i ≠ i)
    (χ : Fin q → Bool) (p : Fin q → ℤ × ℤ) (x : Fin q) (hx : χ (σ x) ≠ χ x) :
    (∏ j : Quotient (Equiv.Perm.SameCycle.setoid σ), referenceDensityGroupedCycleWeight
      (fun i : {i : Fin q // Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = j} =>
        referenceDensityTorusDensityMatrix L hL N (χ i.val) (p i.val))
      (fun k => (L : ℂ)^2 * referenceDensityPropagatorMultiplier L hL N
        (referenceDensityTorusDecode L hL N k).1 (referenceDensityTorusDecode L hL N k).2)) = 0 := by
  let S := Equiv.Perm.SameCycle.setoid σ
  apply Finset.prod_eq_zero (Finset.mem_univ (Quotient.mk S x))
  let A := {i : Fin q // Quotient.mk S i = Quotient.mk S x}
  have hσx : Quotient.mk S (σ x) = Quotient.mk S x :=
    Quotient.sound (Equiv.Perm.SameCycle.refl σ x).apply_right.symm
  let i₀ : A := ⟨x, rfl⟩
  let i₁ : A := ⟨σ x, hσx⟩
  have hne : i₀ ≠ i₁ := fun h => hfix x (congrArg Subtype.val h).symm
  have hall (z : A) : z = i₀ ∨ z = i₁ := by
    have h : σ.SameCycle x z.val := (Quotient.exact z.property).symm
    obtain ⟨n, hn⟩ := h
    rcases Equiv.Perm.zpow_apply_eq_of_apply_apply_eq_self (hinv x) n with h | h
    · exact Or.inl (Subtype.ext (hn.symm.trans h))
    · exact Or.inr (Subtype.ext (hn.symm.trans h))
  rw [referenceDensityGroupedCycleWeight_pair L hL N (fun z : A => χ z.val)
    (fun z : A => p z.val) i₀ i₁ hne hall]
  exact if_neg fun h => hx h.1.symm

namespace TwoSourceChainPorts

variable {q r : ℕ} (C : TwoSourceChainPorts (Fin 2 ⊕ₗ Fin r) q r)

/-- Summing a fixed chain over the interaction transfers, weighted by the
potential at each interaction, leaves the potential at the first source
transfer once per interaction. -/
theorem chain_transferSum (L : ℝ) (hL : 0 < L) (N : ℕ) (vHat : (ℤ × ℤ) → ℂ)
    (k₀ k₁ : ℤ × ℤ) (hv : vHat (-k₀) = vHat k₀) (a b : Bool) (π : Equiv.Perm (Fin r)) :
    let DS := referenceDensityTorusDifferenceSet L hL N
    let X := ∏ k : Fin (r + 1), -(((L : ℂ)^2)⁻¹ *
      referenceDensityTorusBubble L hL N (chainChirality a k.val) k₀)
    (∑ t : Fin r → {p // p ∈ DS}, (∏ j, (L : ℂ)^2 * vHat (t j).val) *
        (if b = chainChirality a r ∧ (∀ j, (t j).val = twoSourceChainTransfer a π k₀ j) ∧
            k₀ + k₁ = 0 then X else 0)) =
      if b = chainChirality a r ∧ k₀ + k₁ = 0 then ((L : ℂ)^2 * vHat k₀) ^ r * X else 0 := by
  intro DS X
  by_cases hk : k₀ ∈ DS
  · have hτ (j : Fin r) : twoSourceChainTransfer a π k₀ j ∈ DS := by
      unfold twoSourceChainTransfer
      split_ifs
      · exact referenceDensityTorusDifferenceSet_neg L hL N hk
      · exact hk
    let t₀ : Fin r → {p // p ∈ DS} := fun j => ⟨twoSourceChainTransfer a π k₀ j, hτ j⟩
    rw [Finset.sum_eq_single t₀]
    · have hv' (j : Fin r) : vHat (t₀ j).val = vHat k₀ := by
        change vHat (twoSourceChainTransfer a π k₀ j) = vHat k₀
        unfold twoSourceChainTransfer
        split_ifs
        · exact hv
        · rfl
      simp only [hv', Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      by_cases hc : b = chainChirality a r ∧ k₀ + k₁ = 0
      · rw [if_pos ⟨hc.1, fun j => rfl, hc.2⟩, if_pos hc]
      · rw [if_neg (fun h => hc ⟨h.1, h.2.2⟩), if_neg hc, mul_zero]
    · intro t _ ht
      have hne : ¬ ∀ j, (t j).val = twoSourceChainTransfer a π k₀ j := by
        intro h
        apply ht
        funext j
        exact Subtype.ext (h j)
      rw [if_neg (fun h => hne h.2.1), mul_zero]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  · have hX : X = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ 0)
      rw [referenceDensityTorusBubble_eq_zero_of_not_mem L hL N _ hk, mul_zero, neg_zero]
    rw [hX]
    simp

/-- The transfer-summed paired Wick weight of two density sources is the
alternating chain, counted once for each ordering of the interactions. -/
theorem pairedWickWeight_transferSum_eq_chain (L : ℝ) (hL : 0 < L) (N : ℕ)
    (vHat : (ℤ × ℤ) → ℂ) (k₀ k₁ : ℤ × ℤ) (hv : vHat (-k₀) = vHat k₀)
    (χ : Fin q → Bool) (hχ : ∀ j c, χ (C.port j c) = c)
    (P : (Fin r → ℤ × ℤ) → Fin q → ℤ × ℤ)
    (hP₀ : ∀ t, P t C.s₀ = k₀) (hP₁ : ∀ t, P t C.s₁ = k₁)
    (hPp : ∀ t j c, P t (C.port j c) = if c then t j else -t j) :
    let DS := referenceDensityTorusDifferenceSet L hL N
    (∑ t : Fin r → {p // p ∈ DS}, (∏ j, (L : ℂ)^2 * vHat (t j).val) *
        referenceDensityTorusPairedWickWeight L hL N C.owner χ (P (fun j => (t j).val))) =
      (r.factorial : ℂ) * (if k₀ + k₁ = 0 then
        referenceDensityAlternatingChain
          (fun ω => -(((L : ℂ)^2)⁻¹ * referenceDensityTorusBubble L hL N ω k₀))
          ((L : ℂ)^2 * vHat k₀) r (χ C.s₀) (χ C.s₁) else 0) := by
  intro DS
  let a := χ C.s₀
  let b := χ C.s₁
  let X := ∏ k : Fin (r + 1), -(((L : ℂ)^2)⁻¹ *
    referenceDensityTorusBubble L hL N (chainChirality a k.val) k₀)
  have hpaired (t : Fin r → ℤ × ℤ) :
      referenceDensityTorusPairedWickWeight L hL N C.owner χ (P t) =
        ∑ π : Equiv.Perm (Fin r),
          if b = chainChirality a r ∧ (∀ j, t j = twoSourceChainTransfer a π k₀ j) ∧
            k₀ + k₁ = 0 then X else 0 := by
    let F : Equiv.Perm (Fin q) → ℂ := fun σ =>
      ∏ j : Quotient (Equiv.Perm.SameCycle.setoid σ), referenceDensityGroupedCycleWeight
        (fun i : {i : Fin q // Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = j} =>
          referenceDensityTorusDensityMatrix L hL N (χ i.val) (P t i.val))
        (fun k => (L : ℂ)^2 * referenceDensityPropagatorMultiplier L hL N
          (referenceDensityTorusDecode L hL N k).1 (referenceDensityTorusDecode L hL N k).2)
    have hcount := C.sum_connectedPairings_eq_sum_chainPairing χ hχ F
      (fun σ _ hinv hfix ⟨x, hx⟩ => referenceDensityPairingCycleWeight_eq_zero_of_mixed
          L hL N σ hinv hfix χ (P t) x hx)
    rw [referenceDensityTorusPairedWickWeight_eq_sum_pairings]
    calc _ = ∑ π : Equiv.Perm (Fin r), F (C.chainPairing (χ C.s₀) π) := by convert hcount
      _ = _ := ?_
    apply Finset.sum_congr rfl
    intro π _
    have h1 := C.chainPairing_cycleWeight L hL N χ (P t) a π
    have h2 := C.chain_pairWeights_eq L hL N χ hχ k₀ k₁ t (P t) (hP₀ t) (hP₁ t) (hPp t) π
    refine Eq.trans ?_ h2
    convert h1 using 1
  simp_rw [hpaired, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hπ (π : Equiv.Perm (Fin r)) :
      (∑ t : Fin r → {p // p ∈ DS}, (∏ j, (L : ℂ)^2 * vHat (t j).val) *
        (if b = chainChirality a r ∧ (∀ j, (t j).val = twoSourceChainTransfer a π k₀ j) ∧
          k₀ + k₁ = 0 then X else 0)) =
        if b = chainChirality a r ∧ k₀ + k₁ = 0 then ((L : ℂ)^2 * vHat k₀) ^ r * X else 0 :=
    chain_transferSum L hL N vHat k₀ k₁ hv a b π
  rw [Finset.sum_congr rfl (fun π _ => hπ π), Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  rw [referenceDensityAlternatingChain_eq_prod]
  by_cases hk : k₀ + k₁ = 0
  · by_cases hb : b = chainChirality a r
    · rw [if_pos ⟨hb, hk⟩, if_pos hk, if_pos hb]
    · rw [if_neg (fun h => hb h.1), if_pos hk, if_neg hb]
  · rw [if_neg (fun h => hk h.2), if_neg hk]

end TwoSourceChainPorts

end TiltedIsing.Impl.RG
