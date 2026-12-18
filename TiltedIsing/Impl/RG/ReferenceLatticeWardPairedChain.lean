-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardWickRemainder
public import TiltedIsing.Impl.RG.SharpTwoEdgePairedChain
import TiltedIsing.Impl.RG.ReferenceLatticeWardOneDensity
import TiltedIsing.Impl.RG.ReferenceLatticePairCycle
import TiltedIsing.Impl.RG.ReferenceLatticeCycleChirality
import TiltedIsing.Impl.RG.ReferenceLatticeCycleConservation
import Mathlib.Tactic

/-! # Paired chains in the finite general-lattice Ward expansion -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The part of a selected two-source Wick weight whose cycles are
all pairs, before the common exterior sign and the transfer sum. -/
@[expose] noncomputable def referenceLatticeTorusPairedWickWeight
    (profile : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) {r q : ℕ}
    (owner : Fin q → Fin 2 ⊕ₗ Fin r) (χ : Fin q → Bool) (p : Fin q → ℤ × ℤ) : ℂ :=
  let P := Equiv.Perm.SameCycle.setoid (α := Fin q)
  ∑ S ∈ (Finset.univ : Finset (Equiv.Perm (Fin q))).image P,
    if ∃ σ, P σ = S ∧ (diracWickContractionGraph owner owner σ).Connected ∧
        Function.Involutive σ ∧ ∀ i, σ i ≠ i then
      ∏ j : Quotient S, referenceDensityGroupedCycleWeight
        (fun i : {i : Fin q // Quotient.mk S i = j} =>
          referenceLatticeCarrierDensityMatrix (referenceLatticeDatum profile B hB N) (χ i.val) (p i.val))
        (fun k => (referenceLatticeDatum profile B hB N).volume * (referenceLatticeDatum profile B hB N).multiplier
          (referenceLatticeCarrierDecode (referenceLatticeDatum profile B hB N) k).1 (referenceLatticeCarrierDecode (referenceLatticeDatum profile B hB N) k).2)
    else 0

/-- The exact two-source selected Wick expansion splits into paired
and non-paired cycle partitions. The two-source vertex set is
nonempty, so the top reachable setoid is equivalent to connectedness. -/
theorem referenceLatticeCarrierGroupedWickWeight_eq_paired_add_nonPaired
    (profile : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N r : ℕ)
    (degree : Fin 2 ⊕ₗ Fin r → ℕ)
    (chirality : (v : Fin 2 ⊕ₗ Fin r) → Fin (degree v) → Bool)
    (transfer : (v : Fin 2 ⊕ₗ Fin r) → Fin (degree v) → ℤ × ℤ) :
    let q := Fintype.card (Σ v, Fin (degree v))
    let e : (Σ v, Fin (degree v)) ≃ Fin q := Fintype.equivFin _
    let owner (i : Fin q) := (e.symm i).1
    let χ (i : Fin q) := chirality (e.symm i).1 (e.symm i).2
    let p (i : Fin q) := transfer (e.symm i).1 (e.symm i).2
    referenceLatticeCarrierGroupedWickWeight (referenceLatticeDatum profile B hB N) degree chirality transfer =
      (referenceDensityPairedOccurrenceFamily owner).wickSign *
        (referenceLatticeTorusPairedWickWeight profile B hB N owner χ p +
          referenceLatticeTorusNonPairedWickWeight profile B hB N owner χ p) := by
  intro q e owner χ p
  unfold referenceLatticeCarrierGroupedWickWeight referenceLatticeTorusPairedWickWeight
    referenceLatticeTorusNonPairedWickWeight
  dsimp only
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  let P := Equiv.Perm.SameCycle.setoid (α := Fin q)
  have hc (σ : Equiv.Perm (Fin q)) :
      (diracWickContractionGraph owner owner σ).reachableSetoid = ⊤ ↔
        (diracWickContractionGraph owner owner σ).Connected := by
    let T := diracWickContractionGraph owner owner σ
    constructor
    · intro h
      let _ : Nonempty (Fin 2 ⊕ₗ Fin r) := ⟨Sum.inl 0⟩
      apply SimpleGraph.Connected.mk
      intro u v
      change T.reachableSetoid.r u v
      rw [show T.reachableSetoid = ⊤ from h]
      trivial
    · intro h
      ext u v
      exact ⟨fun _ => trivial, fun _ => h.preconnected u v⟩
  let IsPair (σ : Equiv.Perm (Fin q)) := Function.Involutive σ ∧ ∀ i, σ i ≠ i
  let W := ∏ j : Quotient S, referenceDensityGroupedCycleWeight
      (fun i : {i : Fin q // Quotient.mk S i = j} =>
        referenceLatticeCarrierDensityMatrix (referenceLatticeDatum profile B hB N) (χ i.val) (p i.val))
      (fun k => (referenceLatticeDatum profile B hB N).volume * (referenceLatticeDatum profile B hB N).multiplier
        (referenceLatticeCarrierDecode (referenceLatticeDatum profile B hB N) k).1 (referenceLatticeCarrierDecode (referenceLatticeDatum profile B hB N) k).2)
  change (if ∃ σ, P σ = S ∧ (diracWickContractionGraph owner owner σ).reachableSetoid = ⊤
      then W else 0) =
    (if ∃ σ, P σ = S ∧ (diracWickContractionGraph owner owner σ).Connected ∧ IsPair σ
      then W else 0) +
    (if ∃ σ, P σ = S ∧ (diracWickContractionGraph owner owner σ).Connected ∧ ¬IsPair σ
      then W else 0)
  simp only [hc]
  by_cases hp : ∃ σ, P σ = S ∧ (diracWickContractionGraph owner owner σ).Connected ∧ IsPair σ
  · obtain ⟨σ, he, hConn, hPair⟩ := hp
    have hTotal : ∃ σ, P σ = S ∧ (diracWickContractionGraph owner owner σ).Connected :=
      ⟨σ, he, hConn⟩
    have hNone : ¬ ∃ τ, P τ = S ∧ (diracWickContractionGraph owner owner τ).Connected ∧
        ¬ IsPair τ := by
      rintro ⟨τ, he', _, hnp⟩
      have hEq := referenceDensity_pairPermutation_eq_of_setoid_eq σ τ hPair.1 hPair.2 (he.trans he'.symm)
      exact hnp (hEq ▸ hPair)
    simp only [ite_eq_left hTotal, ite_eq_left (show ∃ σ, P σ = S ∧
      (diracWickContractionGraph owner owner σ).Connected ∧ IsPair σ from ⟨σ, he, hConn, hPair⟩),
      ite_eq_right hNone, add_zero]
  · by_cases hTotal : ∃ σ, P σ = S ∧ (diracWickContractionGraph owner owner σ).Connected
    · obtain ⟨σ, he, hConn⟩ := hTotal
      have hNon : ∃ τ, P τ = S ∧ (diracWickContractionGraph owner owner τ).Connected ∧
          ¬ IsPair τ := ⟨σ, he, hConn, fun h => hp ⟨σ, he, hConn, h⟩⟩
      simp only [ite_eq_left (show ∃ σ, P σ = S ∧
        (diracWickContractionGraph owner owner σ).Connected from ⟨σ, he, hConn⟩),
        ite_eq_right hp, ite_eq_left hNon, zero_add]
    · have hNone : ¬ ∃ τ, P τ = S ∧ (diracWickContractionGraph owner owner τ).Connected ∧
          ¬ IsPair τ := fun ⟨τ, he, hConn, _⟩ => hTotal ⟨τ, he, hConn⟩
      simp only [ite_eq_right hTotal, ite_eq_right hp, ite_eq_right hNone, add_zero]

/-- The Wick weight of a single free pair of density insertions. It vanishes
unless the chiralities agree and the transfers cancel; then it is the
negative bubble with one inverse area. -/
theorem referenceLatticeGroupedCycleWeight_pair
    {A : Type*} [Fintype A] [DecidableEq A]
    (profile : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (χ : A → Bool) (p : A → ℤ × ℤ)
    (i j : A) (hij : i ≠ j) (hall : ∀ k, k = i ∨ k = j) :
    referenceDensityGroupedCycleWeight
      (fun k => referenceLatticeCarrierDensityMatrix (referenceLatticeDatum profile B hB N) (χ k) (p k))
      (fun k => (referenceLatticeDatum profile B hB N).volume * (referenceLatticeDatum profile B hB N).multiplier
        (referenceLatticeCarrierDecode (referenceLatticeDatum profile B hB N) k).1 (referenceLatticeCarrierDecode (referenceLatticeDatum profile B hB N) k).2) =
      if χ i = χ j ∧ p i + p j = 0 then
        -(((referenceLatticeDatum profile B hB N).volume)⁻¹ * referenceLatticeTorusBubble profile B hB N (χ i) (p i)) else 0 := by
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
    have hfun : (fun k => referenceLatticeCarrierDensityMatrix (referenceLatticeDatum profile B hB N) (χ k) (p k)) =
        (fun k => referenceLatticeCarrierDensityMatrix (referenceLatticeDatum profile B hB N) (χ i)
          (if k = i then p i else -p i)) := by
      funext k
      rcases hall k with rfl | rfl
      · simp
      · rw [if_neg hij.symm, ← hχ, eq_neg_of_add_eq_zero_right hp]
    rw [hfun]
    exact referenceLatticeGroupedCycleWeight_eq_pairBubble profile B hB N (χ i) hcard i j hij (p i)
  · by_cases hp : p i + p j = 0
    · have hχ : χ i ≠ χ j := fun hχ => h ⟨hχ, hp⟩
      exact referenceLatticeCarrierGroupedCycleWeight_eq_zero_of_mixedChirality
        (referenceLatticeDatum profile B hB N) χ p ⟨i, j, hχ⟩
    · exact referenceLatticeCarrierGroupedCycleWeight_eq_zero_of_totalTransfer_ne_zero (referenceLatticeDatum profile B hB N) χ p
        (by rw [hsum]; exact hp)

/-- The paired Wick weight as a sum over connected pairings. Each pairing
is counted once, through its cycle partition. -/
theorem referenceLatticeTorusPairedWickWeight_eq_sum_pairings
    (profile : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) {r q : ℕ}
    (owner : Fin q → Fin 2 ⊕ₗ Fin r) (χ : Fin q → Bool) (p : Fin q → ℤ × ℤ) :
    referenceLatticeTorusPairedWickWeight profile B hB N owner χ p =
      ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin q))).filter (fun σ =>
          (diracWickContractionGraph owner owner σ).Connected ∧
            Function.Involutive σ ∧ ∀ i, σ i ≠ i),
        ∏ j : Quotient (Equiv.Perm.SameCycle.setoid σ), referenceDensityGroupedCycleWeight
          (fun i : {i : Fin q // Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = j} =>
            referenceLatticeCarrierDensityMatrix (referenceLatticeDatum profile B hB N) (χ i.val) (p i.val))
          (fun k => (referenceLatticeDatum profile B hB N).volume * (referenceLatticeDatum profile B hB N).multiplier
            (referenceLatticeCarrierDecode (referenceLatticeDatum profile B hB N) k).1 (referenceLatticeCarrierDecode (referenceLatticeDatum profile B hB N) k).2) := by
  let P := Equiv.Perm.SameCycle.setoid (α := Fin q)
  let D := (Finset.univ : Finset (Equiv.Perm (Fin q))).filter (fun σ =>
    (diracWickContractionGraph owner owner σ).Connected ∧ Function.Involutive σ ∧ ∀ i, σ i ≠ i)
  let f : Setoid (Fin q) → ℂ := fun S => ∏ j : Quotient S, referenceDensityGroupedCycleWeight
    (fun i : {i : Fin q // Quotient.mk S i = j} =>
      referenceLatticeCarrierDensityMatrix (referenceLatticeDatum profile B hB N) (χ i.val) (p i.val))
    (fun k => (referenceLatticeDatum profile B hB N).volume * (referenceLatticeDatum profile B hB N).multiplier
      (referenceLatticeCarrierDecode (referenceLatticeDatum profile B hB N) k).1 (referenceLatticeCarrierDecode (referenceLatticeDatum profile B hB N) k).2)
  have hinj : Set.InjOn P D := by
    intro σ hσ τ _ h
    have hσ' := (Finset.mem_filter.mp hσ).2
    exact referenceDensity_pairPermutation_eq_of_setoid_eq σ τ hσ'.2.1 hσ'.2.2 h
  unfold referenceLatticeTorusPairedWickWeight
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

variable {q r : ℕ} (C : TwoSourceChainPorts (Fin 2 ⊕ₗ Fin r) q r)

/-- The Wick weight of a chain pairing is the product of its pair weights. -/
theorem lattice_chainPairing_cycleWeight (profile : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (χ : Fin q → Bool)
    (p : Fin q → ℤ × ℤ) (a : Bool) (π : Equiv.Perm (Fin r)) :
    let σ := C.chainPairing a π
    (∏ j : Quotient (Equiv.Perm.SameCycle.setoid σ), referenceDensityGroupedCycleWeight
      (fun i : {i : Fin q // Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = j} =>
        referenceLatticeCarrierDensityMatrix (referenceLatticeDatum profile B hB N) (χ i.val) (p i.val))
      (fun k => (referenceLatticeDatum profile B hB N).volume * (referenceLatticeDatum profile B hB N).multiplier
        (referenceLatticeCarrierDecode (referenceLatticeDatum profile B hB N) k).1 (referenceLatticeCarrierDecode (referenceLatticeDatum profile B hB N) k).2)) =
      ∏ k : Fin (r + 1),
        let x := C.chainSlot a π (k, false)
        let y := C.chainSlot a π (k, true)
        if χ x = χ y ∧ p x + p y = 0 then
          -(((referenceLatticeDatum profile B hB N).volume)⁻¹ * referenceLatticeTorusBubble profile B hB N (χ x) (p x)) else 0 := by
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
  exact referenceLatticeGroupedCycleWeight_pair profile B hB N (fun z : A => χ z.val)
    (fun z : A => p z.val) i₀ i₁ hne hall

end TwoSourceChainPorts

/-- The bubble vanishes at a transfer which is not a difference of retained modes. -/
theorem referenceLatticeTorusBubble_eq_zero_of_not_mem (profile : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (ω : Bool)
    {p : ℤ × ℤ} (hp : p ∉ referenceLatticeCarrierDifferenceSet (referenceLatticeDatum profile B hB N)) :
    referenceLatticeTorusBubble profile B hB N ω p = 0 := by
  unfold referenceLatticeTorusBubble
  rw [Finset.sum_eq_zero, mul_zero]
  intro k _
  have hk : k.1 + p ∉ referenceLatticeRetainedModeSet profile B N := by
    intro hk
    apply hp
    unfold referenceLatticeCarrierDifferenceSet
    refine Finset.mem_image.mpr ⟨(⟨k.1 + p, hk⟩, k), Finset.mem_univ _, ?_⟩
    ext <;> simp
  have hz : referenceLatticeCutoffMultiplier profile B N (k.1 + p) = 0 := by
    simpa only [referenceLatticeRetainedModeSet, Set.mem_setOf_eq, not_not] using hk
  simp [referenceLatticeRawPropagatorMultiplier, hz]

namespace TwoSourceChainPorts

variable {q r : ℕ} (C : TwoSourceChainPorts (Fin 2 ⊕ₗ Fin r) q r)

section Labels

variable (profile : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (χ : Fin q → Bool) (hχ : ∀ j c, χ (C.port j c) = c)
  (k₀ k₁ : ℤ × ℤ) (t : Fin r → ℤ × ℤ) (p : Fin q → ℤ × ℤ)
  (hp₀ : p C.s₀ = k₀) (hp₁ : p C.s₁ = k₁) (hpp : ∀ j c, p (C.port j c) = if c then t j else -t j)
include hχ hp₀ hp₁ hpp

/-- Along a chain the pair weights are all nonzero exactly when the
interaction transfers are the forced ones, the external transfers cancel,
and the last chirality is that of the second source. Then every bubble is
evaluated at the first source transfer. -/
theorem lattice_chain_pairWeights_eq (π : Equiv.Perm (Fin r)) :
    (∏ k : Fin (r + 1),
        let x := C.chainSlot (χ C.s₀) π (k, false)
        let y := C.chainSlot (χ C.s₀) π (k, true)
        if χ x = χ y ∧ p x + p y = 0 then
          -(((referenceLatticeDatum profile B hB N).volume)⁻¹ * referenceLatticeTorusBubble profile B hB N (χ x) (p x)) else 0) =
      if χ C.s₁ = chainChirality (χ C.s₀) r ∧ (∀ j, t j = twoSourceChainTransfer (χ C.s₀) π k₀ j) ∧
          k₀ + k₁ = 0 then
        ∏ k : Fin (r + 1), -(((referenceLatticeDatum profile B hB N).volume)⁻¹ *
          referenceLatticeTorusBubble profile B hB N (chainChirality (χ C.s₀) k.val) k₀)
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

/-- In a pairing, a pair whose chiralities disagree kills the whole
product of free-current weights. -/
theorem referenceLatticePairingCycleWeight_eq_zero_of_mixed
    (profile : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) {q : ℕ} (σ : Equiv.Perm (Fin q))
    (hinv : Function.Involutive σ) (hfix : ∀ i, σ i ≠ i)
    (χ : Fin q → Bool) (p : Fin q → ℤ × ℤ) (x : Fin q) (hx : χ (σ x) ≠ χ x) :
    (∏ j : Quotient (Equiv.Perm.SameCycle.setoid σ), referenceDensityGroupedCycleWeight
      (fun i : {i : Fin q // Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = j} =>
        referenceLatticeCarrierDensityMatrix (referenceLatticeDatum profile B hB N) (χ i.val) (p i.val))
      (fun k => (referenceLatticeDatum profile B hB N).volume * (referenceLatticeDatum profile B hB N).multiplier
        (referenceLatticeCarrierDecode (referenceLatticeDatum profile B hB N) k).1 (referenceLatticeCarrierDecode (referenceLatticeDatum profile B hB N) k).2)) = 0 := by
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
  rw [referenceLatticeGroupedCycleWeight_pair profile B hB N (fun z : A => χ z.val)
    (fun z : A => p z.val) i₀ i₁ hne hall]
  exact if_neg fun h => hx h.1.symm

namespace TwoSourceChainPorts

variable {q r : ℕ} (C : TwoSourceChainPorts (Fin 2 ⊕ₗ Fin r) q r)

/-- Summing a fixed chain over the interaction transfers, weighted by the
potential at each interaction, leaves the potential at the first source
transfer once per interaction. -/
theorem lattice_chain_transferSum (profile : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (vHat : (ℤ × ℤ) → ℂ)
    (k₀ k₁ : ℤ × ℤ) (hv : vHat (-k₀) = vHat k₀) (a b : Bool) (π : Equiv.Perm (Fin r)) :
    let DS := referenceLatticeCarrierDifferenceSet (referenceLatticeDatum profile B hB N)
    let X := ∏ k : Fin (r + 1), -(((referenceLatticeDatum profile B hB N).volume)⁻¹ *
      referenceLatticeTorusBubble profile B hB N (chainChirality a k.val) k₀)
    (∑ t : Fin r → {p // p ∈ DS}, (∏ j, (referenceLatticeDatum profile B hB N).volume * vHat (t j).val) *
        (if b = chainChirality a r ∧ (∀ j, (t j).val = twoSourceChainTransfer a π k₀ j) ∧
            k₀ + k₁ = 0 then X else 0)) =
      if b = chainChirality a r ∧ k₀ + k₁ = 0 then ((referenceLatticeDatum profile B hB N).volume * vHat k₀) ^ r * X else 0 := by
  intro DS X
  by_cases hk : k₀ ∈ DS
  · have hτ (j : Fin r) : twoSourceChainTransfer a π k₀ j ∈ DS := by
      unfold twoSourceChainTransfer
      split_ifs
      · exact referenceLattice_neg_mem_differenceSet profile B hB N hk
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
      rw [referenceLatticeTorusBubble_eq_zero_of_not_mem profile B hB N _ hk, mul_zero, neg_zero]
    rw [hX]
    simp

/-- The transfer-summed paired Wick weight of two density sources is the
alternating chain, counted once for each ordering of the interactions. -/
theorem lattice_pairedWickWeight_transferSum_eq_chain (profile : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (vHat : (ℤ × ℤ) → ℂ) (k₀ k₁ : ℤ × ℤ) (hv : vHat (-k₀) = vHat k₀)
    (χ : Fin q → Bool) (hχ : ∀ j c, χ (C.port j c) = c)
    (P : (Fin r → ℤ × ℤ) → Fin q → ℤ × ℤ)
    (hP₀ : ∀ t, P t C.s₀ = k₀) (hP₁ : ∀ t, P t C.s₁ = k₁)
    (hPp : ∀ t j c, P t (C.port j c) = if c then t j else -t j) :
    let DS := referenceLatticeCarrierDifferenceSet (referenceLatticeDatum profile B hB N)
    (∑ t : Fin r → {p // p ∈ DS}, (∏ j, (referenceLatticeDatum profile B hB N).volume * vHat (t j).val) *
        referenceLatticeTorusPairedWickWeight profile B hB N C.owner χ (P (fun j => (t j).val))) =
      (r.factorial : ℂ) * (if k₀ + k₁ = 0 then
        referenceDensityAlternatingChain
          (fun ω => -(((referenceLatticeDatum profile B hB N).volume)⁻¹ * referenceLatticeTorusBubble profile B hB N ω k₀))
          ((referenceLatticeDatum profile B hB N).volume * vHat k₀) r (χ C.s₀) (χ C.s₁) else 0) := by
  intro DS
  let a := χ C.s₀
  let b := χ C.s₁
  let X := ∏ k : Fin (r + 1), -(((referenceLatticeDatum profile B hB N).volume)⁻¹ *
    referenceLatticeTorusBubble profile B hB N (chainChirality a k.val) k₀)
  have hpaired (t : Fin r → ℤ × ℤ) :
      referenceLatticeTorusPairedWickWeight profile B hB N C.owner χ (P t) =
        ∑ π : Equiv.Perm (Fin r),
          if b = chainChirality a r ∧ (∀ j, t j = twoSourceChainTransfer a π k₀ j) ∧
            k₀ + k₁ = 0 then X else 0 := by
    let F : Equiv.Perm (Fin q) → ℂ := fun σ =>
      ∏ j : Quotient (Equiv.Perm.SameCycle.setoid σ), referenceDensityGroupedCycleWeight
        (fun i : {i : Fin q // Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = j} =>
          referenceLatticeCarrierDensityMatrix (referenceLatticeDatum profile B hB N) (χ i.val) (P t i.val))
        (fun k => (referenceLatticeDatum profile B hB N).volume * (referenceLatticeDatum profile B hB N).multiplier
          (referenceLatticeCarrierDecode (referenceLatticeDatum profile B hB N) k).1 (referenceLatticeCarrierDecode (referenceLatticeDatum profile B hB N) k).2)
    have hcount := C.sum_connectedPairings_eq_sum_chainPairing χ hχ F
      (fun σ _ hinv hfix ⟨x, hx⟩ => referenceLatticePairingCycleWeight_eq_zero_of_mixed
          profile B hB N σ hinv hfix χ (P t) x hx)
    rw [referenceLatticeTorusPairedWickWeight_eq_sum_pairings]
    calc _ = ∑ π : Equiv.Perm (Fin r), F (C.chainPairing (χ C.s₀) π) := by convert hcount
      _ = _ := ?_
    apply Finset.sum_congr rfl
    intro π _
    have h1 := C.lattice_chainPairing_cycleWeight profile B hB N χ (P t) a π
    have h2 := C.lattice_chain_pairWeights_eq profile B hB N χ hχ k₀ k₁ t (P t) (hP₀ t) (hP₁ t) (hPp t) π
    refine Eq.trans ?_ h2
    convert h1 using 1
  simp_rw [hpaired, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hπ (π : Equiv.Perm (Fin r)) :
      (∑ t : Fin r → {p // p ∈ DS}, (∏ j, (referenceLatticeDatum profile B hB N).volume * vHat (t j).val) *
        (if b = chainChirality a r ∧ (∀ j, (t j).val = twoSourceChainTransfer a π k₀ j) ∧
          k₀ + k₁ = 0 then X else 0)) =
        if b = chainChirality a r ∧ k₀ + k₁ = 0 then ((referenceLatticeDatum profile B hB N).volume * vHat k₀) ^ r * X else 0 :=
    lattice_chain_transferSum profile B hB N vHat k₀ k₁ hv a b π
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
