-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneLatticeFamily
import Mathlib.Tactic

/-! # The signs of the reordering of the words

Step (b4-datum). The sign of a permutation of the disjoint union of finite types that
acts inside each summand is the product of the signs of the summands' permutations (Mathlib has
this for `prodCongrRight` but not for `sigmaCongrRight`). Hence the Wick sign of the occurrence
family with the words reordered by `π` is `∏ v, sign (π v)` times the Wick sign of the family, and
the lattice family of the datum of a plane datum `(K, π')` has the Wick sign of the exchanged
relabelled plane family times `∏ v, sign (π' v)`. -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

section Sign

theorem sign_sigmaCongrRight_mulSingle {α : Type*} {β : α → Type*} [Fintype α]
    [∀ a, Fintype (β a)] (a : α) (p : Equiv.Perm (β a)) :
    Equiv.Perm.sign (Equiv.Perm.sigmaCongrRight (Pi.mulSingle a p : ∀ b, Equiv.Perm (β b))) =
      Equiv.Perm.sign p := by
  let f : β a ≃ {x : Σ b, β b // x.1 = a} :=
    { toFun := fun y => ⟨⟨a, y⟩, rfl⟩
      invFun := fun x => x.2 ▸ x.1.2
      left_inv := fun y => rfl
      right_inv := by
        rintro ⟨⟨b, y⟩, h⟩
        subst h
        rfl }
  have h : Equiv.Perm.sigmaCongrRight (Pi.mulSingle a p : ∀ b, Equiv.Perm (β b)) =
      p.extendDomain f := by
    refine Equiv.ext fun ⟨b, y⟩ => ?_
    by_cases hb : b = a
    · subst hb
      rw [Equiv.Perm.extendDomain_apply_subtype p f (show (⟨b, y⟩ : Σ b, β b).1 = b from rfl)]
      simp [f]
    · rw [Equiv.Perm.extendDomain_apply_not_subtype p f (by simpa using hb)]
      simp [hb]
  rw [h, Equiv.Perm.sign_extendDomain]

/-- The sign of a permutation acting inside the summands of a disjoint union. -/
theorem sign_sigmaCongrRight {α : Type*} {β : α → Type*} [Fintype α] [∀ a, Fintype (β a)]
    (π : ∀ a, Equiv.Perm (β a)) :
    Equiv.Perm.sign (Equiv.Perm.sigmaCongrRight π) = ∏ a, Equiv.Perm.sign (π a) := by
  let φ : (∀ a, Equiv.Perm (β a)) →* ℤˣ := Equiv.Perm.sign.comp (Equiv.Perm.sigmaCongrRightHom β)
  have h2 : ∀ a, φ (Pi.mulSingle a (π a)) = Equiv.Perm.sign (π a) := fun a =>
    sign_sigmaCongrRight_mulSingle a (π a)
  have key : ∀ S : Finset α,
      φ (fun a => if a ∈ S then π a else 1) = ∏ a ∈ S, Equiv.Perm.sign (π a) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have : (fun a => if a ∈ (∅ : Finset α) then π a else 1) = 1 := by funext a; simp
      rw [this, map_one, Finset.prod_empty]
    | insert a S ha ih =>
      have : (fun b => if b ∈ insert a S then π b else 1) =
          (fun b => if b ∈ S then π b else 1) * Pi.mulSingle a (π a) := by
        funext b
        by_cases hb : b = a
        · subst hb
          simp [ha]
        · simp [hb]
      rw [this, map_mul, ih, Finset.prod_insert ha, h2 a, mul_comm]
  have := key Finset.univ
  simp only [Finset.mem_univ, ite_true] at this
  exact this

variable {r N : ℕ}

/-- The sign of the permutation of the slots induced by reordering inside the words. -/
theorem sign_wordPerm (a : GaussianOccurrenceFamily (Fin (r + 1)) N)
    (π : ∀ v, Equiv.Perm (Fin (a.words v).length)) :
    Equiv.Perm.sign (wordPerm a π) = ∏ v, Equiv.Perm.sign (π v) := by
  unfold wordPerm
  rw [Equiv.Perm.sign_symm]
  change Equiv.Perm.sign (a.wordSlotsEquiv.permCongr (Equiv.Perm.sigmaCongrRight π)) = _
  rw [Equiv.Perm.sign_permCongr]
  convert sign_sigmaCongrRight π

end Sign

section WickSign

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The Wick sign is invariant under a propositional change of the slot carrier. -/
theorem wickSign_heq {q₁ t₁ q₂ t₂ : ℕ} (hq : q₂ = q₁) (ht : t₂ = t₁)
    (A₂ : GaussianOccurrenceFamily V (q₂ + q₂ + t₂)) (A₁ : GaussianOccurrenceFamily V (q₁ + q₁ + t₁))
    (h : HEq A₂ A₁) : A₂.wickSign = A₁.wickSign := by
  subst hq; subst ht
  rw [eq_of_heq h]

variable {r : ℕ} {d : Fin (r + 1) → ℕ} {β : ∀ v, Fin (d v + 2) → Bool × Bool}

theorem sign_planeWordPerm (K : NativePositionRetainedSubset (fun v => d v + 2) β)
    (π' : ∀ v, Equiv.Perm (Fin (d v + 2))) (hfe : ∀ v, Even (d v + 2)) (v : Fin (r + 1)) :
    Equiv.Perm.sign (planeWordPerm K π' hfe v) = Equiv.Perm.sign (π' v) := by
  unfold planeWordPerm
  rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_symm]

/-- The lattice family of the datum of a plane datum `(K, π')` has the Wick sign of a block
relabelling of the exchanged plane family, up to the product of the signs of `π'`. -/
theorem planeLatticeDatum_wickSign (K : NativePositionRetainedSubset (fun v => d v + 2) β)
    (π' : ∀ v, Equiv.Perm (Fin (d v + 2))) (hfe : ∀ v, Even (d v + 2)) :
    ∃ κb κw : Equiv.Perm (Fin K.pairs), ∃ κt : Equiv.Perm (Fin K.degree),
      HEq (permuteWords (planeLatticeDatum K π' hfe).family (planeWordPerm K π' hfe))
        (exchangedFamily (relabelledFamily K.occurrences κb κw κt)) ∧
      (planeLatticeDatum K π' hfe).family.wickSign *
          (((∏ v, Equiv.Perm.sign (π' v) : ℤˣ) : ℤ) : ℂ) =
        (exchangedFamily (relabelledFamily K.occurrences κb κw κt)).wickSign := by
  obtain ⟨κb, κw, κt, h⟩ := planeLatticeDatum_permuteWords_heq K π' hfe
  refine ⟨κb, κw, κt, h, ?_⟩
  have h1 := permuteWords_wickSign (planeLatticeDatum K π' hfe).family (planeWordPerm K π' hfe)
  have h2 := wickSign_heq (planeLatticeDatum_pairs K π' hfe) (planeLatticeDatum_external K π' hfe)
    _ _ h
  have h3 := h1.symm.trans h2
  rw [sign_wordPerm] at h3
  simp only [sign_planeWordPerm] at h3
  rw [mul_comm]
  exact h3

end WickSign

end TiltedIsing.Impl.Reference.Packet7R1
