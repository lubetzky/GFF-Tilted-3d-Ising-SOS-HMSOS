-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceDecoderDef
public import TiltedIsing.Impl.Transfer.InterfaceJointEncoderData

/-! # Recovery of a binary column from its transition data

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the proof of Theorem 6.3 [`thm:interface-gff-complete`]: "At most one third-stage defect `δ` changes column `z`. If present, it has `z∈D_δ` and hence `p_z∈F_δ`, so the group at `p_z` records all transitions in the column").  The encoder records a column `f : ℤ → Bool` with finitely many transitions as its value below all
transitions together with the finite set of transition heights relative to a reference height `h₀`
(`interfaceColumnTransitionDataOf`); the decoder reads it back by `InterfaceColumnTransitionData.value`.
This file proves the recovery: `value (z - h₀) = f z` for every `z`.

Source: the proof of Theorem 6.3 [`thm:interface-gff-complete`] §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`].  Lean: `interfaceColumnTransitionDataOf_value`:
for every column `f` with finitely many transitions, every `h₀` and every `z`,
`(interfaceColumnTransitionDataOf f h₀).value (z - h₀) = f z`.  Premise: finiteness of the transition set
(`{k | f (k+1) ≠ f k}`).  No constants.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open scoped Classical

noncomputable section

private theorem card_filter_lt_succ (T : Finset ℤ) (z : ℤ) :
    (T.filter (· < z + 1)).card = (T.filter (· < z)).card + if z ∈ T then 1 else 0 := by
  have h : T.filter (· < z + 1) = T.filter (· < z) ∪ T.filter (fun k => k = z) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hk, hlt⟩
      by_cases hkz : k = z
      · exact Or.inr ⟨hk, hkz⟩
      · exact Or.inl ⟨hk, by omega⟩
    · rintro (⟨hk, hlt⟩ | ⟨hk, hkz⟩)
      · exact ⟨hk, by omega⟩
      · exact ⟨hk, by omega⟩
  rw [h, Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun k _ h1 h2 => by omega),
    Finset.filter_eq']
  by_cases hz : z ∈ T <;> simp [hz]

/-- **Recovery of a column from its transition data.** -/
theorem interfaceColumnTransitionDataOf_value (f : ℤ → Bool) (h₀ : ℤ)
    (hfin : {k : ℤ | f (k + 1) ≠ f k}.Finite) (z : ℤ) :
    (interfaceColumnTransitionDataOf f h₀).value (z - h₀) = f z := by
  set T : Finset ℤ := hfin.toFinset with hT
  have hmemT : ∀ k, k ∈ T ↔ f (k + 1) ≠ f k := fun k => by simp [hT]
  obtain ⟨B, hB⟩ := hfin.bddBelow
  have hBT : ∀ k ∈ T, B ≤ k := fun k hk => hB ((hmemT k).mp hk)
  -- the column is constant below `B`
  have hconst : ∀ n : ℕ, f (B - n) = f B := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hk : B - ((n + 1 : ℕ) : ℤ) ∉ T := fun hk => by
        have := hBT _ hk
        omega
      rw [hmemT, not_not] at hk
      have e : B - ((n + 1 : ℕ) : ℤ) + 1 = B - n := by push_cast; ring
      rw [e] at hk
      rw [← ih, hk]
  have hconst' : ∀ z, z ≤ B → f z = f B := by
    intro z hz
    have := hconst (B - z).toNat
    rwa [show B - ((B - z).toNat : ℤ) = z by omega] at this
  -- the value below all transitions
  have hlow : decide (∀ᶠ k in Filter.atBot, f k = true) = f B := by
    cases hfB : f B
    · simp only [decide_eq_false_iff_not]
      intro hev
      have h2 : ∀ᶠ k in Filter.atBot, f k = false :=
        (Filter.eventually_le_atBot B).mono fun k hk => by rw [hconst' k hk, hfB]
      obtain ⟨k, hk1, hk2⟩ := (hev.and h2).exists
      rw [hk1] at hk2
      exact Bool.noConfusion hk2
    · simp only [decide_eq_true_eq]
      exact (Filter.eventually_le_atBot B).mono fun k hk => by rw [hconst' k hk, hfB]
  -- the parity formula
  have hmain : ∀ z, f z = if Even (T.filter (· < z)).card then f B else !f B := by
    intro z
    by_cases hzB : z ≤ B
    · have : T.filter (· < z) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
        intro hk
        have := hBT k hk
        omega
      simp [this, hconst' z hzB]
    · push_neg at hzB
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, z = B + m := ⟨(z - B).toNat, by omega⟩
      clear hzB
      induction m with
      | zero =>
        have : T.filter (· < B) = ∅ := by
          ext k
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
          intro hk
          exact hBT k hk
        simp only [Nat.cast_zero, add_zero]
        rw [this]
        simp
      | succ m ih =>
        have e : B + ((m + 1 : ℕ) : ℤ) = (B + m) + 1 := by push_cast; ring
        rw [e, card_filter_lt_succ]
        by_cases hk : B + (m : ℤ) ∈ T
        · have hne := (hmemT _).mp hk
          have : f (B + m + 1) = !f (B + m) := by
            cases h1 : f (B + m + 1) <;> cases h2 : f (B + m) <;> simp_all
          rw [this, ih]
          simp only [hk, if_true, Nat.even_add_one]
          by_cases hev : Even (T.filter (· < B + (m : ℤ))).card <;> simp [hev]
        · have hne := (hmemT _).not.mp hk
          rw [not_not] at hne
          rw [hne, ih]
          simp [hk]
  -- assemble
  have hd : interfaceColumnTransitionDataOf f h₀ =
      ⟨decide (∀ᶠ k in Filter.atBot, f k = true), T.image (fun k => k - h₀)⟩ := by
    unfold interfaceColumnTransitionDataOf
    simp only [hfin, ↓reduceDIte, hT]
  rw [hd]
  unfold InterfaceColumnTransitionData.value
  have hcard : ((T.image (fun k => k - h₀)).filter fun k => k < z - h₀).card =
      (T.filter (· < z)).card := by
    have e : (T.image (fun k => k - h₀)).filter (fun k => k < z - h₀) =
        (T.filter (· < z)).image (fun k => k - h₀) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨k, hk, rfl⟩, hj⟩
        exact ⟨k, ⟨hk, by omega⟩, rfl⟩
      · rintro ⟨k, ⟨hk, hkz⟩, rfl⟩
        exact ⟨⟨k, hk, rfl⟩, by omega⟩
    rw [e, Finset.card_image_of_injective _ (sub_left_injective)]
  simp only [hcard, hlow]
  exact (hmain z).symm

end

end TiltedIsing.Impl.Transfer

end
