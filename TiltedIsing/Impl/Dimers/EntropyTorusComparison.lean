-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.EntropyTorusGibbs

import Mathlib.Tactic

/-!
# Entropy comparison for the finite torus laws

Finite-record comparisons used in the internal entropy half of the free-liquid entropy–pressure input
(§5.1 [`sec:fat-determinant`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

/-- An injective deterministic record preserves the entropy of a finite law. -/
theorem shannonEntropy_push_injective {α β : Type*} [Fintype α] [Fintype β]
    (p : α → ℝ) (f : α → β) (hf : Function.Injective f) :
    shannonEntropy (entropyPush p f) = shannonEntropy p := by
  classical
  have hpush (a : α) : entropyPush p f (f a) = p a := by
    unfold entropyPush
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hne
      have hfb : f b ≠ f a := fun h => hne (hf h)
      simp [hfb]
    · simp
  have hnot (b : β) (hb : b ∉ Set.range f) : entropyPush p f b = 0 := by
    unfold entropyPush
    apply Finset.sum_eq_zero
    intro a ha
    simp only [ite_eq_right_iff]
    intro hEq
    exact (hb ⟨a, hEq⟩).elim
  let good : Finset β := Finset.univ.filter (fun b => b ∈ Set.range f)
  let bad : Finset β := Finset.univ.filter (fun b => b ∉ Set.range f)
  have hgood :
      (∑ a, Real.negMulLog (p a)) =
        ∑ b ∈ good, Real.negMulLog (entropyPush p f b) := by
    unfold good
    apply Finset.sum_bij (fun a _ => f a)
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, rfl⟩⟩
    · intro a ha b hb h
      exact hf h
    · intro b hb
      obtain ⟨a, hfa⟩ := (Finset.mem_filter.mp hb).2
      exact ⟨a, Finset.mem_univ _, hfa⟩
    · intro a ha
      simp [hpush]
  have hbad : ∑ b ∈ bad, Real.negMulLog (entropyPush p f b) = 0 := by
    unfold bad
    apply Finset.sum_eq_zero
    intro b hb
    have hb' := (Finset.mem_filter.mp hb).2
    rw [hnot b hb']
    simp
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset β)) (p := fun b => b ∈ Set.range f)
    (fun b => Real.negMulLog (entropyPush p f b))
  unfold shannonEntropy
  calc
    (∑ b : β, Real.negMulLog (entropyPush p f b)) =
        (∑ b ∈ good, Real.negMulLog (entropyPush p f b)) +
          ∑ b ∈ bad, Real.negMulLog (entropyPush p f b) := by
            simpa [good, bad] using hsplit.symm
    _ = ∑ a, Real.negMulLog (p a) := by rw [hbad, add_zero, ← hgood]

/-- Conditioning on a finite record can reduce entropy by at most the entropy of that record.
This is the finite Shannon inequality used for the collar correction in the torus lower bound. -/
theorem conditionalShannonEntropy_ge_left_sub_right {α β : Type*} [Fintype α] [Fintype β]
    {p : α × β → ℝ} (hp : IsFiniteProbability p) :
    conditionalShannonEntropy p ≥
      shannonEntropy (entropyMarginalLeft p) - shannonEntropy (entropyMarginalRight p) := by
  classical
  have hproj : entropyPush p Prod.fst = entropyMarginalLeft p := by
    funext a
    change (∑ z : α × β, if z.1 = a then p z else 0) = _
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · simp [entropyMarginalLeft]
    · intro b _ hba
      simp [hba]
    · simp
  have hleft := shannonEntropy_push_le hp Prod.fst
  rw [hproj] at hleft
  unfold conditionalShannonEntropy
  linarith

/-- Conditioning on a finite record with alphabet `β` costs at most `log |β|` nats. -/
theorem conditionalShannonEntropy_ge_left_sub_log_card {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty β] {p : α × β → ℝ} (hp : IsFiniteProbability p) :
    conditionalShannonEntropy p ≥
      shannonEntropy (entropyMarginalLeft p) - Real.log (Fintype.card β) := by
  have hright := shannonEntropy_le_log_card (hp.marginalRight)
  linarith [conditionalShannonEntropy_ge_left_sub_right hp]

/-- For a collar record of `k` ternary orientations, the conditional entropy of a block is at
least its marginal entropy minus `k log 3` (the proof of Lemma 5.3 [`lem:entropy-patch`]). -/
theorem conditionalShannonEntropy_ge_left_sub_orientation_collar
    {α : Type*} [Fintype α] {C : Type*} [Fintype C] [DecidableEq C]
    {p : α × (C → Fin 3) → ℝ} (hp : IsFiniteProbability p) :
    conditionalShannonEntropy p ≥
      shannonEntropy (entropyMarginalLeft p) - (Fintype.card C : ℝ) * Real.log 3 := by
  have h := conditionalShannonEntropy_ge_left_sub_log_card hp
  have hcard : Fintype.card (C → Fin 3) = 3 ^ Fintype.card C := by
    simp [Fintype.card_fun]
  have hrealcard : (Fintype.card (C → Fin 3) : ℝ) =
      3 ^ (Fintype.card C : ℕ) := by exact_mod_cast hcard
  have hlog : Real.log (Fintype.card (C → Fin 3) : ℝ) =
      (Fintype.card C : ℝ) * Real.log 3 := by
    rw [hrealcard, Real.log_pow]
  simpa [hlog] using h

/-!
### Statement — `conditionalShannonEntropy_ge_left_sub_orientation_collar`

Lean statement, verbatim:

```lean
theorem conditionalShannonEntropy_ge_left_sub_orientation_collar
    {α : Type*} [Fintype α] {C : Type*} [Fintype C]
    {p : α × (C → Fin 3) → ℝ} (hp : IsFiniteProbability p) :
    conditionalShannonEntropy p ≥
      shannonEntropy (entropyMarginalLeft p) - (Fintype.card C : ℝ) * Real.log 3
```

- Block record: the first marginal on `α`.
- Collar record: the second coordinate, a ternary orientation at each site in `C`.
- Finite probability law: `hp`.
- Conclusion: conditioning on this collar loses at most `|C| log 3` nats.
- In the square-torus application the one-cell collar has `4L+4` sites; the Markov equality
  between conditioning on the full exterior and this collar is a separate geometric/Gibbs step.
-/

end TiltedIsing.Impl.Dimers

end
