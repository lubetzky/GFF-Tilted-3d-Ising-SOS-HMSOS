-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.EntropyTorusSetChain
public import TiltedIsing.Impl.Dimers.EntropyTorusAsymptotic
import Mathlib.Tactic

/-!
# Finite conditional entropy and collar Markov laws

This module isolates the finite Shannon argument used to pass from conditioning on a full
exterior record to conditioning on a local collar (the proof of Lemma 5.3 [`lem:entropy-patch`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open scoped BigOperators

private theorem entropyPush_eq_fiber_sum {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β]
    (p : α → ℝ) (f : α → β) (b : β) :
    entropyPush p f b = ∑ a, if f a = b then p a else 0 := by
  classical
  unfold entropyPush
  apply Finset.sum_congr rfl
  intro a ha
  by_cases h : f a = b <;> simp [h]

private theorem entropyPush_pair_atom {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq α] [DecidableEq γ]
    (p : α × β → ℝ) (g : β → γ) (a : α) (c : γ) :
    entropyPush p (fun z => (z.1, g z.2)) (a, c) =
      ∑ b, if g b = c then p (a, b) else 0 := by
  classical
  unfold entropyPush
  rw [Fintype.sum_prod_type]
  simp_rw [Prod.mk.injEq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  by_cases hbc : g b = c
  · simp [hbc]
  · simp [hbc]

/-- The atom masses of a pair law factor through a coarser conditioning record if the
conditional kernel depends only on that record. -/
theorem entropyPush_pair_atom_factor {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq α] [DecidableEq γ]
    (p : α × β → ℝ) (g : β → γ) (q : γ → α → ℝ)
    (hfactor : ∀ a b, p (a, b) = entropyMarginalRight p b * q (g b) a)
    (a : α) (c : γ) :
    entropyPush p (fun z => (z.1, g z.2)) (a, c) =
      entropyPush (entropyMarginalRight p) g c * q c a := by
  classical
  rw [entropyPush_pair_atom]
  calc
    (∑ b, if g b = c then p (a, b) else 0) =
        ∑ b, if g b = c then entropyMarginalRight p b * q (g b) a else 0 := by
          apply Finset.sum_congr rfl
          intro b hb
          rw [hfactor]
    _ = (∑ b, if g b = c then entropyMarginalRight p b else 0) * q c a := by
          calc
            _ = ∑ b, (if g b = c then entropyMarginalRight p b else 0) * q c a := by
              apply Finset.sum_congr rfl
              intro b hb
              by_cases hbc : g b = c <;> simp [hbc]
            _ = _ := by rw [Finset.sum_mul]
    _ = entropyPush (entropyMarginalRight p) g c * q c a := by
          rw [entropyPush_eq_fiber_sum]

/-- If the conditional law of the first coordinate depends only on a coarsening of the conditioning coordinate, then conditioning on either coordinate gives the same conditional Shannon entropy (the proof of Lemma 5.3 [`lem:entropy-patch`]). -/
theorem conditionalShannonEntropy_eq_of_kernel_through_map
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (p : α × β → ℝ) (hp : IsFiniteProbability p) (g : β → γ)
    (q : γ → α → ℝ)
    (hkernel : ∀ b, entropyMarginalRight p b ≠ 0 →
      finiteConditionalLaw p b = q (g b)) :
    conditionalShannonEntropy p =
      conditionalShannonEntropy (entropyPush p fun z => (z.1, g z.2)) := by
  classical
  let p' := entropyPush p (fun z => (z.1, g z.2))
  have hp' : IsFiniteProbability p' := hp.push _
  have hmarg : entropyMarginalRight p' = entropyPush (entropyMarginalRight p) g := by
    calc
      entropyMarginalRight p' = entropyPush p' Prod.snd := entropyMarginalRight_eq_push_snd _
      _ = entropyPush p (Prod.snd ∘ fun z => (z.1, g z.2)) := entropyPush_comp _ _ _
      _ = entropyPush (entropyMarginalRight p) g := by
        change entropyPush p (g ∘ Prod.snd) = _
        rw [← entropyPush_comp, ← entropyMarginalRight_eq_push_snd]
  have hkernel' : ∀ c, entropyMarginalRight p' c ≠ 0 →
      finiteConditionalLaw p' c = q c := by
    intro c hc
    funext a
    have hfactor (b : β) (x : α) :
        p (x, b) = entropyMarginalRight p b * q (g b) x := by
      by_cases hb : entropyMarginalRight p b = 0
      · have hle : p (x, b) ≤ entropyMarginalRight p b := by
          dsimp [entropyMarginalRight]
          exact Finset.single_le_sum (fun y _ => hp.1 (y, b)) (Finset.mem_univ x)
        have hpx : p (x, b) = 0 := le_antisymm (by simpa [hb] using hle) (hp.1 _)
        simp [hb, hpx]
      · have hcond := hkernel b hb
        have hval := congrFun hcond x
        dsimp [finiteConditionalLaw] at hval
        field_simp [hb] at hval
        exact hval
    have hatom := entropyPush_pair_atom_factor p g q (fun x y => hfactor y x) a c
    have hden : entropyMarginalRight p' c = entropyPush (entropyMarginalRight p) g c :=
      congrFun hmarg c
    change entropyPush p (fun z => (z.1, g z.2)) (a, c) /
        entropyMarginalRight p' c = q c a
    rw [hatom, hden]
    have hc' : entropyPush (entropyMarginalRight p) g c ≠ 0 := by
      rw [← hden]
      exact hc
    field_simp [hc']
  rw [conditionalShannonEntropy_eq_weighted _ _ hp,
      conditionalShannonEntropy_eq_weighted _ _ hp']
  calc
    (∑ b, entropyMarginalRight p b *
        shannonEntropy (finiteConditionalLaw p b)) =
      ∑ b, entropyMarginalRight p b * shannonEntropy (q (g b)) := by
        apply Finset.sum_congr rfl
        intro b hb
        by_cases hb' : entropyMarginalRight p b = 0
        · simp [hb']
        · rw [hkernel b hb']
    _ = ∑ c, entropyPush (entropyMarginalRight p) g c * shannonEntropy (q c) := by
        calc
          _ = ∑ b, ∑ c, if g b = c then
                entropyMarginalRight p b * shannonEntropy (q c) else 0 := by
              apply Finset.sum_congr rfl
              intro b hb
              simp [eq_comm]
          _ = ∑ c, ∑ b, if g b = c then
                entropyMarginalRight p b * shannonEntropy (q c) else 0 := Finset.sum_comm
          _ = ∑ c, (∑ b, if g b = c then entropyMarginalRight p b else 0) *
                shannonEntropy (q c) := by
              apply Finset.sum_congr rfl
              intro c hc
              calc
                _ = ∑ b, (if g b = c then entropyMarginalRight p b else 0) *
                      shannonEntropy (q c) := by
                  apply Finset.sum_congr rfl
                  intro b hb
                  by_cases hbc : g b = c <;> simp [hbc]
                _ = _ := by rw [← Finset.sum_mul]
          _ = _ := by
              apply Finset.sum_congr rfl
              intro c hc
              rw [entropyPush_eq_fiber_sum]
    _ = ∑ c, entropyMarginalRight p' c *
        shannonEntropy (finiteConditionalLaw p' c) := by
        apply Finset.sum_congr rfl
        intro c hc
        have hcoeff : entropyPush (entropyMarginalRight p) g c =
            entropyMarginalRight p' c := (congrFun hmarg c).symm
        by_cases hc' : entropyMarginalRight p' c = 0
        · calc
            entropyPush (entropyMarginalRight p) g c * shannonEntropy (q c) =
                entropyMarginalRight p' c * shannonEntropy (q c) := by rw [hcoeff]
            _ = entropyMarginalRight p' c *
                shannonEntropy (finiteConditionalLaw p' c) := by simp [hc']
        · calc
            entropyPush (entropyMarginalRight p) g c * shannonEntropy (q c) =
                entropyMarginalRight p' c * shannonEntropy (q c) := by rw [hcoeff]
            _ = entropyMarginalRight p' c *
                shannonEntropy (finiteConditionalLaw p' c) := by rw [hkernel' c hc']

/-- A finite conditional law that is constant on every positive-mass fiber of a coarsening has
the same conditional entropy given the full record and the coarsened record. -/
theorem conditionalShannonEntropy_eq_of_kernel_constant_on_fibers
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (p : α × β → ℝ) (hp : IsFiniteProbability p) (g : β → γ)
    (hconstant : ∀ b b', entropyMarginalRight p b ≠ 0 →
      entropyMarginalRight p b' ≠ 0 → g b = g b' →
      finiteConditionalLaw p b = finiteConditionalLaw p b') :
    conditionalShannonEntropy p =
      conditionalShannonEntropy (entropyPush p fun z => (z.1, g z.2)) := by
  classical
  let p' := entropyPush p (fun z => (z.1, g z.2))
  have hp' : IsFiniteProbability p' := hp.push _
  have hmarg : entropyMarginalRight p' = entropyPush (entropyMarginalRight p) g := by
    calc
      entropyMarginalRight p' = entropyPush p' Prod.snd := entropyMarginalRight_eq_push_snd _
      _ = entropyPush p (Prod.snd ∘ fun z => (z.1, g z.2)) := entropyPush_comp _ _ _
      _ = entropyPush (entropyMarginalRight p) g := by
        change entropyPush p (g ∘ Prod.snd) = _
        rw [← entropyPush_comp, ← entropyMarginalRight_eq_push_snd]
  have hfiber (c : γ) (hc : entropyMarginalRight p' c ≠ 0) :
      ∃ b, g b = c ∧ entropyMarginalRight p b ≠ 0 := by
    by_contra hnone
    have hzero (b : β) (hbc : g b = c) : entropyMarginalRight p b = 0 := by
      by_contra hb
      exact hnone ⟨b, hbc, hb⟩
    have hpushzero : entropyPush (entropyMarginalRight p) g c = 0 := by
      rw [entropyPush_eq_fiber_sum]
      apply Finset.sum_eq_zero
      intro b hb
      by_cases hbc : g b = c
      · simp [hbc, hzero b hbc]
      · simp [hbc]
    apply hc
    rw [hmarg, hpushzero]
  let q : γ → α → ℝ := fun c =>
    if hc : entropyMarginalRight p' c ≠ 0 then
      finiteConditionalLaw p (Classical.choose (hfiber c hc))
    else fun _ => 0
  have hkernel : ∀ b, entropyMarginalRight p b ≠ 0 →
      finiteConditionalLaw p b = q (g b) := by
    intro b hb
    have hmargPos : entropyMarginalRight p' (g b) ≠ 0 := by
      have hpos : 0 < entropyMarginalRight p b :=
        lt_of_le_of_ne (hp.marginalRight.1 b) (Ne.symm hb)
      have hlePush : entropyMarginalRight p b ≤
          entropyPush (entropyMarginalRight p) g (g b) := by
        rw [entropyPush_eq_fiber_sum]
        have hsum := Finset.single_le_sum
          (fun b' _ => show 0 ≤
              (if g b' = g b then entropyMarginalRight p b' else 0) by
            by_cases heq : g b' = g b
            · simp [heq, hp.marginalRight.1 b']
            · simp [heq])
          (Finset.mem_univ b)
        simpa using hsum
      rw [hmarg]
      exact ne_of_gt (lt_of_lt_of_le hpos hlePush)
    have hspec := Classical.choose_spec (hfiber (g b) hmargPos)
    have hkernel := hconstant b (Classical.choose (hfiber (g b) hmargPos))
      hb hspec.2 hspec.1.symm
    simpa [q, hmargPos] using hkernel
  exact conditionalShannonEntropy_eq_of_kernel_through_map p hp g q hkernel

end TiltedIsing.Impl.Dimers

end
