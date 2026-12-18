-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.EntropyTorusGridEntropy
import Mathlib.Tactic

/-!
# Finite conditional entropy identities for torus blocks

This module develops finite Shannon chain rules needed for the block/collar entropy estimate
(the proof of Lemma 5.3 [`lem:entropy-patch`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open scoped BigOperators

/-- The conditional distribution of the first coordinate given a value of the second. -/
@[expose] noncomputable def finiteConditionalLaw {α β : Type*} [Fintype α] [Fintype β]
    (p : α × β → ℝ) (b : β) (a : α) : ℝ :=
  p (a, b) / entropyMarginalRight p b

/-- A finite joint entropy is the marginal entropy plus the averaged entropy of its
conditional distributions. -/
theorem conditionalShannonEntropy_eq_weighted (α β : Type*) [Fintype α] [Fintype β]
    {p : α × β → ℝ} (hp : IsFiniteProbability p) :
    conditionalShannonEntropy p =
      ∑ b, entropyMarginalRight p b *
        shannonEntropy (finiteConditionalLaw p b) := by
  classical
  let m := entropyMarginalRight p
  let q := finiteConditionalLaw p
  have hm (b : β) : 0 ≤ m b := (hp.marginalRight).1 b
  have hqsum (b : β) :
      (∑ a, q b a) = if m b = 0 then 0 else 1 := by
    by_cases hb : m b = 0
    · rw [if_pos hb]
      apply Finset.sum_eq_zero
      intro a ha
      have hpa : p (a, b) = 0 := by
        have hle : p (a, b) ≤ m b := by
          dsimp [m, entropyMarginalRight]
          exact Finset.single_le_sum (fun a _ => hp.1 (a, b)) (Finset.mem_univ a)
        exact le_antisymm (by simpa [hb] using hle) (hp.1 _)
      simp [q, finiteConditionalLaw, m, hb, hpa]
    · have hsum : (∑ a, p (a, b)) = m b := by
        rfl
      calc
        (∑ a, q b a) = ∑ a, p (a, b) / m b := by rfl
        _ = (∑ a, p (a, b)) / m b := by rw [← Finset.sum_div]
        _ = (if m b = 0 then 0 else 1) := by simp [hsum, hb]
  have hfactor (a : α) (b : β) : p (a, b) = m b * q b a := by
    by_cases hb : m b = 0
    · have hle : p (a, b) ≤ m b := by
        dsimp [m, entropyMarginalRight]
        exact Finset.single_le_sum (fun a _ => hp.1 (a, b)) (Finset.mem_univ a)
      have hpa : p (a, b) = 0 := le_antisymm (by simpa [hb] using hle) (hp.1 _)
      simp [q, finiteConditionalLaw, m, hb, hpa]
    · change p (a, b) = m b * (p (a, b) / m b)
      field_simp [hb]
  have hsumEntropy :
      shannonEntropy p =
        ∑ b, (Real.negMulLog (m b) +
          m b * shannonEntropy (q b)) := by
    unfold shannonEntropy
    calc
      (∑ z : α × β, Real.negMulLog (p z)) =
          ∑ b, ∑ a, Real.negMulLog (m b * q b a) := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro a ha
            apply Finset.sum_congr rfl
            intro b hb
            rw [hfactor]
      _ = ∑ b, ∑ a,
          (q b a * Real.negMulLog (m b) +
            m b * Real.negMulLog (q b a)) := by
              apply Finset.sum_congr rfl
              intro b hb
              apply Finset.sum_congr rfl
              intro a ha
              exact Real.negMulLog_mul (m b) (q b a)
      _ = ∑ b, (Real.negMulLog (m b) +
          m b * shannonEntropy (q b)) := by
            apply Finset.sum_congr rfl
            intro b hb
            calc
              (∑ a, (q b a * Real.negMulLog (m b) +
                  m b * Real.negMulLog (q b a))) =
                  (∑ a, q b a) * Real.negMulLog (m b) +
                    m b * (∑ a, Real.negMulLog (q b a)) := by
                      rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
              _ = Real.negMulLog (m b) +
                  m b * shannonEntropy (q b) := by
                    rw [hqsum]
                    by_cases hm : m b = 0 <;> simp [hm, shannonEntropy]
  unfold conditionalShannonEntropy
  rw [hsumEntropy]
  unfold shannonEntropy
  calc
    (∑ b, (Real.negMulLog (m b) +
        m b * (∑ a, Real.negMulLog (q b a)))) -
      ∑ b, Real.negMulLog (m b) =
        ∑ b, m b * (∑ a, Real.negMulLog (q b a)) := by
          calc
            _ = (∑ b, Real.negMulLog (m b)) +
                ∑ b, m b * (∑ a, Real.negMulLog (q b a)) -
                  ∑ b, Real.negMulLog (m b) := by rw [Finset.sum_add_distrib]
            _ = _ := by ring
    _ = ∑ b, m b * shannonEntropy (q b) := rfl

/-- Conditioning a finite probability law on a positive-mass value gives a probability law. -/
theorem finiteConditionalLaw_isProbability {α β : Type*} [Fintype α] [Fintype β]
    {p : α × β → ℝ} (hp : IsFiniteProbability p) (b : β)
    (hb : entropyMarginalRight p b ≠ 0) :
    IsFiniteProbability (finiteConditionalLaw p b) := by
  classical
  refine ⟨fun a => div_nonneg (hp.1 (a,b)) (hp.marginalRight.1 b), ?_⟩
  calc
    (∑ a, finiteConditionalLaw p b a) =
        (∑ a, p (a,b)) / entropyMarginalRight p b := by
          simp only [finiteConditionalLaw]
          rw [← Finset.sum_div]
    _ = 1 := by
      rw [show (∑ a, p (a,b)) = entropyMarginalRight p b by rfl,
        div_self hb]

/-- Conditional subadditivity: observing an extra finite coordinate cannot increase the
conditional entropy. This is the finite conditional form of Shannon subadditivity. -/
theorem conditionalShannonEntropy_pair_conditioning_le
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {p : (α × γ) × β → ℝ} (hp : IsFiniteProbability p) :
    conditionalShannonEntropy p ≤
      conditionalShannonEntropy (entropyPush p fun x => (x.1.1, x.2)) +
        conditionalShannonEntropy (entropyPush p fun x => (x.1.2, x.2)) := by
  classical
  let pAB : α × β → ℝ := entropyPush p fun x => (x.1.1, x.2)
  let pCB : γ × β → ℝ := entropyPush p fun x => (x.1.2, x.2)
  have hpAB : IsFiniteProbability pAB := hp.push _
  have hpCB : IsFiniteProbability pCB := hp.push _
  have hdenAB : entropyMarginalRight pAB = entropyMarginalRight p := by
    calc
      entropyMarginalRight pAB = entropyPush pAB Prod.snd :=
        entropyMarginalRight_eq_push_snd pAB
      _ = entropyPush p Prod.snd := by
        change entropyPush (entropyPush p (fun x => (x.1.1, x.2))) Prod.snd = _
        rw [entropyPush_comp]
        congr 1
      _ = entropyMarginalRight p := by
        rw [← entropyMarginalRight_eq_push_snd p]
  have hdenCB : entropyMarginalRight pCB = entropyMarginalRight p := by
    calc
      entropyMarginalRight pCB = entropyPush pCB Prod.snd :=
        entropyMarginalRight_eq_push_snd pCB
      _ = entropyPush p Prod.snd := by
        change entropyPush (entropyPush p (fun x => (x.1.2, x.2))) Prod.snd = _
        rw [entropyPush_comp]
        congr 1
      _ = entropyMarginalRight p := by
        rw [← entropyMarginalRight_eq_push_snd p]
  have hpABmass (a : α) (b : β) : pAB (a,b) = ∑ c : γ, p ((a,c),b) := by
    unfold pAB entropyPush
    rw [Fintype.sum_prod_type]
    simp only [Prod.mk.injEq]
    calc
      (∑ z : α × γ, ∑ b' : β,
          if z.1 = a ∧ b' = b then p (z,b') else 0) =
        ∑ z : α × γ, if z.1 = a then p (z,b) else 0 := by
          apply Finset.sum_congr rfl
          intro z hz
          by_cases hza : z.1 = a
          · subst a
            simp [Fintype.sum_ite_eq']
          · simp [hza]
      _ = ∑ c : γ, p ((a,c),b) := by
        rw [Fintype.sum_prod_type]
        simp [Fintype.sum_ite_eq, eq_comm]
  have hpCBmass (c : γ) (b : β) : pCB (c,b) = ∑ a : α, p ((a,c),b) := by
    unfold pCB entropyPush
    rw [Fintype.sum_prod_type]
    simp only [Prod.mk.injEq]
    calc
      (∑ z : α × γ, ∑ b' : β,
          if z.2 = c ∧ b' = b then p (z,b') else 0) =
        ∑ z : α × γ, if z.2 = c then p (z,b) else 0 := by
          apply Finset.sum_congr rfl
          intro z hz
          by_cases hzc : z.2 = c
          · subst c
            simp [Fintype.sum_ite_eq']
          · simp [hzc]
      _ = ∑ a : α, p ((a,c),b) := by
        rw [Fintype.sum_prod_type]
        simp [Fintype.sum_ite_eq, eq_comm]
  have hleft (b : β) :
      entropyMarginalLeft (finiteConditionalLaw p b) = finiteConditionalLaw pAB b := by
    funext a
    unfold entropyMarginalLeft finiteConditionalLaw
    rw [← Finset.sum_div, ← hpABmass a b, hdenAB]
  have hright (b : β) :
      entropyMarginalRight (finiteConditionalLaw p b) = finiteConditionalLaw pCB b := by
    funext c
    unfold entropyMarginalRight finiteConditionalLaw
    rw [← Finset.sum_div, ← hpCBmass c b, hdenCB]
  have hterm (b : β) :
      entropyMarginalRight p b * shannonEntropy (finiteConditionalLaw p b) ≤
        entropyMarginalRight p b * shannonEntropy (finiteConditionalLaw pAB b) +
          entropyMarginalRight p b * shannonEntropy (finiteConditionalLaw pCB b) := by
    by_cases hb : entropyMarginalRight p b = 0
    · simp [hb]
    · have hpair := shannonEntropy_pair_le
        (finiteConditionalLaw_isProbability hp b hb)
      rw [hleft b, hright b] at hpair
      simpa [mul_add] using mul_le_mul_of_nonneg_left hpair (hp.marginalRight.1 b)
  rw [conditionalShannonEntropy_eq_weighted (α × γ) β hp,
      conditionalShannonEntropy_eq_weighted α β hpAB,
      conditionalShannonEntropy_eq_weighted γ β hpCB]
  rw [hdenAB, hdenCB]
  calc
    (∑ b, entropyMarginalRight p b *
        shannonEntropy (finiteConditionalLaw p b)) ≤
      ∑ b, (entropyMarginalRight p b *
        shannonEntropy (finiteConditionalLaw pAB b) +
        entropyMarginalRight p b *
          shannonEntropy (finiteConditionalLaw pCB b)) := by
            exact Finset.sum_le_sum fun b _ => hterm b
    _ = _ := by rw [Finset.sum_add_distrib]

/-- Conditional entropy decreases when the conditioning record is enlarged. -/
theorem conditionalShannonEntropy_mono_conditioning
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {p : α × (β × γ) → ℝ} (hp : IsFiniteProbability p) :
    conditionalShannonEntropy p ≤
      conditionalShannonEntropy (entropyPush p fun x => (x.1, x.2.1)) := by
  classical
  let fACB : α × (β × γ) → (α × γ) × β :=
    fun x => ((x.1, x.2.2), x.2.1)
  let fAB : α × (β × γ) → α × β := fun x => (x.1, x.2.1)
  let fCB : α × (β × γ) → γ × β := fun x => (x.2.2, x.2.1)
  let pACB := entropyPush p fACB
  let pAB := entropyPush p fAB
  let pCB := entropyPush p fCB
  have hpACB : IsFiniteProbability pACB := hp.push fACB
  have hcond := conditionalShannonEntropy_pair_conditioning_le hpACB
  have hprojAB : entropyPush pACB (fun x => (x.1.1, x.2)) = pAB := by
    change entropyPush (entropyPush p fACB) (fun x => (x.1.1, x.2)) =
      entropyPush p fAB
    rw [entropyPush_comp]
    congr 1
  have hprojCB : entropyPush pACB (fun x => (x.1.2, x.2)) = pCB := by
    change entropyPush (entropyPush p fACB) (fun x => (x.1.2, x.2)) =
      entropyPush p fCB
    rw [entropyPush_comp]
    congr 1
  have hpair : conditionalShannonEntropy pACB ≤
      conditionalShannonEntropy pAB + conditionalShannonEntropy pCB := by
    rw [hprojAB, hprojCB] at hcond
    exact hcond
  let eACB : α × (β × γ) ≃ (α × γ) × β := {
    toFun := fACB
    invFun := fun x => (x.1.1, (x.2, x.1.2))
    left_inv := by intro x; simp [fACB]
    right_inv := by intro x; simp [fACB] }
  have hjoint : shannonEntropy pACB = shannonEntropy p := by
    dsimp [pACB]
    exact shannonEntropy_push_injective p fACB eACB.injective
  have hmargACB : entropyMarginalRight pACB =
      entropyPush p (fun x => x.2.1) := by
    change entropyMarginalRight (entropyPush p fACB) = _
    rw [entropyMarginalRight_eq_push_snd, entropyPush_comp]
    rfl
  have hmargCB : entropyMarginalRight pCB =
      entropyPush p (fun x => x.2.1) := by
    change entropyMarginalRight (entropyPush p fCB) = _
    rw [entropyMarginalRight_eq_push_snd, entropyPush_comp]
    rfl
  have hcb : shannonEntropy pCB =
      shannonEntropy (entropyMarginalRight p) := by
    have hpush : pCB = entropyPush (entropyMarginalRight p) Prod.swap := by
      calc
        pCB = entropyPush p fCB := rfl
        _ = entropyPush (entropyPush p Prod.snd) Prod.swap := by
          rw [entropyPush_comp]
          congr 1
        _ = entropyPush (entropyMarginalRight p) Prod.swap := by
          rw [entropyMarginalRight_eq_push_snd]
    rw [hpush]
    exact shannonEntropy_push_injective _ _ Prod.swap_injective
  have hchain : conditionalShannonEntropy pACB =
      conditionalShannonEntropy p + conditionalShannonEntropy pCB := by
    unfold conditionalShannonEntropy
    rw [hjoint, hmargACB, hmargCB, hcb]
    ring
  have hpair' := hpair
  rw [hchain] at hpair'
  dsimp [pAB, fAB] at hpair'
  linarith

/-- Conditional entropy is unchanged by an injective recoding of the conditioning record. -/
theorem conditionalShannonEntropy_push_right_injective
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (p : α × β → ℝ) (f : β → γ) (hf : Function.Injective f) :
    conditionalShannonEntropy (entropyPush p fun z => (z.1, f z.2)) =
      conditionalShannonEntropy p := by
  classical
  have hpair : Function.Injective (fun z : α × β => (z.1, f z.2)) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have ha : a = a' := congrArg Prod.fst h
    have hb : f b = f b' := congrArg Prod.snd h
    exact Prod.ext ha (hf hb)
  have hjoint := shannonEntropy_push_injective p
    (fun z => (z.1, f z.2)) hpair
  have hmarg : entropyMarginalRight (entropyPush p fun z => (z.1, f z.2)) =
      entropyPush (entropyMarginalRight p) f := by
    calc
      entropyMarginalRight (entropyPush p fun z => (z.1, f z.2)) =
          entropyPush (entropyPush p (fun z => (z.1, f z.2))) Prod.snd :=
        entropyMarginalRight_eq_push_snd _
      _ = entropyPush p (Prod.snd ∘ fun z => (z.1, f z.2)) :=
        entropyPush_comp _ _ _
      _ = entropyPush p (f ∘ Prod.snd) := by
        congr 1
      _ = entropyPush (entropyPush p Prod.snd) f := by
        rw [← entropyPush_comp]
      _ = entropyPush (entropyMarginalRight p) f := by
        rw [← entropyMarginalRight_eq_push_snd p]
  have hmargEntropy : shannonEntropy
      (entropyMarginalRight (entropyPush p fun z => (z.1, f z.2))) =
      shannonEntropy (entropyMarginalRight p) := by
    rw [hmarg]
    exact shannonEntropy_push_injective (entropyMarginalRight p) f hf
  unfold conditionalShannonEntropy
  rw [hjoint, hmargEntropy]

end TiltedIsing.Impl.Dimers

end
