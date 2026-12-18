-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Partition-sum induction for the marked prices through a prefix -/

public section

open Fin Set Function

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open OrderedFinpartition in
/-- Every strictly monotone map from a nonempty `Fin n` into `Fin m` parametrizes a part of some
ordered finpartition of `Fin m`. -/
theorem orderedFinpartition_exists_part_eq_of_strictMono (m : ℕ) :
    ∀ (n : ℕ) (e : Fin n → Fin m), 0 < n → StrictMono e →
      ∃ (p : OrderedFinpartition m) (a : Fin p.length),
        ∃ (h : p.partSize a = n), ∀ q, p.emb a q = e (Fin.cast h q) := by
  induction m with
  | zero =>
    intro n e hn _
    exact (e ⟨0, hn⟩).elim0
  | succ m ih =>
    intro n e hn he
    by_cases h0 : e ⟨0, hn⟩ = 0
    · rcases Nat.lt_or_ge 1 n with hn1 | hn1
      · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        have hne : ∀ q : Fin n', e q.succ ≠ 0 := by
          intro q hq
          have := he (Fin.succ_pos q)
          rw [show e 0 = 0 from h0, hq] at this
          exact lt_irrefl _ this
        let e' : Fin n' → Fin m := fun q => (e q.succ).pred (hne q)
        have he' : StrictMono e' := fun a b hab => by
          simpa [e', Fin.pred_lt_pred_iff] using he (Fin.succ_lt_succ_iff.mpr hab)
        obtain ⟨p', a', h', hq⟩ := ih n' e' (by omega) he'
        subst h'
        refine ⟨p'.extendMiddle a', a', ?_, ?_⟩
        · simp [extendMiddle]
        · intro q
          simp only [extendMiddle, ↓reduceDIte]
          have key : ∀ r : Fin (p'.partSize a' + 1),
              (cases (motive := fun _ => Fin (m + 1)) 0 (succ ∘ p'.emb a')) r = e r := by
            intro r
            induction r using Fin.cases with
            | zero => exact h0.symm
            | succ i =>
              rw [cases_succ, comp_apply, hq i]
              simp [e']
          exact key _
      · have hn1' : n = 1 := by omega
        subst hn1'
        refine ⟨(atomic m).extendLeft, ⟨0, Nat.succ_pos m⟩, rfl, ?_⟩
        intro q
        have hq0 : Fin.cast (by rfl) q = (⟨0, hn⟩ : Fin 1) := Subsingleton.elim _ _
        rw [hq0, h0]
        rfl
    · have hne : ∀ q : Fin n, e q ≠ 0 := by
        intro q hq
        have h1 : e ⟨0, hn⟩ ≤ e q := he.monotone (Nat.zero_le _)
        rw [hq] at h1
        exact h0 (le_antisymm h1 (Fin.zero_le _))
      let e' : Fin n → Fin m := fun q => (e q).pred (hne q)
      have he' : StrictMono e' := fun a b hab => by
        simpa [e', Fin.pred_lt_pred_iff] using he hab
      obtain ⟨p', a', h', hq⟩ := ih n e' hn he'
      subst h'
      refine ⟨p'.extendLeft, a'.succ, rfl, ?_⟩
      intro q
      have hq' : p'.emb a' q = e' q := hq q
      show succ (p'.emb a' q) = e q
      rw [hq']
      simp [e']

/-- The marked jet price of an `n`-fold connected order, up to the common field-weight
constants `A` and `F`. -/
@[expose] noncomputable def stagedMarkedPrice (A F : ℝ) (n : ℕ) : ℝ :=
  2 ^ (n + 1) * (n.factorial : ℝ) * (A * F) ^ (n - 1) * (n : ℝ) ^ n / n.factorial

theorem stagedMarkedPrice_nonneg {A F : ℝ} (hA : 0 ≤ A) (hF : 0 ≤ F) (n : ℕ) :
    0 ≤ stagedMarkedPrice A F n := by
  unfold stagedMarkedPrice
  positivity

/-- The partition-sum recursion of the marked bounds through the prefix levels. -/
@[expose] noncomputable def stagedMarkedBound (price : ℕ → ℝ) (M₀ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => M₀
  | k + 1 => fun n => ∑ p : OrderedFinpartition n,
      price p.length * ∏ a, stagedMarkedBound price M₀ k (p.partSize a)

/-- Pointwise induction of marked bounds through a prefix: a level-`k` bound on the jets in the
standard basis directions along every strictly monotone index tuple propagates through a step
bound of partition-sum form. -/
theorem stagedMarkedBound_induction {m : ℕ} (price : ℕ → ℝ) (hprice : ∀ n, 0 ≤ price n)
    (M₀ : ℕ → ℝ) (Y : ℕ → ∀ n : ℕ, (Fin n → Fin m) → ℝ) (hY : ∀ k n e, 0 ≤ Y k n e) (j : ℕ)
    (hBase : ∀ n, 0 < n → ∀ e : Fin n → Fin m, StrictMono e → Y 0 n e ≤ M₀ n)
    (hStep : ∀ k < j, ∀ n, 0 < n → ∀ e : Fin n → Fin m, StrictMono e →
      Y (k + 1) n e ≤ ∑ p : OrderedFinpartition n,
        price p.length * ∏ a, Y k (p.partSize a) (e ∘ p.emb a)) :
    ∀ k ≤ j, ∀ n, 0 < n → ∀ e : Fin n → Fin m, StrictMono e →
      Y k n e ≤ stagedMarkedBound price M₀ k n := by
  intro k
  induction k with
  | zero => intro _ n hn e he; exact hBase n hn e he
  | succ k ih =>
    intro hk n hn e he
    refine (hStep k (Nat.lt_of_succ_le hk) n hn e he).trans
      (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hprice _))
    exact Finset.prod_le_prod₀ (fun a _ => hY _ _ _) fun a _ =>
      ih (Nat.le_of_succ_le hk) _ (p.partSize_pos a) _ (he.comp (p.emb_strictMono a))

/-- The base marked bounds along the ordered blocks of `Fin m` give the base bounds along every
strictly monotone tuple. -/
theorem stagedMarkedBase_of_blocks {m : ℕ} (Y : ∀ n : ℕ, (Fin n → Fin m) → ℝ) (M₀ : ℕ → ℝ)
    (h : ∀ (p : OrderedFinpartition m) (a : Fin p.length),
      Y (p.partSize a) (p.emb a) ≤ M₀ (p.partSize a)) :
    ∀ n, 0 < n → ∀ e : Fin n → Fin m, StrictMono e → Y n e ≤ M₀ n := by
  intro n hn e he
  obtain ⟨p, a, rfl, hq⟩ := orderedFinpartition_exists_part_eq_of_strictMono m n e hn he
  have : p.emb a = e := funext hq
  rw [← this]
  exact h p a

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
