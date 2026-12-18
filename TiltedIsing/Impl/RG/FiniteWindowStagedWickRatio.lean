-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic

/-! # The arithmetic of the pure contraction bound 

A word with `f = 2n` fermion legs, presented at stage `j` (scale `s = 2^{-j}`) by a kernel of total
variation `‖K‖`, contracts `2p` of its legs through the shell covariance `C_j` of position-space
sup norm `≤ A s` (Gram--Hadamard bound for the Gaussian determinant of the `2p` contracted legs,
`≤ (A s)^p`, NOT proved here; `gramHadamardNode` is the internal mixed Gram--Hadamard inequality)
into a word with `2n - 2p` legs, kernel of total variation `≤ (A s)^p ‖K‖`, weight
`(H √(s/2))^{2n-2p}` at stage `j + 1` and the field division `‖(1+z)^{-1}‖^{n-p} ≤ (201/200)^{n-p}`
(`‖z‖ ≤ 1/201`). Relative to the stage-`j` weight `(H √s)^{2n}`, the `C(2n, 2p)` choices of the
contracted legs thus cost `C(2n, 2p) (201/400)^{n-p} (A / H²)^p`. The sum over `p ≥ 1` is
`stagedWickRatio (A / H²) n`.

* `stagedWickRatio_le`: for `0 ≤ x ≤ 1/400` and every `n`, `stagedWickRatio x n ≤ 8 x`
 (uniformly in the number of legs). Proof: `C(2n,2p) C(2p,2) = C(2n,2) C(2n-2,2p-2)` and the
 binomial theorem reduce the sum to `n (2n-1) (201/400)^n (1 + √t)^{2n-2} t`, `t = 400 x/201`,
 and `n (2n - 1) (29/50)^n ≤ 4`.
* `stagedWickRatio_budget`: for `H² ≥ 400 A` the ratio is at most `1/50`. -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- The relative cost of the contractions of a word of `2n` legs, scale halving and field division
included: `∑_{p=1}^n C(2n,2p) (201/400)^{n-p} x^p`, with `x = A / H²`. -/
def stagedWickRatio (x : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.Icc 1 n, ((2 * n).choose (2 * p) : ℝ) * (201 / 400 : ℝ) ^ (n - p) * x ^ p

theorem choose_le_mul_choose (n p : ℕ) (hp : 1 ≤ p) (_hpn : p ≤ n) :
    (2 * n).choose (2 * p) ≤ (2 * n).choose 2 * (2 * n - 2).choose (2 * p - 2) := by
  have h := Nat.choose_mul (n := 2 * n) (k := 2 * p) (s := 2) (by omega)
  have h2 : 1 ≤ (2 * p).choose 2 := by
    rw [Nat.choose_two_right]
    have : 2 ≤ 2 * p := by omega
    have h3 : (2 * p) * (2 * p - 1) ≥ 2 := by
      have : 1 ≤ 2 * p - 1 := by omega
      nlinarith
    omega
  calc (2 * n).choose (2 * p) ≤ (2 * n).choose (2 * p) * (2 * p).choose 2 :=
        Nat.le_mul_of_pos_right _ h2
    _ = _ := h

theorem even_binomial_le (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    ∑ q ∈ Finset.range (n + 1), ((2 * n).choose (2 * q) : ℝ) * t ^ q ≤ (1 + Real.sqrt t) ^ (2 * n) := by
  have h := add_pow (Real.sqrt t) 1 (2 * n)
  rw [add_comm 1 (Real.sqrt t), h]
  simp only [one_pow, mul_one]
  have himg : ∑ q ∈ Finset.range (n + 1), ((2 * n).choose (2 * q) : ℝ) * t ^ q =
      ∑ k ∈ (Finset.range (n + 1)).image (fun q => 2 * q),
        Real.sqrt t ^ k * ((2 * n).choose k : ℝ) := by
    rw [Finset.sum_image (fun a _ b _ hab => by omega)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [pow_mul, Real.sq_sqrt ht]
    ring
  rw [himg]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => by positivity)
  intro k hk
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hk
  rw [Finset.mem_range] at hq ⊢
  omega

theorem stagedWick_numeric (n : ℕ) : (n : ℝ) * (2 * n - 1) * (29 / 50 : ℝ) ^ n ≤ 4 := by
  have key : ∀ n : ℕ, 4 ≤ n → (n : ℝ) * (2 * n - 1) * (29 / 50 : ℝ) ^ n ≤ 28 * (29 / 50 : ℝ) ^ 4 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
      have hstep : ((n + 1 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) - 1) * (29 / 50 : ℝ) ^ (n + 1) ≤
          (n : ℝ) * (2 * n - 1) * (29 / 50 : ℝ) ^ n := by
        push_cast
        have hp : 0 < (29 / 50 : ℝ) ^ n := by positivity
        rw [pow_succ]
        have : ((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) - 1) * (29 / 50) ≤ (n : ℝ) * (2 * n - 1) := by
          nlinarith
        calc ((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) - 1) * ((29 / 50 : ℝ) ^ n * (29 / 50))
            = (((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) - 1) * (29 / 50)) * (29 / 50 : ℝ) ^ n := by ring
          _ ≤ ((n : ℝ) * (2 * n - 1)) * (29 / 50 : ℝ) ^ n := by gcongr
      exact hstep.trans ih
  by_cases h4 : 4 ≤ n
  · exact (key n h4).trans (by norm_num)
  · interval_cases n <;> norm_num

/-- The core estimate: `∑_{p=1}^{m+1} C(2m+2,2p) t^p ≤ (m+1)(2m+1) t (1+√t)^{2m}`. -/
theorem stagedWick_core (t : ℝ) (ht0 : 0 ≤ t) (m : ℕ) :
    ∑ p ∈ Finset.Icc 1 (m + 1), ((2 * (m + 1)).choose (2 * p) : ℝ) * t ^ p ≤
      ((2 * (m + 1)).choose 2 : ℝ) * t * (1 + Real.sqrt t) ^ (2 * m) := by
  have h1 : ∑ p ∈ Finset.Icc 1 (m + 1), ((2 * (m + 1)).choose (2 * p) : ℝ) * t ^ p ≤
      ∑ p ∈ Finset.Icc 1 (m + 1), ((2 * (m + 1)).choose 2 : ℝ) * t *
        (((2 * m).choose (2 * (p - 1)) : ℝ) * t ^ (p - 1)) := by
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Finset.mem_Icc] at hp
    have hch := choose_le_mul_choose (m + 1) p hp.1 hp.2
    have hch' : ((2 * (m + 1)).choose (2 * p) : ℝ) ≤
        ((2 * (m + 1)).choose 2 : ℝ) * ((2 * m).choose (2 * (p - 1)) : ℝ) := by
      have e1 : 2 * (m + 1) - 2 = 2 * m := by omega
      have e2 : 2 * p - 2 = 2 * (p - 1) := by omega
      rw [e1, e2] at hch
      exact_mod_cast hch
    have htp : t ^ p = t * t ^ (p - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [htp]
    calc ((2 * (m + 1)).choose (2 * p) : ℝ) * (t * t ^ (p - 1))
        ≤ (((2 * (m + 1)).choose 2 : ℝ) * ((2 * m).choose (2 * (p - 1)) : ℝ)) *
            (t * t ^ (p - 1)) := by gcongr
      _ = _ := by ring
  refine h1.trans ?_
  rw [← Finset.mul_sum]
  have h2 : ∑ p ∈ Finset.Icc 1 (m + 1), ((2 * m).choose (2 * (p - 1)) : ℝ) * t ^ (p - 1) =
      ∑ q ∈ Finset.range (m + 1), ((2 * m).choose (2 * q) : ℝ) * t ^ q := by
    refine Finset.sum_nbij' (fun p => p - 1) (fun q => q + 1) ?_ ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_Icc, Finset.mem_range] at hp ⊢; omega
    · intro q hq; simp only [Finset.mem_Icc, Finset.mem_range] at hq ⊢; omega
    · intro p hp; simp only [Finset.mem_Icc] at hp; omega
    · intro q hq; simp
    · intro p hp; rfl
  rw [h2]
  gcongr
  exact even_binomial_le t ht0 m

/-- The contractions of a word cost at most `8 x` of its mass, uniformly in the number of legs,
for `0 ≤ x ≤ 1/400`. -/
theorem stagedWickRatio_le (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 400) (n : ℕ) :
    stagedWickRatio x n ≤ 8 * x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [stagedWickRatio]
    linarith
  set t : ℝ := 400 * x / 201 with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 200 := by rw [ht]; linarith
  have hsq : Real.sqrt t ≤ 1 / 14 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  have hc : (1 + Real.sqrt t) ^ 2 ≤ 23 / 20 := by
    have h0 : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
    nlinarith
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- rewrite the sum with the common factor
  have hre : stagedWickRatio x (m + 1) =
      (201 / 400 : ℝ) ^ (m + 1) *
        ∑ p ∈ Finset.Icc 1 (m + 1), ((2 * (m + 1)).choose (2 * p) : ℝ) * t ^ p := by
    unfold stagedWickRatio
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_Icc] at hp
    have hpow : (201 / 400 : ℝ) ^ (m + 1) = (201 / 400 : ℝ) ^ (m + 1 - p) * (201 / 400 : ℝ) ^ p := by
      rw [← pow_add]; congr 1; omega
    have hxt : x ^ p = (201 / 400 : ℝ) ^ p * t ^ p := by
      rw [ht, ← mul_pow]; congr 1; ring
    rw [hxt, hpow]
    ring
  have hpow : (1 + Real.sqrt t) ^ (2 * m) ≤ (23 / 20 : ℝ) ^ (m + 1) := by
    rw [pow_mul]
    calc ((1 + Real.sqrt t) ^ 2) ^ m ≤ (23 / 20 : ℝ) ^ m := by gcongr
      _ ≤ (23 / 20 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hchoose : ((2 * (m + 1)).choose 2 : ℝ) =
      ((m + 1 : ℕ) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) - 1) := by
    rw [Nat.cast_choose_two]
    push_cast
    ring
  have hbase : (201 / 400 : ℝ) * (23 / 20) ≤ 29 / 50 := by norm_num
  rw [hre]
  calc (201 / 400 : ℝ) ^ (m + 1) * ∑ p ∈ Finset.Icc 1 (m + 1),
        ((2 * (m + 1)).choose (2 * p) : ℝ) * t ^ p
      ≤ (201 / 400 : ℝ) ^ (m + 1) *
          (((2 * (m + 1)).choose 2 : ℝ) * t * (1 + Real.sqrt t) ^ (2 * m)) := by
        gcongr
        exact stagedWick_core t ht0 m
    _ ≤ (201 / 400 : ℝ) ^ (m + 1) *
          (((2 * (m + 1)).choose 2 : ℝ) * t * (23 / 20 : ℝ) ^ (m + 1)) := by
        gcongr
    _ = (((m + 1 : ℕ) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) - 1) *
          ((201 / 400 : ℝ) * (23 / 20)) ^ (m + 1)) * t := by
        rw [hchoose, mul_pow]
        ring
    _ ≤ (((m + 1 : ℕ) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) - 1) * (29 / 50 : ℝ) ^ (m + 1)) * t := by
        have hm : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) - 1) := by
          have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          nlinarith
        gcongr
    _ ≤ 4 * t := by
        have := stagedWick_numeric (m + 1)
        nlinarith
    _ ≤ 8 * x := by rw [ht]; linarith

/-- Budget: for `H² ≥ 400 A` the contraction ratio at `x = A / H²` is at most `1/50`. -/
theorem stagedWickRatio_budget {A H : ℝ} (hA : 0 < A) (hH : 400 * A ≤ H ^ 2) (n : ℕ) :
    stagedWickRatio (A / H ^ 2) n ≤ 1 / 50 := by
  have hH2 : 0 < H ^ 2 := lt_of_lt_of_le (by positivity) hH
  have hx0 : 0 ≤ A / H ^ 2 := by positivity
  have hx : A / H ^ 2 ≤ 1 / 400 := by
    rw [div_le_iff₀ hH2]; linarith
  have := stagedWickRatio_le _ hx0 hx n
  linarith

end

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
