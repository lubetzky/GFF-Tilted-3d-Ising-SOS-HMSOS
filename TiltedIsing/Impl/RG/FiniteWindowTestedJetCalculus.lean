-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Chain rule for mixed jets with the one full block separated 

Generic calculus behind the induction on source subsets of the tested-shell bound. For maps
`U: E → E'` and `Φ : E' → G` that are `C^k` at `x` and `U x`, the `k`-th derivative of `Φ ∘ U`
at `x` is the sum over `OrderedFinpartition k` of the `length`-th derivative of `Φ` applied to the
block derivatives of `U` (`iteratedFDeriv_comp`). If the derivatives of `Φ` at `U x` are bounded
by seminorms in the multilinear sense `μ (D^n Φ y) ≤ c n ∏ ν (y i)`, then the one-block partition
contributes `c 1 ν (D^k U v)` and every other partition has at least two blocks, each of size
less than `k`. -/

public section

open Finset
open scoped ContDiff

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

section generic

variable {E E' G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- Explicit chain rule of order `k` along ordered finpartitions (`iteratedFDeriv_comp`). -/
theorem iteratedFDeriv_comp_apply_sum {Φ : E' → G} {U : E → E'} {x : E} {k : ℕ}
    (hΦ : ContDiffAt ℂ k Φ (U x)) (hU : ContDiffAt ℂ k U x) (v : Fin k → E) :
    iteratedFDeriv ℂ k (Φ ∘ U) x v =
      ∑ p : OrderedFinpartition k, iteratedFDeriv ℂ p.length Φ (U x) (fun b =>
        iteratedFDeriv ℂ (p.partSize b) U x (v ∘ p.emb b)) := by
  rw [iteratedFDeriv_comp hΦ hU (n := (k : WithTop ℕ∞)) le_rfl]
  simp only [FormalMultilinearSeries.taylorComp, _root_.sum_apply,
    FormalMultilinearSeries.compAlongOrderedFinpartition_apply,
    OrderedFinpartition.applyOrderedFinpartition_apply, ftaylorSeries, Function.comp_def]

/-- Triangle inequality for finite sums under a seminorm. -/
theorem seminorm_sum_le {ι : Type*} (μ : Seminorm ℂ G) (s : Finset ι) (f : ι → G) :
    μ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add μ _ _).trans (add_le_add le_rfl ih)

/-- The chain rule with multilinear seminorm bounds on the outer derivatives, required only on
inputs from a set `T` that contains all the derivatives of the inner map `U` at `x`. -/
theorem seminorm_iteratedFDeriv_comp_le {Φ : E' → G} {U : E → E'} {x : E} {k : ℕ} (hk : 0 < k)
    (hΦ : ContDiffAt ℂ k Φ (U x)) (hU : ContDiffAt ℂ k U x)
    (T : Set E') (hUT : ∀ n (v : Fin n → E), iteratedFDeriv ℂ n U x v ∈ T)
    (ν : Seminorm ℂ E') (μ : Seminorm ℂ G) (c : ℕ → ℝ)
    (hc : ∀ n, 1 ≤ n → n ≤ k → ∀ y : Fin n → E', (∀ i, y i ∈ T) →
      μ (iteratedFDeriv ℂ n Φ (U x) y) ≤ c n * ∏ i, ν (y i)) (v : Fin k → E) :
    μ (iteratedFDeriv ℂ k (Φ ∘ U) x v) ≤
      ∑ p : OrderedFinpartition k, c p.length *
        ∏ b, ν (iteratedFDeriv ℂ (p.partSize b) U x (v ∘ p.emb b)) := by
  rw [iteratedFDeriv_comp_apply_sum hΦ hU]
  refine (seminorm_sum_le μ _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  exact hc p.length (p.length_pos hk) p.length_le _ fun b => hUT _ _

/-- The one-block ordered finpartition of `Fin k`. -/
def oneBlock (k : ℕ) (hk : 0 < k) : OrderedFinpartition k where
  length := 1
  partSize _ := k
  partSize_pos _ := hk
  emb _ := id
  emb_strictMono _ := strictMono_id
  parts_strictMono := Subsingleton.strictMono _
  disjoint := fun i _ j _ hij => absurd (Subsingleton.elim i j) hij
  cover x := ⟨0, x, rfl⟩

/-- A partition with one block is the one-block partition. -/
theorem OrderedFinpartition.eq_oneBlock_of_length_eq_one {k : ℕ} (hk : 0 < k)
    (p : OrderedFinpartition k) (h : p.length = 1) : p = oneBlock k hk := by
  rcases p with ⟨len, ps, hpos, emb, hmono, hparts, hdisj, hcov⟩
  simp only at h
  subst h
  have hsz : ps 0 = k := by
    refine le_antisymm ?_ ?_
    · simpa using Fintype.card_le_of_injective _ (hmono 0).injective
    · have hs : Function.Surjective (emb 0) := by
        intro x
        obtain ⟨m, hm⟩ := hcov x
        obtain rfl : m = 0 := Subsingleton.elim _ _
        exact hm
      simpa using Fintype.card_le_of_surjective _ hs
  have hps : ps = fun _ => k := funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact hsz
  subst hps
  have hemb : emb = fun _ => id := funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (hmono 0).eq_id
  subst hemb
  rfl

/-- A partition other than the one-block partition has at least two blocks. -/
theorem OrderedFinpartition.two_le_length_of_ne_oneBlock {k : ℕ} (hk : 0 < k)
    (p : OrderedFinpartition k) (h : p ≠ oneBlock k hk) : 2 ≤ p.length := by
  by_contra hlt
  have h1 : p.length = 1 := le_antisymm (by omega) (p.length_pos hk)
  exact h (OrderedFinpartition.eq_oneBlock_of_length_eq_one hk p h1)

/-- A partition with at least two blocks has all blocks of size strictly less than `k`. -/
theorem OrderedFinpartition.partSize_lt_of_two_le_length {k : ℕ}
    (p : OrderedFinpartition k) (h : 2 ≤ p.length) (b : Fin p.length) : p.partSize b < k := by
  by_contra hge
  have hle : p.partSize b = k := le_antisymm (p.partSize_le b) (not_lt.mp hge)
  obtain ⟨b', hb'⟩ : ∃ b' : Fin p.length, b' ≠ b := by
    by_contra hall
    push Not at hall
    have : p.length ≤ 1 := by
      refine Nat.le_of_not_lt fun hl => ?_
      have h0 : (⟨0, by omega⟩ : Fin p.length) = b := hall _
      have h1 : (⟨1, by omega⟩ : Fin p.length) = b := hall _
      have := h0.trans h1.symm
      simp [Fin.ext_iff] at this
    omega
  have hinj : Function.Injective (p.emb b) := (p.emb_strictMono b).injective
  have hsurj : Function.Surjective (p.emb b) := by
    have hbij : Function.Bijective (p.emb b) := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨hinj, by simp [hle]⟩
    exact hbij.2
  obtain ⟨a, ha⟩ := hsurj (p.emb b' ⟨0, p.partSize_pos b'⟩)
  have := p.disjoint (Set.mem_univ b) (Set.mem_univ b') (Ne.symm hb')
  exact Set.disjoint_left.mp this ⟨a, ha⟩ ⟨_, rfl⟩

/-- The chain rule bound with the one full block separated from the proper partitions:
`μ (D^k (Φ ∘ U) v) ≤ c 1 ν (D^k U v) + ∑_{p, |p| ≥ 2} c |p| ∏_b ν (D^{|b|} U (v ∘ emb b))`;
the multilinear bound on `Φ` is needed only on the set `T` of the jets of `U`. -/
theorem seminorm_iteratedFDeriv_comp_le_oneBlock {Φ : E' → G} {U : E → E'} {x : E} {k : ℕ}
    (hk : 0 < k) (hΦ : ContDiffAt ℂ k Φ (U x)) (hU : ContDiffAt ℂ k U x)
    (T : Set E') (hUT : ∀ n (v : Fin n → E), iteratedFDeriv ℂ n U x v ∈ T)
    (ν : Seminorm ℂ E') (μ : Seminorm ℂ G) (c : ℕ → ℝ)
    (hc : ∀ n, 1 ≤ n → n ≤ k → ∀ y : Fin n → E', (∀ i, y i ∈ T) →
      μ (iteratedFDeriv ℂ n Φ (U x) y) ≤ c n * ∏ i, ν (y i)) (v : Fin k → E) :
    μ (iteratedFDeriv ℂ k (Φ ∘ U) x v) ≤
      c 1 * ν (iteratedFDeriv ℂ k U x v) +
      ∑ p ∈ (Finset.univ : Finset (OrderedFinpartition k)).filter (fun p => 2 ≤ p.length),
        c p.length * ∏ b, ν (iteratedFDeriv ℂ (p.partSize b) U x (v ∘ p.emb b)) := by
  classical
  refine (seminorm_iteratedFDeriv_comp_le hk hΦ hU T hUT ν μ c hc v).trans_eq ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (oneBlock k hk))]
  congr 1
  · show c 1 * ∏ _b : Fin 1, ν (iteratedFDeriv ℂ k U x (v ∘ id)) = _
    rw [Fin.prod_univ_one]
    rfl
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
    constructor
    · exact fun h => OrderedFinpartition.two_le_length_of_ne_oneBlock hk p h
    · intro h hp
      subst hp
      simp [oneBlock] at h

end generic

/-! ### The geometric induction on the number of marks -/

section recursion

variable {ι : Type*}

/-- The constant of the geometric induction on the number of marks: it depends only on the
coefficients `c`, the rates `θ < q` and the stage-`0` bounds `B`, not on the stage count `N` or
on the index type of the marks. -/
@[expose] noncomputable def decayConst (c : ℕ → ℝ) (θ q : ℝ) (B : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => max (max (max (B (k+1)) 0)
      ((∑ p ∈ (Finset.univ : Finset (OrderedFinpartition (k+1))).filter
        (fun p => 2 ≤ p.length), c p.length * decayConst c θ q B k ^ p.length) / (q - θ)))
      (decayConst c θ q B k)

theorem decayConst_nonneg (c : ℕ → ℝ) (θ q : ℝ) (B : ℕ → ℝ) (k : ℕ) :
    0 ≤ decayConst c θ q B k := by
  cases k with
  | zero => simp [decayConst]
  | succ k =>
    simp only [decayConst]
    exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))

/-- Geometric decay from the one-block recursion.  Let `u j k a ≥ 0` be indexed by the stage `j`,
the number `k` of marks and the marks `a : Fin k → ι`.  Suppose that for `j < N` the recursion
`u (j+1) k a ≤ c 1 u j k a + ∑_{|p| ≥ 2} c |p| ∏_b u j |b| (a ∘ emb b)` holds with `c 1 ≤ θ < q < 1`,
and that the stage `0` is bounded by `B k` at each number `k` of marks.  Then
`u j s a ≤ decayConst c θ q B k q^j` for `j ≤ N` and `s ≤ k` (strong induction on `k`). -/
theorem geometric_decay_of_recursion (N : ℕ) {q θ : ℝ} {c : ℕ → ℝ} (hq1 : q < 1)
    (hθ0 : 0 ≤ θ) (hθq : θ < q) (hc1 : c 1 ≤ θ) (hc : ∀ n, 0 ≤ c n) (B : ℕ → ℝ)
    (u : ℕ → ∀ k : ℕ, (Fin k → ι) → ℝ) (hu : ∀ j k a, 0 ≤ u j k a)
    (hrec : ∀ k, 0 < k → ∀ j, j < N → ∀ a : Fin k → ι,
      u (j+1) k a ≤ c 1 * u j k a +
        ∑ p ∈ (Finset.univ : Finset (OrderedFinpartition k)).filter (fun p => 2 ≤ p.length),
          c p.length * ∏ b, u j (p.partSize b) (a ∘ p.emb b))
    (hbase : ∀ k, 0 < k → ∀ a : Fin k → ι, u 0 k a ≤ B k) :
    ∀ k, ∀ s, 0 < s → s ≤ k → ∀ a : Fin s → ι, ∀ j ≤ N,
      u j s a ≤ decayConst c θ q B k * q ^ j := by
  classical
  have hq0 : 0 ≤ q := hθ0.trans hθq.le
  intro k
  induction k with
  | zero => exact fun s hs hs0 => absurd hs (by omega)
  | succ k ih =>
    set C' : ℝ := decayConst c θ q B k with hC'
    have hC'0 : 0 ≤ C' := decayConst_nonneg c θ q B k
    have hkpos : 0 < k + 1 := Nat.succ_pos k
    -- the constant of the proper partitions
    set K : ℝ := ∑ p ∈ (Finset.univ : Finset (OrderedFinpartition (k+1))).filter
      (fun p => 2 ≤ p.length), c p.length * C' ^ p.length with hK
    have hK0 : 0 ≤ K := Finset.sum_nonneg fun p _ => mul_nonneg (hc _) (pow_nonneg hC'0 _)
    have hqθ : 0 < q - θ := sub_pos.mpr hθq
    set C : ℝ := max (max (B (k+1)) 0) (K / (q - θ)) with hC
    have hdc : decayConst c θ q B (k+1) = max C C' := rfl
    have hCK : K ≤ C * (q - θ) := by
      have : K / (q - θ) ≤ C := le_max_right _ _
      rwa [div_le_iff₀ hqθ] at this
    have hC0 : 0 ≤ C := (le_max_right (B (k+1)) 0).trans (le_max_left _ _)
    -- the bound at `k + 1` marks
    have hmain : ∀ a : Fin (k+1) → ι, ∀ j ≤ N, u j (k+1) a ≤ C * q ^ j := by
      intro a j
      induction j with
      | zero =>
        intro _
        rw [pow_zero, mul_one]
        exact (hbase (k+1) hkpos a).trans ((le_max_left (B (k+1)) 0).trans (le_max_left _ _))
      | succ j ihj =>
        intro hj
        have hjN : j < N := hj
        have hrj := hrec (k+1) hkpos j hjN a
        have hprod : ∀ p ∈ (Finset.univ : Finset (OrderedFinpartition (k+1))).filter
            (fun p => 2 ≤ p.length),
            c p.length * ∏ b, u j (p.partSize b) (a ∘ p.emb b) ≤
              c p.length * C' ^ p.length * q ^ (2 * j) := by
          intro p hp
          have hp2 : 2 ≤ p.length := (Finset.mem_filter.mp hp).2
          have hbd : ∏ b, u j (p.partSize b) (a ∘ p.emb b) ≤ ∏ b : Fin p.length, (C' * q ^ j) := by
            refine Finset.prod_le_prod₀ (fun b _ => hu _ _ _) fun b _ => ?_
            exact ih _ (p.partSize_pos b)
              (Nat.lt_succ_iff.mp (OrderedFinpartition.partSize_lt_of_two_le_length p hp2 b))
              _ j hjN.le
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul] at hbd
          have hq2 : q ^ (j * p.length) ≤ q ^ (2 * j) := by
            apply pow_le_pow_of_le_one hq0 hq1.le
            nlinarith
          calc c p.length * ∏ b, u j (p.partSize b) (a ∘ p.emb b)
              ≤ c p.length * (C' ^ p.length * q ^ (j * p.length)) :=
                mul_le_mul_of_nonneg_left hbd (hc _)
            _ ≤ c p.length * (C' ^ p.length * q ^ (2 * j)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hq2 (pow_nonneg hC'0 _)) (hc _)
            _ = _ := by ring
        have hsum := Finset.sum_le_sum hprod
        rw [← Finset.sum_mul] at hsum
        have hKq : ∑ p ∈ (Finset.univ : Finset (OrderedFinpartition (k+1))).filter
            (fun p => 2 ≤ p.length), c p.length * ∏ b, u j (p.partSize b) (a ∘ p.emb b) ≤
            K * q ^ (2 * j) := hsum
        have hij := ihj hjN.le
        have h1 : c 1 * u j (k+1) a ≤ θ * (C * q ^ j) :=
          (mul_le_mul_of_nonneg_right hc1 (hu _ _ _)).trans
            (mul_le_mul_of_nonneg_left hij hθ0)
        have hqj1 : q ^ j ≤ 1 := pow_le_one₀ hq0 hq1.le
        calc u (j+1) (k+1) a ≤ θ * (C * q ^ j) + K * q ^ (2 * j) := hrj.trans (add_le_add h1 hKq)
          _ ≤ θ * (C * q ^ j) + K * q ^ j * q ^ j := by
              have : q ^ (2 * j) = q ^ j * q ^ j := by ring
              rw [this]
              exact le_of_eq (by ring)
          _ ≤ θ * (C * q ^ j) + (C * (q - θ)) * q ^ j := by
              have hKj : K * q ^ j ≤ C * (q - θ) :=
                (mul_le_mul_of_nonneg_left hqj1 hK0).trans (by simpa using hCK)
              exact add_le_add_right (mul_le_mul_of_nonneg_right hKj (pow_nonneg hq0 j)) _
          _ = C * q ^ (j + 1) := by ring
    intro s hs hsk a j hj
    rw [hdc]
    rcases Nat.lt_or_ge s (k+1) with hlt | hge
    · exact (ih s hs (Nat.lt_succ_iff.mp hlt) a j hj).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hq0 _))
    · obtain rfl : s = k + 1 := le_antisymm hsk hge
      exact (hmain a j hj).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hq0 _))

end recursion


end TiltedIsing.Impl.RG.Weak51.FiniteWindow
