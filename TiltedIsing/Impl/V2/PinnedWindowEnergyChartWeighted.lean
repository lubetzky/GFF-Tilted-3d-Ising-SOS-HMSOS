-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.PinnedWindowEnergyChart
import all TiltedIsing.Impl.V2.PinnedWindowEnergyWeighted
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ContDiff BigOperators
open TiltedIsing.Impl.RG

namespace TiltedIsing.V2

local notation "Height" => (ℤ × ℤ → ℤ)

/-- The expected pinned mode energies after a fixed linear chart are summable at every
positive Sobolev order, uniformly in the lattice scale. -/
theorem pinnedWindowEnergy_chart_weighted (μ : ProbabilityMeasure (ℤ × ℤ → ℤ)) (σ : ℝ)
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (B : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hroot : ∀ᵐ f ∂(μ : Measure (ℤ × ℤ → ℤ)), coefficientRgCenteredHeight μ 0 f = 0)
    (hstat : TiltedIsing.Impl.Probability.StationaryLatticeIncrements
      (μ : Measure (ℤ × ℤ → ℤ)) (fun h x => (h x : ℝ)))
    (hvar : CoefficientRgLogHeightVariance μ (σ ^ 2)
      (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) L)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫ u, ψ u = 1)
    {χ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} (hχ : IsWindowCutoff χ) (j : ℕ)
    (t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, ∀ k : ℕ+,
      Summable (fun i ↦
        ∫ h, (testPairing (μ : Measure (ℤ × ℤ → ℤ)) k (fun u ↦ pinnedMode t ψ χ j i (B u)) h) ^ 2
          ∂(μ : Measure (ℤ × ℤ → ℤ))) ∧
      (∑' i, ∫ h, (testPairing (μ : Measure (ℤ × ℤ → ℤ)) k (fun u ↦ pinnedMode t ψ χ j i (B u)) h) ^ 2
          ∂(μ : Measure (ℤ × ℤ → ℤ))) ≤ C := by
  classical
  obtain ⟨_, C, hC⟩ := pinnedWindowEnergy_chart_le μ σ L B hroot hstat hvar hψ hψc hψ1 hχ j
  let a (k : ℕ+) (i : (ℤ × ℤ) × Bool) :=
    ∫ h, (testPairing (μ : Measure (ℤ × ℤ → ℤ)) k (fun u ↦ pinnedMode 0 ψ χ j i (B u)) h) ^ 2
      ∂(μ : Measure (ℤ × ℤ → ℤ))
  let b (k : ℕ+) (i : (ℤ × ℤ) × Bool) :=
    ∫ h, (testPairing (μ : Measure (ℤ × ℤ → ℤ)) k (fun u ↦ pinnedMode t ψ χ j i (B u)) h) ^ 2
      ∂(μ : Measure (ℤ × ℤ → ℤ))
  have ha (k : ℕ+) (i : (ℤ × ℤ) × Bool) : 0 ≤ a k i := integral_nonneg fun _ => sq_nonneg _
  have hb (k : ℕ+) (i : (ℤ × ℤ) × Bool) : 0 ≤ b k i := integral_nonneg fun _ => sq_nonneg _
  have hC₀ : 0 ≤ C := by
    have h := hC 1 0
    change (∑ m ∈ fejerBoxModes 0, ∑ d : Bool, a 1 (m, d)) ≤
      C * (1 + Real.log (((0 : ℕ) : ℝ) + 1)) at h
    simp only [Nat.cast_zero, zero_add, Real.log_one, add_zero, mul_one] at h
    exact (Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun d _ => ha 1 (m, d)).trans h
  let F (n : ℕ) := fejerBoxModes (2 ^ n) ×ˢ (Finset.univ : Finset Bool)
  have hF (n : ℕ) (i : (ℤ × ℤ) × Bool) :
      i ∈ F n ↔ |i.1.1| ≤ ((2 ^ n : ℕ) : ℤ) ∧ |i.1.2| ≤ ((2 ^ n : ℕ) : ℤ) := by
    simp [F, mem_fejerBoxModes_iff]
  have hmono : Monotone F := by
    intro n m hnm i hi
    have hh : ((2 ^ n : ℕ) : ℤ) ≤ ((2 ^ m : ℕ) : ℤ) := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hnm : (2 : ℕ) ^ n ≤ 2 ^ m)
    exact (hF m i).2 ⟨((hF n i).1 hi).1.trans hh, ((hF n i).1 hi).2.trans hh⟩
  have hcover (s : Finset ((ℤ × ℤ) × Bool)) : ∃ n, s ⊆ F n := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, Finset.empty_subset _⟩
    | @insert i s hi ih =>
        obtain ⟨n, hn⟩ := ih
        let m := max i.1.1.natAbs i.1.2.natAbs
        have hm₁ : |i.1.1| ≤ ((2 ^ m : ℕ) : ℤ) := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast (le_max_left _ _).trans m.lt_two_pow_self.le
        have hm₂ : |i.1.2| ≤ ((2 ^ m : ℕ) : ℤ) := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast (le_max_right _ _).trans m.lt_two_pow_self.le
        exact ⟨max n m, Finset.insert_subset_iff.mpr
          ⟨hmono (le_max_right n m) ((hF m i).2 ⟨hm₁, hm₂⟩), hn.trans (hmono (le_max_left n m))⟩⟩
  have haF (k : ℕ+) (n : ℕ) : (∑ i ∈ F n, a k i) ≤ C * ((n : ℝ) + 2) := by
    dsimp only [F]
    rw [Finset.sum_product]
    exact (hC k (2 ^ n)).trans (mul_le_mul_of_nonneg_left (dyadic_log_le n) hC₀)
  let p (m : ℤ × ℤ) := 1 + (m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2
  let q : ℝ := (2 : ℝ) ^ (-t)
  have hq₀ : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos ht)
  have hp (m : ℤ × ℤ) : 1 ≤ p m := by dsimp [p]; nlinarith [sq_nonneg (m.1 : ℝ), sq_nonneg (m.2 : ℝ)]
  have hpair (k : ℕ+) (i : (ℤ × ℤ) × Bool) (h : Height) :
      testPairing (μ : Measure Height) k (fun u ↦ pinnedMode t ψ χ j i (B u)) h =
        modeWeight t i.1 *
          testPairing (μ : Measure Height) k (fun u ↦ pinnedMode 0 ψ χ j i (B u)) h := by
    have he : (fun u ↦ pinnedMode t ψ χ j i (B u)) =
        fun u ↦ modeWeight t i.1 * pinnedMode 0 ψ χ j i (B u) := by
      funext u
      conv_rhs => rw [pinnedMode]
      simp only [pinnedMode, modeWeight, neg_zero, zero_div, Real.rpow_zero, one_mul]
    rw [he]
    unfold testPairing
    simp_rw [integral_const_mul, mul_left_comm _ (modeWeight t i.1), tsum_mul_left]
  have hba (k : ℕ+) (i : (ℤ × ℤ) × Bool) : b k i = p i.1 ^ (-t) * a k i := by
    dsimp only [a, b]
    simp only [hpair k i,
      mul_pow, integral_const_mul, modeWeight_sq, p]
  have hb₀ (k : ℕ+) (i : (ℤ × ℤ) × Bool) : b k i ≤ a k i := by
    rw [hba]
    have h := Real.rpow_le_rpow_of_nonpos zero_lt_one (hp i.1) (neg_nonpos.mpr ht.le)
    rw [Real.one_rpow] at h
    exact (mul_le_mul_of_nonneg_right h (ha k i)).trans_eq (one_mul _)
  have hbShell (n : ℕ) (i : (ℤ × ℤ) × Bool) (hi : i ∉ F n) (k : ℕ+) :
      b k i ≤ q ^ n * a k i := by
    have hbase : (2 : ℝ) ^ n ≤ p i.1 := by
      by_contra! hn
      have hpow : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hcoord (x y : ℝ) (hxy : 1 + x ^ 2 + y ^ 2 < (2 : ℝ) ^ n) :
          |x| ≤ (2 : ℝ) ^ n := by
        by_contra! hx
        have h₁ : 1 ≤ |x| := hpow.trans hx.le
        have h₂ : |x| ≤ x ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (abs_nonneg x), sq_abs x]
        linarith [sq_nonneg y]
      have h1 := hcoord (i.1.1 : ℝ) (i.1.2 : ℝ) hn
      have h2 := hcoord (i.1.2 : ℝ) (i.1.1 : ℝ) (by dsimp [p] at hn; linarith)
      exact hi ((hF n i).2 ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩)
    have h := Real.rpow_le_rpow_of_nonpos (by positivity) hbase (neg_nonpos.mpr ht.le)
    have hq : ((2 : ℝ) ^ n) ^ (-t) = q ^ n := by
      rw [← Real.rpow_natCast_mul (by norm_num : 0 ≤ (2 : ℝ)), mul_comm,
        Real.rpow_mul_natCast (by norm_num : 0 ≤ (2 : ℝ))]
    rw [hba, ← hq]
    exact mul_le_mul_of_nonneg_right h (ha k i)
  let g (n : ℕ) : ℝ := C * ((n : ℝ) + 3) * q ^ n
  have hg₀ (n : ℕ) : 0 ≤ g n := by dsimp [g]; positivity
  have hgs : Summable g := by
    have hq : ‖q‖ < 1 := by simpa only [Real.norm_of_nonneg hq₀] using hq₁
    have h₁ : Summable (fun n : ℕ => (n : ℝ) * q ^ n) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hq
    have h₂ := (summable_geometric_of_lt_one hq₀ hq₁).mul_left (3 : ℝ)
    simpa only [g, add_mul, mul_add, mul_assoc] using (h₁.add h₂).mul_left C
  refine ⟨2 * C + ∑' n, g n, fun k => ?_⟩
  have hpartial (n : ℕ) : (∑ i ∈ F n, b k i) ≤ 2 * C + ∑ r ∈ Finset.range n, g r := by
    induction n with
    | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, add_zero]
        refine (Finset.sum_le_sum fun i _ => hb₀ k i).trans ?_
        simpa [mul_comm] using haF k 0
    | succ n ih =>
        have hsub : F n ⊆ F (n + 1) := hmono (Nat.le_succ n)
        have hs := Finset.sum_sdiff (f := b k) hsub
        have hshell : (∑ i ∈ F (n + 1) \ F n, b k i) ≤ g n := by
          calc
            _ ≤ ∑ i ∈ F (n + 1) \ F n, q ^ n * a k i :=
              Finset.sum_le_sum fun i hi => hbShell n i (Finset.mem_sdiff.1 hi).2 k
            _ = q ^ n * ∑ i ∈ F (n + 1) \ F n, a k i := by rw [Finset.mul_sum]
            _ ≤ q ^ n * ∑ i ∈ F (n + 1), a k i := mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun i _ _ => ha k i)
              (pow_nonneg hq₀ _)
            _ ≤ g n := by
              have h := mul_le_mul_of_nonneg_left (haF k (n + 1)) (pow_nonneg hq₀ n)
              have hn : ((n + 1 : ℕ) : ℝ) + 2 = (n : ℝ) + 3 := by push_cast; ring
              rw [hn] at h
              exact h.trans_eq (mul_comm _ _)
        rw [Finset.sum_range_succ, ← hs]
        linarith
  have hfin (s : Finset ((ℤ × ℤ) × Bool)) : (∑ i ∈ s, b k i) ≤ 2 * C + ∑' n, g n := by
    obtain ⟨n, hn⟩ := hcover s
    exact (Finset.sum_le_sum_of_subset_of_nonneg hn (fun i _ _ => hb k i)).trans
      ((hpartial n).trans (add_le_add (le_refl _) (hgs.sum_le_tsum _ fun i _ => hg₀ i)))
  exact ⟨summable_of_sum_le (hb k) hfin, Real.tsum_le_of_sum_le (hb k) hfin⟩

end TiltedIsing.V2
