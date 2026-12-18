-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionSourceTaylorBounds
public import TiltedIsing.Impl.RG.InfraredCovarianceFourier

import Mathlib.Tactic

/-!
# Gevrey estimates for compactly supported affine corrections

The local correction to a dressed dispersion is a Gevrey cutoff multiplied by an affine jet.
The affine factor is not globally bounded, so the usual Gevrey product closure cannot be applied
directly. Its growth is harmless on the support of the cutoff; this lemma records that estimate
uniformly (§5.4.3 [`sec:physical-matching`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped ContDiff
open scoped Topology
open Filter

private theorem sourceGevrey_nat_succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    calc
      n + 1 + 1 ≤ 2 * (n + 1) := by omega
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) := by rw [pow_succ]; ring

/-- Multiplication by an affine factor preserves Gevrey-two bounds when the first factor vanishes
outside a fixed ball. The estimate uses local boundedness of the affine factor on that support.
The derivative hypotheses on `g` are exactly the affine-function bounds. -/
theorem isGevreyTwo_mul_of_supported_affine_explicit
    {f g : ℝ × ℝ → ℂ} (hfsmooth : ContDiff ℝ ∞ f)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hfbounds : ∀ n q,
      ‖iteratedFDeriv ℝ n f q‖ ≤ A * B ^ n * (Nat.factorial n : ℝ) ^ 2)
    (hg : ContDiff ℝ ∞ g)
    (K R₀ : ℝ) (hK : 0 < K) (hR₀ : 0 ≤ R₀)
    (hg0 : ∀ q, ‖g q‖ ≤ K * (1 + momentumNorm q))
    (hg1 : ∀ q, ‖iteratedFDeriv ℝ 1 g q‖ ≤ K)
    (hg2 : ∀ n, 1 < n → ∀ q, iteratedFDeriv ℝ n g q = 0)
    (hzero : ∀ q, R₀ < momentumNorm q → f q = 0) :
    ContDiff ℝ ∞ (fun q => f q * g q) ∧
      ∀ n q, ‖iteratedFDeriv ℝ n (fun z => f z * g z) q‖ ≤
        (2 * A * max (K * (1 + R₀)) K) *
          (4 * max B 1) ^ n * (Nat.factorial n : ℝ) ^ 2 := by
  let M : ℝ := max B 1
  let K₀ : ℝ := K * (1 + R₀)
  let C : ℝ := 2 * A * max K₀ K
  let S : ℝ := 4 * M
  have hMpos : 0 < M := by dsimp [M]; positivity
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  have hmomentumContinuous : Continuous momentumNorm := by
    unfold momentumNorm
    fun_prop
  have hderivZero : ∀ n q, R₀ < momentumNorm q →
      iteratedFDeriv ℝ n f q = 0 := by
    intro n q hq
    have hevent : f =ᶠ[𝓝 q] fun _ : ℝ × ℝ => (0 : ℂ) := by
      have hopen : {z : ℝ × ℝ | R₀ < momentumNorm z} ∈ 𝓝 q :=
        (isOpen_Ioi.preimage hmomentumContinuous).mem_nhds hq
      filter_upwards [hopen] with z hz
      exact hzero z hz
    have hderiv := (hevent.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds
    simpa using hderiv
  have hLeibniz : ∀ n q,
      ‖iteratedFDeriv ℝ n (fun z => f z * g z) q‖ ≤
        ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f q‖ *
            ‖iteratedFDeriv ℝ (n - i) g q‖ := by
    intro n q
    have hfN : ContDiff ℝ (n : ℕ∞ω) f := hfsmooth.of_le (by simp)
    have hgN : ContDiff ℝ (n : ℕ∞ω) g := hg.of_le (by simp)
    exact norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (f := f) (g := g)
      (N := (n : ℕ∞ω)) hfN hgN q (by simp)
  refine ⟨hfsmooth.mul hg, ?_⟩
  intro n q
  change ‖iteratedFDeriv ℝ n (fun z => f z * g z) q‖ ≤
    C * S ^ n * (Nat.factorial n : ℝ) ^ 2
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f q‖ *
        ‖iteratedFDeriv ℝ (n - i) g q‖ ≤
          max K₀ K * A * (2 * M) ^ n * (Nat.factorial n : ℝ) ^ 2 := by
    intro i hi
    have hin : i ≤ n := by have := Finset.mem_range.mp hi; omega
    have hfi := hfbounds i q
    by_cases hzeroOrder : n - i = 0
    ·
      have hiEq : i = n := by omega
      subst i
      have hnorm0 : ‖iteratedFDeriv ℝ (n - n) g q‖ = ‖g q‖ := by
        rw [Nat.sub_self, norm_iteratedFDeriv_zero]
      have hchoose : (n.choose n : ℝ) = 1 := by simp
      by_cases hq : momentumNorm q ≤ R₀
      · have hfactor : ‖g q‖ ≤ K₀ := by
          calc
            ‖g q‖ ≤ K * (1 + momentumNorm q) := hg0 q
            _ ≤ K * (1 + R₀) := by gcongr
        have hBpow : B ^ n ≤ M ^ n :=
          pow_le_pow_left₀ hB.le (le_max_left B 1) n
        have hMle : M ≤ 2 * M := by nlinarith [le_of_lt hMpos]
        have hMpow : M ^ n ≤ (2 * M) ^ n := pow_le_pow_left₀ hMpos.le hMle n
        calc
          (n.choose n : ℝ) * ‖iteratedFDeriv ℝ n f q‖ *
              ‖iteratedFDeriv ℝ (n - n) g q‖ =
              ‖iteratedFDeriv ℝ n f q‖ * ‖g q‖ := by rw [hchoose, hnorm0]; ring
          _ ≤
              (A * B ^ n * (Nat.factorial n : ℝ) ^ 2) * K₀ :=
            mul_le_mul (hfbounds n q) hfactor (norm_nonneg _) (by positivity)
          _ ≤ A * M ^ n * (Nat.factorial n : ℝ) ^ 2 * max K₀ K := by
              have hmax : K₀ ≤ max K₀ K := le_max_left _ _
              have hAB : A * B ^ n ≤ A * M ^ n :=
                mul_le_mul_of_nonneg_left hBpow hA.le
              calc
                A * B ^ n * (Nat.factorial n : ℝ) ^ 2 * K₀ =
                    (A * B ^ n) * ((Nat.factorial n : ℝ) ^ 2 * K₀) := by ring
                _ ≤ (A * M ^ n) * ((Nat.factorial n : ℝ) ^ 2 * K₀) :=
                  mul_le_mul_of_nonneg_right hAB
                    (mul_nonneg (sq_nonneg _) (le_of_lt hK₀))
                _ = A * M ^ n * (Nat.factorial n : ℝ) ^ 2 * K₀ := by ring
                _ ≤ A * M ^ n * (Nat.factorial n : ℝ) ^ 2 * max K₀ K :=
                  mul_le_mul_of_nonneg_left hmax (by positivity)
          _ ≤ A * (2 * M) ^ n * (Nat.factorial n : ℝ) ^ 2 * max K₀ K := by
              gcongr
          _ = max K₀ K * A * (2 * M) ^ n * (Nat.factorial n : ℝ) ^ 2 := by ring
      · have hq' : R₀ < momentumNorm q := lt_of_not_ge hq
        have hdfzero : iteratedFDeriv ℝ n f q = 0 := hderivZero n q hq'
        simp [hdfzero]
        positivity
    ·
      have hsum : i + (n - i) = n := Nat.add_sub_of_le hin
      by_cases hidx : n - i = 1
      ·
        have hMbound : B ^ i * M ^ (n - i) ≤ M ^ n := by
          have hni : i + 1 = n := by omega
          calc
            B ^ i * M ^ (n - i) = B ^ i * M := by rw [hidx]; norm_num
            _ ≤ M ^ i * M := by
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ hB.le (le_max_left B 1) i) (le_of_lt hMpos)
            _ = M ^ n := by rw [← hni, pow_succ]
        have hfacNat : Nat.factorial i * Nat.factorial (n - i) ≤ Nat.factorial n := by
          have hdiv := Nat.factorial_mul_factorial_dvd_factorial_add i (n - i)
          rw [Nat.add_sub_of_le hin] at hdiv
          exact Nat.le_of_dvd (Nat.factorial_pos n) hdiv
        have hfacReal : (Nat.factorial i : ℝ) * (Nat.factorial (n - i) : ℝ) ≤
            (Nat.factorial n : ℝ) := by exact_mod_cast hfacNat
        have hfacSq : (Nat.factorial i : ℝ) ^ 2 *
            (Nat.factorial (n - i) : ℝ) ^ 2 ≤ (Nat.factorial n : ℝ) ^ 2 := by
          calc
            _ = ((Nat.factorial i : ℝ) * (Nat.factorial (n - i) : ℝ)) ^ 2 := by ring
            _ ≤ _ := pow_le_pow_left₀ (by positivity) hfacReal 2
        have hgderivBound : ‖iteratedFDeriv ℝ (n - i) g q‖ ≤ K := by
          rw [hidx]
          exact hg1 q
        have hprod :
            ‖iteratedFDeriv ℝ i f q‖ * ‖iteratedFDeriv ℝ (n - i) g q‖ ≤
              A * M ^ n * (Nat.factorial n : ℝ) ^ 2 * K := by
          calc
            _ ≤ (A * B ^ i * (Nat.factorial i : ℝ) ^ 2) *
                (K * M ^ (n - i) * (Nat.factorial (n - i) : ℝ) ^ 2) := by
                  have hgBoundWeighted : ‖iteratedFDeriv ℝ (n - i) g q‖ ≤
                      K * M ^ (n - i) * (Nat.factorial (n - i) : ℝ) ^ 2 := by
                    have hMone : 1 ≤ M := le_max_right B 1
                    have hkm : K ≤ K * M := by
                      nlinarith [mul_le_mul_of_nonneg_left hMone (le_of_lt hK)]
                    calc
                      ‖iteratedFDeriv ℝ (n - i) g q‖ ≤ K := hgderivBound
                      _ ≤ K * M := hkm
                      _ = K * M ^ (n - i) * (Nat.factorial (n - i) : ℝ) ^ 2 := by
                        rw [hidx]
                        norm_num
                  exact mul_le_mul (hfbounds i q) hgBoundWeighted
                    (norm_nonneg _) (by positivity)
            _ ≤ A * M ^ n * (Nat.factorial n : ℝ) ^ 2 * K := by
                  have hcoeff : A * B ^ i * (Nat.factorial i : ℝ) ^ 2 *
                      (K * M ^ (n - i) * (Nat.factorial (n - i) : ℝ) ^ 2) =
                      A * K * (B ^ i * M ^ (n - i)) *
                        ((Nat.factorial i : ℝ) ^ 2 * (Nat.factorial (n - i) : ℝ) ^ 2) := by ring
                  rw [hcoeff]
                  calc
                    A * K * (B ^ i * M ^ (n - i)) *
                        ((Nat.factorial i : ℝ) ^ 2 * (Nat.factorial (n - i) : ℝ) ^ 2) ≤
                      A * K * M ^ n * (Nat.factorial n : ℝ) ^ 2 := by
                        exact mul_le_mul (mul_le_mul_of_nonneg_left hMbound (by positivity)) hfacSq
                          (by positivity) (by positivity)
                    _ = A * M ^ n * (Nat.factorial n : ℝ) ^ 2 * K := by ring
        have hchoose : (n.choose i : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.choose_le_two_pow n i
        calc
          (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f q‖ *
              ‖iteratedFDeriv ℝ (n - i) g q‖ =
            (n.choose i : ℝ) *
              (‖iteratedFDeriv ℝ i f q‖ * ‖iteratedFDeriv ℝ (n - i) g q‖) := by ring
          _ ≤ 2 ^ n * (A * M ^ n * (Nat.factorial n : ℝ) ^ 2 * K) :=
            mul_le_mul hchoose hprod (by positivity) (by positivity)
          _ ≤ max K₀ K * A * (2 * M) ^ n * (Nat.factorial n : ℝ) ^ 2 := by
            have hrewrite : 2 ^ n * (A * M ^ n * (Nat.factorial n : ℝ) ^ 2 * K) =
                A * K * (2 * M) ^ n * (Nat.factorial n : ℝ) ^ 2 := by
              calc
                _ = A * K * (2 ^ n * M ^ n) * (Nat.factorial n : ℝ) ^ 2 := by ring
                _ = _ := by rw [← mul_pow]
            rw [hrewrite]
            have hKmax : K ≤ max K₀ K := le_max_right _ _
            have hcoef : A * K ≤ max K₀ K * A := by
              nlinarith [mul_le_mul_of_nonneg_right hKmax hA.le]
            calc
              A * K * (2 * M) ^ n * (Nat.factorial n : ℝ) ^ 2 =
                  (A * K) * ((2 * M) ^ n * (Nat.factorial n : ℝ) ^ 2) := by ring
              _ ≤ (max K₀ K * A) * ((2 * M) ^ n * (Nat.factorial n : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_right hcoef (by positivity)
              _ = _ := by ring
      · have htwo : 1 < n - i := by omega
        have hzeroG : iteratedFDeriv ℝ (n - i) g q = 0 := hg2 (n - i) htwo q
        simp [hzeroG]
        positivity
  have hsum := Finset.sum_le_sum hterm
  have hcount : ((n + 1 : ℕ) : ℝ) ≤ 2 ^ n := by
    exact_mod_cast sourceGevrey_nat_succ_le_two_pow n
  calc
    ‖iteratedFDeriv ℝ n (fun z => f z * g z) q‖ ≤
        ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f q‖ *
            ‖iteratedFDeriv ℝ (n - i) g q‖ := hLeibniz n q
    _ ≤ ((n + 1 : ℕ) : ℝ) *
        (max K₀ K * A * (2 * M) ^ n * (Nat.factorial n : ℝ) ^ 2) := by
      calc
        _ ≤ ∑ i ∈ Finset.range (n + 1),
            (max K₀ K * A * (2 * M) ^ n * (Nat.factorial n : ℝ) ^ 2) := hsum
        _ = _ := by simp
    _ ≤ 2 ^ n * (max K₀ K * A * (2 * M) ^ n * (Nat.factorial n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ ≤ C * S ^ n * (Nat.factorial n : ℝ) ^ 2 := by
      have hfactor : 2 ^ n * (2 * M) ^ n = (4 * M) ^ n := by
        rw [← mul_pow]
        congr 1 <;> ring
      dsimp [C, S]
      calc
        2 ^ n * (max K₀ K * A * (2 * M) ^ n * (Nat.factorial n : ℝ) ^ 2) =
            max K₀ K * A * (2 ^ n * (2 * M) ^ n) * (Nat.factorial n : ℝ) ^ 2 := by ring
        _ = max K₀ K * A * (4 * M) ^ n * (Nat.factorial n : ℝ) ^ 2 := by rw [hfactor]
        _ ≤ 2 * A * max K₀ K * (4 * M) ^ n * (Nat.factorial n : ℝ) ^ 2 := by
          have hwhole : 0 ≤ max K₀ K * A * (4 * M) ^ n *
              (Nat.factorial n : ℝ) ^ 2 := by positivity
          nlinarith [hwhole]

/-- Multiplication by an affine factor preserves Gevrey-two bounds when the first factor vanishes
outside a fixed ball. The estimate uses local boundedness of the affine factor on that support.
The derivative hypotheses on `g` are exactly the affine-function bounds. -/
theorem isGevreyTwo_mul_of_supported_affine
    {f g : ℝ × ℝ → ℂ} (hf : IsGevreyTwo f) (hg : ContDiff ℝ ∞ g)
    (K R₀ : ℝ) (hK : 0 < K) (hR₀ : 0 ≤ R₀)
    (hg0 : ∀ q, ‖g q‖ ≤ K * (1 + momentumNorm q))
    (hg1 : ∀ q, ‖iteratedFDeriv ℝ 1 g q‖ ≤ K)
    (hg2 : ∀ n, 1 < n → ∀ q, iteratedFDeriv ℝ n g q = 0)
    (hzero : ∀ q, R₀ < momentumNorm q → f q = 0) :
    IsGevreyTwo (fun q => f q * g q) := by
  rcases hf with ⟨hfsmooth, ⟨A, B, hA, hB, hfbounds⟩⟩
  have hresult := isGevreyTwo_mul_of_supported_affine_explicit hfsmooth A B hA hB hfbounds
      hg K R₀ hK hR₀ hg0 hg1 hg2 hzero
  have hC : 0 < 2 * A * max (K * (1 + R₀)) K := by positivity
  have hS : 0 < 4 * max B 1 := by positivity
  exact ⟨hresult.1,
    ⟨2 * A * max (K * (1 + R₀)) K, 4 * max B 1, hC, hS,
      by simpa using hresult.2⟩⟩

end TiltedIsing.Impl.RG
