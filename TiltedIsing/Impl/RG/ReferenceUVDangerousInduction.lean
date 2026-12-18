-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! # Coupling-order induction for the UV dangerous sectors

The scalar bubble and one-source bilinear
on the right of the derivative identities use the preceding truncation.
-/

public section
namespace TiltedIsing.Impl.RG

/-- The norm inequalities of the one-source and scalar derivative identities imply the improved
coupling-order bounds. The scale factor is (2^{-2h}); the free
bubble, scalar four-source and three-source coefficients are bounded
using the constants b, e and a, respectively. -/
theorem referenceUV_dangerous_source_bounds_of_truncated_estimates
    (s γ b e a : ℝ) (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hγ : 0 ≤ γ)
    (hb : 0 ≤ b) (he : 0 ≤ e) (ha : 0 ≤ a)
    (hsmall : 8*γ*(b+γ*e) ≤ 1)
    (Y T R : ℕ → ℝ)
    (hY₀ : Y 0 ≤ b*s) (hR₀ : R 0 = 0)
    (hnY : ∀ r, 0 ≤ Y r)
    (hT : ∀ r, T r ≤ 2 + R r)
    (hY : ∀ r, Y (r+1) ≤ b*s + γ*(e*s + 2*(Y r)^2))
    (hR : ∀ r, R (r+1) ≤ γ*(a*s + 2*T r*Y r)) :
    ∀ r, Y r ≤ (2*(b+γ*e))*s ∧ R r ≤ γ*(2*a+8*(2*(b+γ*e)))*s := by
  let C := 2*(b+γ*e)
  let D := 2*a + 8*C
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hsY : 4*γ*C ≤ 1 := by dsimp [C]; linarith only [hsmall]
  change ∀ r, Y r ≤ C*s ∧ R r ≤ γ*D*s
  intro r
  induction r with
  | zero =>
    refine ⟨hY₀.trans (mul_le_mul_of_nonneg_right ?_ hs), by rw [hR₀]; positivity⟩
    dsimp [C]
    nlinarith only [hb, mul_nonneg hγ he]
  | succ r ih =>
    obtain ⟨hprevY, hprevR⟩ := ih
    have hsY' : 4*γ*(C*s) ≤ 1 := by
      calc
        _ ≤ 4*γ*C := by
          rw [← mul_assoc]
          exact mul_le_of_le_one_right (by positivity) hs₁
        _ ≤ _ := hsY
    have hYsq : (Y r)^2 ≤ (C*s)^2 := pow_le_pow_left₀ (hnY r) hprevY 2
    have hYbudget : γ*(2*(C*s)^2) ≤ (C*s)/2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hsY' (mul_nonneg hC hs)]
    have hnewY : Y (r+1) ≤ C*s := by
      calc
        _ ≤ b*s + γ*(e*s + 2*(Y r)^2) := hY r
        _ ≤ b*s + γ*(e*s + 2*(C*s)^2) := by gcongr
        _ ≤ _ := by
          have hbase : b*s + γ*(e*s) = (C*s)/2 := by dsimp [C]; ring
          linarith only [hYbudget, hbase,
            show γ*(e*s+2*(C*s)^2) = γ*(e*s)+γ*(2*(C*s)^2) by ring]
    have hprod : T r * Y r ≤ (2 + γ*D*s) * (C*s) :=
      mul_le_mul ((hT r).trans (add_le_add le_rfl hprevR)) hprevY
        (hnY r) (by positivity)
    have hRs : 2*γ*C*s ≤ 1/2 := by linarith only [hsY']
    have hRbudget : (2*γ*C*s)*(γ*D*s) ≤ (γ*D*s)/2 := by
      linarith only [mul_le_mul_of_nonneg_right hRs (by positivity : 0 ≤ γ*D*s)]
    have hnewR : R (r+1) ≤ γ*D*s := by
      calc
        _ ≤ γ*(a*s+2*T r*Y r) := hR r
        _ ≤ γ*(a*s+2*((2+γ*D*s)*(C*s))) := by
          rw [mul_assoc (2 : ℝ)]
          exact mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left hprod (by norm_num))) hγ
        _ = (γ*D*s)/2 + (2*γ*C*s)*(γ*D*s) := by dsimp [D]; ring
        _ ≤ _ := by linarith only [hRbudget]
    exact ⟨hnewY, hnewR⟩

/-- Cutoff differences in the coupled source sectors are bounded by
the free bubble difference and weighted scalar-increment memory. -/
theorem referenceUV_dangerous_source_difference_of_truncated_estimates
    (γ u M I a b c d : ℝ) (hγ : 0 ≤ γ) (hu : 0 ≤ u)
    (hI : 0 ≤ I) (hM : 0 ≤ M) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hsY : γ*b ≤ 1/2) (hsT : γ*d ≤ 1/2)
    (Y T : ℕ → ℝ) (hY₀ : Y 0 ≤ u) (hT₀ : T 0 ≤ 0)
    (hY : ∀ r, Y (r+1) ≤ u + γ*(a*M+b*Y r))
    (hT : ∀ r, T (r+1) ≤ γ*(I+c*Y r+d*T r)) :
    ∀ r, Y r ≤ 2*(u+γ*a*M) ∧ T r ≤ 2*γ*(I+2*c*(u+γ*a*M)) := by
  let U := u+γ*a*M
  let V := I+2*c*U
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  change ∀ r, Y r ≤ 2*U ∧ T r ≤ 2*γ*V
  intro r
  induction r with
  | zero =>
    exact ⟨hY₀.trans (by dsimp [U]; nlinarith [mul_nonneg (mul_nonneg hγ ha) hM]),
      hT₀.trans (by positivity)⟩
  | succ r ih =>
    constructor
    · calc
        _ ≤ u + γ*(a*M+b*Y r) := hY r
        _ ≤ u + γ*(a*M+b*(2*U)) := by have := ih.1; gcongr
        _ = U + (γ*b)*(2*U) := by dsimp [U]; ring
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hsY (by positivity : 0 ≤ 2*U)]
    · calc
        _ ≤ γ*(I+c*Y r+d*T r) := hT r
        _ ≤ γ*(I+c*(2*U)+d*(2*γ*V)) := by obtain ⟨_, _⟩ := ih; gcongr
        _ = γ*V + (γ*d)*(2*γ*V) := by dsimp [V]; ring
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hsT (by positivity : 0 ≤ 2*γ*V)]

/-- The three nonnegative-dimension sectors are precisely the
exceptions among even positive fermion degrees. -/
theorem referenceUV_irrelevant_dimension_le_neg_one (f q : ℕ)
    (hf : 2 ≤ f) (heven : Even f)
    (h20 : (f, q) ≠ (2, 0)) (h40 : (f, q) ≠ (4, 0))
    (h21 : (f, q) ≠ (2, 1)) :
    (2 : ℝ) - (f : ℝ)/2 - (q : ℝ) ≤ -1 := by
  obtain ⟨k, hk⟩ := heven
  have hq : 3 ≤ k+q := by
    by_contra! hs
    rcases (show (f, q) = (2, 0) ∨ (f, q) = (4, 0) ∨ (f, q) = (2, 1) by
      simp only [Prod.mk.injEq]
      omega) with h | h | h
    · exact h20 h
    · exact h40 h
    · exact h21 h
  have hkr : (f : ℝ) = (k : ℝ) + (k : ℝ) := by exact_mod_cast hk
  have hqr : (3 : ℝ) ≤ (k : ℝ) + (q : ℝ) := by exact_mod_cast hq
  linarith

/-- The downward UV scale induction, indexed by the
number of shells already integrated. The scalar bound is for each
individual normalized increment of positive source order. -/
theorem referenceUV_uniform_scale_bounds_of_step_estimates
    (N : ℕ) (lam d : ℝ) (hlam : 0 ≤ lam) (hd : 0 ≤ d) (hsmall : 32*lam*d ≤ 1)
    (I D : ℕ → ℝ) (S : ℕ → ℕ → ℝ)
    (hI : ∀ k, 0 ≤ I k) (hD : ∀ k, 0 ≤ D k)
    (hI₀ : I 0 ≤ 32*lam*d^2) (hD₀ : D 0 ≤ d)
    (hirr : ∀ k < N, I (k+1) ≤ (5/8)*I k + 2*lam*(I k+D k)^2)
    (hdang : ∀ k < N, I (k+1) ≤ 32*lam*d^2 → D (k+1) ≤ d)
    (hscalar : ∀ k < N, ∀ q ≥ 1,
      S k q ≤ (1/32)*(I k+D k)+(lam/2)*(I k+D k)^2) :
    (∀ k ≤ N, I k ≤ 32*lam*d^2 ∧ D k ≤ d) ∧
      ∀ k < N, ∀ q ≥ 1, S k q ≤ d := by
  let K := 32*lam*d^2
  have hK : K ≤ d := by
    dsimp [K]
    nlinarith only [mul_le_mul_of_nonneg_right hsmall hd]
  have huniform : ∀ k ≤ N, I k ≤ K ∧ D k ≤ d := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨hI₀, hD₀⟩
    | succ k ih =>
      intro hk
      have hk' := Nat.lt_of_succ_le hk
      obtain ⟨hIk, hDk⟩ := ih hk'.le
      have hsum : I k + D k ≤ 2*d := by linarith only [hIk, hDk, hK]
      have hsq := pow_le_pow_left₀ (add_nonneg (hI k) (hD k)) hsum 2
      have hstep : I (k+1) ≤ K := by
        calc
          _ ≤ (5/8)*I k + 2*lam*(I k+D k)^2 := hirr k hk'
          _ ≤ (5/8)*K + 2*lam*(2*d)^2 := by gcongr
          _ ≤ K := by dsimp [K]; nlinarith only [mul_nonneg hlam (sq_nonneg d)]
      exact ⟨hstep, hdang k hk' hstep⟩
  refine ⟨huniform, ?_⟩
  intro k hk q hq
  obtain ⟨hIk, hDk⟩ := huniform k hk.le
  have hsum : I k + D k ≤ 2*d := by linarith only [hIk, hDk, hK]
  have hsq := pow_le_pow_left₀ (add_nonneg (hI k) (hD k)) hsum 2
  calc
    _ ≤ (1/32)*(I k+D k)+(lam/2)*(I k+D k)^2 := hscalar k hk q hq
    _ ≤ (1/32)*(2*d)+(lam/2)*(2*d)^2 := by gcongr
    _ ≤ d := by nlinarith only [hd, mul_le_mul_of_nonneg_right hsmall hd]

end TiltedIsing.Impl.RG
