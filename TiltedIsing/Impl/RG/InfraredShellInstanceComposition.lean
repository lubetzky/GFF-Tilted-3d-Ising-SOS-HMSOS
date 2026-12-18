-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredShellInstanceGlue
public import TiltedIsing.Impl.RG.DefsAnalytic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic

/-! # Quadratic composition estimates for the infrared cutoff

A quadratic inner function contributes only two terms to the differentiated
chain rule. This avoids the factorial loss of a general smooth-composition
estimate when constructing the Gevrey-2 cutoff in §5.4.1 [`sec:infrared-scales`].
-/

public section
open scoped ContDiff BigOperators
namespace TiltedIsing.Impl.RG

/-- Higher derivatives of a continuous linear map vanish from order two on. -/
theorem shellGlue_linear_high_derivative {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (q : E) (n : ℕ) (hn : 2 ≤ n) :
    ‖iteratedFDeriv ℝ n L q‖ = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2 + k = (k+1)+1 by omega, ← norm_iteratedFDeriv_fderiv]
  rw [show fderiv ℝ (⇑L) = (fun _ => L) by funext y; exact L.fderiv]
  simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]

/-- Differentiating a scalar function times a linear map leaves only the
last two terms of Leibniz's sum. -/
theorem shellGlue_smul_linear_derivative_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (L : E →L[ℝ] F) (q : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => f y • L y) q‖ ≤
      ‖iteratedFDeriv ℝ n f q‖ * ‖L q‖ +
        (n : ℝ) * ‖iteratedFDeriv ℝ (n-1) f q‖ * ‖L‖ := by
  have hb := norm_iteratedFDeriv_smul_le hf L.contDiff q (n := n) (by simp)
  cases n with
  | zero => simpa using hb
  | succ n =>
    apply hb.trans_eq
    rw [Finset.sum_range_succ]
    have he : (∑ i ∈ Finset.range (n+1), ((n+1).choose i : ℝ) *
        ‖iteratedFDeriv ℝ i f q‖ * ‖iteratedFDeriv ℝ (n+1-i) L q‖) =
        ((n+1 : ℕ) : ℝ) * ‖iteratedFDeriv ℝ n f q‖ * ‖L‖ := by
      rw [Finset.sum_eq_single n]
      · rw [show n+1-n=1 by omega, norm_iteratedFDeriv_one, L.fderiv]
        simp
      · intro i hi hne
        have hi' : i < n := by have := Finset.mem_range.mp hi; omega
        rw [shellGlue_linear_high_derivative L q _ (by omega)]
        simp
      · simp
    rw [he]
    rw [show n+1-1=n by omega, show n+1-(n+1)=0 by omega, norm_iteratedFDeriv_zero]
    simp only [Nat.choose_self, Nat.cast_one, one_mul]
    ring

/-- The scalar flat jets are smooth on the whole real line. -/
theorem shellGlue_iteratedDeriv_contDiff (m : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv m expNegInvGlue) := by
  rw [iteratedDeriv_eq_iterate]
  exact (expNegInvGlue.contDiff : ContDiff ℝ ∞ expNegInvGlue).iterate_deriv m

/-- The chain-rule differential of each scalar flat jet composed with a
quadratic function. -/
theorem shellGlue_quadratic_jet_fderiv (h : (ℝ × ℝ) → ℝ)
    (hh : ContDiff ℝ ∞ h) (L : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ))
    (hd : ∀ q, fderiv ℝ h q = L q) (m : ℕ) :
    fderiv ℝ (fun q => iteratedDeriv m expNegInvGlue (h q)) =
      (fun q => iteratedDeriv (m+1) expNegInvGlue (h q) • L q) := by
  funext q
  have hf := (shellGlue_iteratedDeriv_contDiff m).differentiable (by simp)
  have hs := (hf (h q)).hasDerivAt
  rw [← iteratedDeriv_succ] at hs
  have hc := hs.comp_hasFDerivAt q ((hh.differentiable (by simp) q).hasFDerivAt)
  simpa only [Function.comp_def, hd] using hc.fderiv

/-- Composing the flat exponential with a quadratic function preserves
factorial-square bounds on the radius-two product-norm ball. -/
theorem shellGlue_quadratic_iteratedFDeriv_bound (h : (ℝ × ℝ) → ℝ)
    (hh : ContDiff ℝ ∞ h) (L : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ))
    (hd : ∀ q, fderiv ℝ h q = L q) (q : ℝ × ℝ) (hq : ‖q‖ ≤ 2)
    (n m : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => iteratedDeriv m expNegInvGlue (h y)) q‖ ≤
      9^m * (9*(3*‖L‖+1))^n * ((n+m).factorial : ℝ)^2 := by
  let R : ℝ := 9*(3*‖L‖+1)
  have hR : 1 ≤ R := by dsimp [R]; nlinarith [norm_nonneg L]
  have hRq : ‖L q‖ ≤ 2*‖L‖ := (L.le_opNorm q).trans
    (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hq (norm_nonneg L))
  change _ ≤ 9^m * R^n * _
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    cases n with
    | zero => simpa [norm_iteratedFDeriv_zero] using shellGlue_iteratedDeriv_gevrey_bound (h q) m
    | succ n =>
      have hsm (j : ℕ) : ContDiff ℝ ∞ (fun y => iteratedDeriv j expNegInvGlue (h y)) :=
        (shellGlue_iteratedDeriv_contDiff j).comp hh
      rw [← norm_iteratedFDeriv_fderiv,
        shellGlue_quadratic_jet_fderiv h hh L hd m]
      apply (shellGlue_smul_linear_derivative_le _ (hsm (m+1)) L q n).trans
      have ha := ih n (by omega) (m+1)
      have hat : ‖iteratedFDeriv ℝ n (fun y => iteratedDeriv (m+1) expNegInvGlue (h y)) q‖ * ‖L q‖ ≤
          9^m * R^n * ((n+1+m).factorial : ℝ)^2 * (18*‖L‖) := by
        calc
          _ ≤ (9^(m+1)*R^n*((n+(m+1)).factorial : ℝ)^2) * (2*‖L‖) :=
            mul_le_mul ha hRq (norm_nonneg _) (by positivity)
          _ = _ := by rw [show n+(m+1)=n+1+m by omega, pow_succ]; ring
      have hbt : (n : ℝ) *
          ‖iteratedFDeriv ℝ (n-1) (fun y => iteratedDeriv (m+1) expNegInvGlue (h y)) q‖ * ‖L‖ ≤
          9^m * R^n * ((n+1+m).factorial : ℝ)^2 * (9*‖L‖) := by
        cases n with
        | zero => simp; positivity
        | succ k =>
          have hb := ih k (by omega) (m+1)
          have hp : R^k ≤ R^(k+1) := pow_le_pow_right₀ hR (by omega)
          have hf : ((k+1 : ℕ) : ℝ) * ((k+(m+1)).factorial : ℝ)^2 ≤
              (((k+1)+1+m).factorial : ℝ)^2 := by
            have hind : (k+1)+1+m = (k+m+1)+1 := by omega
            rw [hind, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            have hnum : ((k+1 : ℕ) : ℝ) ≤ ((k+m+1 : ℕ) : ℝ)+1 := by
              exact_mod_cast (show k+1 ≤ k+m+1+1 by omega)
            have hsq : ((k+1 : ℕ) : ℝ) ≤ (((k+m+1 : ℕ) : ℝ)+1)^2 := by
              have ht : (1 : ℝ) ≤ ((k+m+1 : ℕ) : ℝ)+1 := by have := Nat.cast_nonneg (α := ℝ) (k+m+1); linarith
              nlinarith
            rw [show k+(m+1)=k+m+1 by omega]
            calc
              _ ≤ ((((k+m+1 : ℕ) : ℝ)+1)^2) * ((k+m+1).factorial : ℝ)^2 :=
                by simpa only [Nat.cast_add, Nat.cast_one] using
                  mul_le_mul_of_nonneg_right hsq (sq_nonneg (((k+m+1).factorial : ℝ)))
              _ = _ := by push_cast; ring
          simp only [Nat.succ_sub_one]
          calc
            _ ≤ ((k+1 : ℕ) : ℝ) * (9^(m+1)*R^k*((k+(m+1)).factorial : ℝ)^2) * ‖L‖ := by gcongr
            _ ≤ ((k+1 : ℕ) : ℝ) * (9^(m+1)*R^(k+1)*((k+(m+1)).factorial : ℝ)^2) * ‖L‖ := by gcongr
            _ = (9^m*R^(k+1)*(9*‖L‖)) *
                (((k+1 : ℕ) : ℝ)*((k+(m+1)).factorial : ℝ)^2) := by rw [pow_succ]; ring
            _ ≤ (9^m*R^(k+1)*(9*‖L‖)) * (((k+1)+1+m).factorial : ℝ)^2 := by gcongr
            _ = _ := by ring
      have := add_le_add hat hbt
      calc
        _ ≤ _ := this
        _ ≤ 9^m * R^(n+1) * ((n+1+m).factorial : ℝ)^2 := by
          have hcoeff : 18*‖L‖ + 9*‖L‖ ≤ R := by dsimp [R]; linarith
          calc
            _ = (9^m * R^n * ((n+1+m).factorial : ℝ)^2) * (18*‖L‖+9*‖L‖) := by ring
            _ ≤ (9^m * R^n * ((n+1+m).factorial : ℝ)^2) * R :=
              mul_le_mul_of_nonneg_left hcoeff (by positivity)
            _ = _ := by rw [pow_succ R n]; ring

/-- The chain-rule differential of each scalar flat jet composed with a
quadratic function. -/
theorem shellScalar_quadratic_jet_fderiv (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (h : (ℝ × ℝ) → ℝ)
    (hh : ContDiff ℝ ∞ h) (L : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ))
    (hd : ∀ q, fderiv ℝ h q = L q) (m : ℕ) :
    fderiv ℝ (fun q => iteratedDeriv m f (h q)) =
      (fun q => iteratedDeriv (m+1) f (h q) • L q) := by
  funext q
  have hf := (by rw [iteratedDeriv_eq_iterate]; exact hf.iterate_deriv m : ContDiff ℝ ∞ (iteratedDeriv m f)).differentiable (by simp)
  have hs := (hf (h q)).hasDerivAt
  rw [← iteratedDeriv_succ] at hs
  have hc := hs.comp_hasFDerivAt q ((hh.differentiable (by simp) q).hasFDerivAt)
  simpa only [Function.comp_def, hd] using hc.fderiv

/-- Composing the flat exponential with a quadratic function preserves
factorial-square bounds on the radius-two product-norm ball. -/
theorem shellScalar_quadratic_iteratedFDeriv_bound (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (A B : ℝ) (hA : 0 < A) (hB : 1 ≤ B)
    (hjet : ∀ m t, ‖iteratedDeriv m f t‖ ≤ A*B^m*(m.factorial : ℝ)^2)
    (h : (ℝ × ℝ) → ℝ)
    (hh : ContDiff ℝ ∞ h) (L : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ))
    (hd : ∀ q, fderiv ℝ h q = L q) (q : ℝ × ℝ) (hq : ‖q‖ ≤ 2)
    (n m : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => iteratedDeriv m f (h y)) q‖ ≤
      A*B^m * (B*(3*‖L‖+1))^n * ((n+m).factorial : ℝ)^2 := by
  have hBp : 0 < B := lt_of_lt_of_le zero_lt_one hB
  let R : ℝ := B*(3*‖L‖+1)
  have hR : 1 ≤ R := by dsimp [R]; nlinarith [norm_nonneg L]
  have hRq : ‖L q‖ ≤ 2*‖L‖ := (L.le_opNorm q).trans
    (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hq (norm_nonneg L))
  change _ ≤ A*B^m * R^n * _
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    cases n with
    | zero => simpa [norm_iteratedFDeriv_zero] using hjet m (h q)
    | succ n =>
      have hsm (j : ℕ) : ContDiff ℝ ∞ (fun y => iteratedDeriv j f (h y)) :=
        (by rw [iteratedDeriv_eq_iterate]; exact hf.iterate_deriv j : ContDiff ℝ ∞ (iteratedDeriv j f)).comp hh
      rw [← norm_iteratedFDeriv_fderiv,
        shellScalar_quadratic_jet_fderiv f hf h hh L hd m]
      apply (shellGlue_smul_linear_derivative_le _ (hsm (m+1)) L q n).trans
      have ha := ih n (by omega) (m+1)
      have hat : ‖iteratedFDeriv ℝ n (fun y => iteratedDeriv (m+1) f (h y)) q‖ * ‖L q‖ ≤
          A*B^m * R^n * ((n+1+m).factorial : ℝ)^2 * (2*B*‖L‖) := by
        calc
          _ ≤ (A*B^(m+1)*R^n*((n+(m+1)).factorial : ℝ)^2) * (2*‖L‖) :=
            mul_le_mul ha hRq (norm_nonneg _) (by positivity)
          _ = _ := by rw [show n+(m+1)=n+1+m by omega, pow_succ]; ring
      have hbt : (n : ℝ) *
          ‖iteratedFDeriv ℝ (n-1) (fun y => iteratedDeriv (m+1) f (h y)) q‖ * ‖L‖ ≤
          A*B^m * R^n * ((n+1+m).factorial : ℝ)^2 * (B*‖L‖) := by
        cases n with
        | zero => simp; positivity
        | succ k =>
          have hb := ih k (by omega) (m+1)
          have hp : R^k ≤ R^(k+1) := pow_le_pow_right₀ hR (by omega)
          have hf : ((k+1 : ℕ) : ℝ) * ((k+(m+1)).factorial : ℝ)^2 ≤
              (((k+1)+1+m).factorial : ℝ)^2 := by
            have hind : (k+1)+1+m = (k+m+1)+1 := by omega
            rw [hind, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            have hnum : ((k+1 : ℕ) : ℝ) ≤ ((k+m+1 : ℕ) : ℝ)+1 := by
              exact_mod_cast (show k+1 ≤ k+m+1+1 by omega)
            have hsq : ((k+1 : ℕ) : ℝ) ≤ (((k+m+1 : ℕ) : ℝ)+1)^2 := by
              have ht : (1 : ℝ) ≤ ((k+m+1 : ℕ) : ℝ)+1 := by have := Nat.cast_nonneg (α := ℝ) (k+m+1); linarith
              nlinarith
            rw [show k+(m+1)=k+m+1 by omega]
            calc
              _ ≤ ((((k+m+1 : ℕ) : ℝ)+1)^2) * ((k+m+1).factorial : ℝ)^2 :=
                by simpa only [Nat.cast_add, Nat.cast_one] using
                  mul_le_mul_of_nonneg_right hsq (sq_nonneg (((k+m+1).factorial : ℝ)))
              _ = _ := by push_cast; ring
          simp only [Nat.succ_sub_one]
          calc
            _ ≤ ((k+1 : ℕ) : ℝ) * (A*B^(m+1)*R^k*((k+(m+1)).factorial : ℝ)^2) * ‖L‖ := by gcongr
            _ ≤ ((k+1 : ℕ) : ℝ) * (A*B^(m+1)*R^(k+1)*((k+(m+1)).factorial : ℝ)^2) * ‖L‖ := by gcongr
            _ = (A*B^m*R^(k+1)*(B*‖L‖)) *
                (((k+1 : ℕ) : ℝ)*((k+(m+1)).factorial : ℝ)^2) := by rw [pow_succ]; ring
            _ ≤ (A*B^m*R^(k+1)*(B*‖L‖)) * (((k+1)+1+m).factorial : ℝ)^2 := by gcongr
            _ = _ := by ring
      have := add_le_add hat hbt
      calc
        _ ≤ _ := this
        _ ≤ A*B^m * R^(n+1) * ((n+1+m).factorial : ℝ)^2 := by
          have hcoeff : 2*B*‖L‖ + B*‖L‖ ≤ R := by dsimp [R]; nlinarith [norm_nonneg L]
          calc
            _ = (A*B^m * R^n * ((n+1+m).factorial : ℝ)^2) * (2*B*‖L‖+B*‖L‖) := by ring
            _ ≤ (A*B^m * R^n * ((n+1+m).factorial : ℝ)^2) * R :=
              mul_le_mul_of_nonneg_left hcoeff (by positivity)
            _ = _ := by rw [pow_succ R n]; ring

end TiltedIsing.Impl.RG
