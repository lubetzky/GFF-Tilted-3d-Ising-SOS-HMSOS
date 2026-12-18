-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledPretrim
public import TiltedIsing.Impl.Reference.LabelledNonlinearDifferenceSum
public import TiltedIsing.Impl.Reference.SelectedOrdinaryNonlinearBudget
import Mathlib.Tactic

/-! # Summation of labelled shell outputs in pretrim units -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The labelled analogue of the unlabelled nonlinear summation: the
word-tuple envelope supplies the analytic estimate, while field division
and the sum over shell orders preserve the incoming spatial radius.
The coefficient carrier can also have a single source slot. -/
theorem nativeJetNonlinear_pretrim_le_of_envelope
    {I : Type*} (e : I → ℝ≥0∞) (θ : ℝ≥0∞)
    (hsmall : θ * (∑' i, e i) ≤ (2 : ℝ≥0∞)⁻¹)
    (T κ ρ r : ℝ) [Fact (0 < r*T)] (hρ : 0 ≤ ρ) (hr : 0 < r) (d : ℂ)
    {K : (n : ℕ) → (Fin (n+2) → I) → Type*} [∀ n p, Fintype (K n p)]
    {m : ℕ} (f : ∀ n p, K n p → ℕ) (hf : ∀ n p k, Even (f n p k))
    (dirs : ∀ n p k, Fin (f n p k) → List (Fin 2))
    (U : ∀ n p k, VectorMeasure ((Fin (f n p k) ⊕ Fin m) → ℝ × ℝ) ℂ) :
    let E n p k := ENNReal.ofReal ((ρ * Real.sqrt (‖d‖/2))^(f n p k) *
      (Real.sqrt r)^(f n p k) * r^(ordinaryJetOrder (dirs n p k)+m)) *
      ∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (fun i => r • x i) ∂(U n p k).variation
    (∀ n p, (∑ k, E n p k) ≤ ENNReal.ofReal (r^2) * θ^(n+1) * ∏ i, e (p i)) →
    (∑' n, ∑' p, ∑ k, nativeJetMass T κ ρ (r/2) r (dirs n p k)
      (d^(f n p k/2) • U n p k)) ≤ 8 * θ * (∑' i, e i)^2 := by
  intro E hE
  refine le_trans ?_ (selectedOrdinary_nonlinearEnvelope_afterFieldDivision_le e θ hsmall r hr E hE)
  refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun p => Finset.sum_le_sum fun k _ => ?_
  rw [nativeJetMass_pretrim_fieldDivision (hf n p k) T κ ρ r hρ hr d]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (le_rfl (a := E n p k))
  exact mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))

/-- Selected tree lines, residual pairs, and the remaining field
derivatives restore exactly the incoming shell powers. The factor
`r^2` is the unnormalized area of the connected coefficient. -/
theorem labelledConnected_engineering_eq
    {n q t kRet kCon : ℕ} (f k : Fin (n+1) → ℕ)
    (hf : ∑ i, f i = t+2*q) (hk : ∑ i, k i = kRet+kCon)
    (hn : n ≤ q) (r : ℝ) (hr : 0 < r) :
    (Real.sqrt r)^t * r^kRet * (r^(q-n)/r^n * r^kCon) =
      r^2 * ∏ i, (Real.sqrt r)^(f i) * r^(k i) / r^2 := by
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hf, hk]
  rw [pow_add (Real.sqrt r), pow_mul (Real.sqrt r), Real.sq_sqrt hr.le, pow_add r, ← pow_mul]
  have hq : r^(q-n)*r^n = r^q := by rw [← pow_add, Nat.sub_add_cancel hn]
  have hden : r^(2*(n+1)) = r^n * r^n * r^2 := by
    rw [show 2*(n+1) = n+n+2 by omega, pow_add, pow_add r n n]
  rw [hden, ← hq]
  have hnz : r^n ≠ 0 := pow_ne_zero _ hr.ne'
  have h₂ : r^2 ≠ 0 := pow_ne_zero _ hr.ne'
  field_simp [hnz, h₂]
  <;> ring

end TiltedIsing.Impl.Reference.Packet7R1
