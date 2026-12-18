-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.VectorMeasure.TotalVariation
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TiltedIsing.Impl.RG.ReferenceUVCoefficientLimit
import Mathlib.Tactic

/-! # A common weighted UV limit for all upper dilations -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- A uniform bound on signed cutoff differences gives one fixed-period
limit for all choices of upper cutoff profile. Halving the coupling
radius sums the orderwise errors of the comparison with a fixed profile. -/
theorem nativeUV_weighted_limit_of_signed_cutoffs
    {T X : Type*} [MeasurableSpace X] (t₀ : T) (w : X → ℝ≥0∞) (hw : ∀ x, 1 ≤ w x)
    (W : T → ℕ → ℕ → VectorMeasure X ℂ) (G C θ : ℝ≥0∞)
    (hG : G ≠ 0) (hGt : G ≠ ⊤) (hC : C ≠ ⊤) (hθ : θ < 1)
    (hW : ∀ t t' n n', n ≤ n' →
      (∑' r, G^r * ∫⁻ x, w x ∂(W t' n' r - W t n r).variation) ≤ C*θ^n) :
    ∃ U : ℕ → VectorMeasure X ℂ, ∀ t n,
      (∑' r, (G/2)^r * ∫⁻ x, w x ∂(U r - W t n r).variation) ≤
        (C*(1-θ)⁻¹+C)*(1-G/2*G⁻¹)⁻¹*θ^n := by
  have hdisc : G/2*G⁻¹ = 1/2 := by
    rw [div_eq_mul_inv, mul_right_comm, ENNReal.mul_inv_cancel hG hGt, one_mul, one_div]
  have hhalf : G/2*G⁻¹ < 1 := by
    rw [hdisc]
    norm_num
  have hfinite (r : ℕ) (t t' : T) (n n' : ℕ) (hn : n ≤ n') :
      (∫⁻ x, w x ∂(W t' n' r - W t n r).variation) ≤ C*G⁻¹^r*θ^n := by
    have hr := (ENNReal.le_tsum r).trans (hW t t' n n' hn)
    have H := mul_le_mul' (le_refl ((G^r)⁻¹)) hr
    rw [← mul_assoc, ENNReal.inv_mul_cancel (pow_ne_zero _ hG) (ENNReal.pow_ne_top hGt),
      one_mul, ENNReal.inv_pow] at H
    exact H.trans_eq (by ac_rfl)
  obtain ⟨U,hU⟩ := referenceUV_allDegree_limit_of_cutoff_increments
    (fun _ => X) (fun r n => W t₀ n r) (fun _ => w)
    (fun _ => hw) C (G/2) G⁻¹ θ hC (ENNReal.inv_ne_top.mpr hG) hθ hhalf
    (fun r n => hfinite r t₀ t₀ n (n+1) (Nat.le_succ n))
  refine ⟨U,?_⟩
  intro t n
  let mass (V : VectorMeasure X ℂ) := ∫⁻ x, w x ∂V.variation
  have hsplit (r : ℕ) : mass (U r-W t n r) ≤
      mass (U r-W t₀ n r) + C*G⁻¹^r*θ^n := by
    have he : U r-W t n r = (U r-W t₀ n r)+(W t₀ n r-W t n r) := by abel
    unfold mass
    rw [he]
    refine (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans ?_
    rw [lintegral_add_measure]
    exact add_le_add le_rfl (hfinite r t t₀ n n le_rfl)
  calc
    _ ≤ ∑' r, (G/2)^r * (mass (U r-W t₀ n r) + C*G⁻¹^r*θ^n) :=
      ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl (hsplit r)
    _ = (∑' r, (G/2)^r * mass (U r-W t₀ n r)) +
        (C*θ^n)*(1-G/2*G⁻¹)⁻¹ := by
      simp_rw [mul_add, ENNReal.tsum_add]
      congr 1
      have he (r : ℕ) : (G/2)^r*(C*G⁻¹^r*θ^n) =
          (C*θ^n)*(G/2*G⁻¹)^r := by
        rw [mul_pow]
        ring
      simp_rw [he]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ ≤ _ := (add_le_add (hU n).1 le_rfl).trans_eq (by ring)

end TiltedIsing.Impl.Reference
