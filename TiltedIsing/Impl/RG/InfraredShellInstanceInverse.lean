-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredShellInstanceGlue
public import TiltedIsing.Impl.RG.InfraredCovarianceJetMajorant
import Mathlib.Tactic

/-! # Scalar Gevrey inversion for the radial cutoff

This is a quantitative derivative estimate for actual reciprocal functions,
using the differentiated identity `f * (1/f) = 1`. It supplies the
normalizing denominator of the smooth transition in §5.4.1 [`sec:infrared-scales`].
-/

public section
open scoped ContDiff BigOperators
namespace TiltedIsing.Impl.RG

/-- Scalar reciprocal derivatives satisfy the nonzero-order Leibniz recurrence. -/
theorem shellScalar_inverse_derivative_recursion (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (hne : ∀ x, f x ≠ 0) (x : ℝ) (n : ℕ) (hn : 0 < n) :
    f x * iteratedDeriv n (fun y => (f y)⁻¹) x =
      -(∑ i ∈ Finset.range (n+1), if i=0 then 0 else
        (n.choose i : ℝ) * iteratedDeriv i f x *
          iteratedDeriv (n-i) (fun y => (f y)⁻¹) x) := by
  have hi : ContDiff ℝ ∞ (fun y => (f y)⁻¹) := hf.inv hne
  have he : f * (fun y => (f y)⁻¹) = (fun _ => (1 : ℝ)) := by
    funext y
    exact mul_inv_cancel₀ (hne y)
  have hl := iteratedDeriv_mul (hf.contDiffAt.of_le (by simp : (n : ℕ∞ω) ≤ ∞))
    (hi.contDiffAt.of_le (by simp : (n : ℕ∞ω) ≤ ∞)) (x := x)
  rw [he] at hl
  have hz : iteratedDeriv n (fun _ : ℝ => (1 : ℝ)) x = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [iteratedDeriv_const]
    simp
  rw [hz, ← Finset.add_sum_erase (Finset.range (n+1)) _ (Finset.mem_range.mpr (show 0 < n+1 by omega))] at hl
  have hs : (∑ i ∈ Finset.range (n+1), if i=0 then (0 : ℝ) else
        (n.choose i : ℝ) * iteratedDeriv i f x * iteratedDeriv (n-i) (fun y => (f y)⁻¹) x) =
      ∑ i ∈ (Finset.range (n+1)).erase 0,
        (n.choose i : ℝ) * iteratedDeriv i f x * iteratedDeriv (n-i) (fun y => (f y)⁻¹) x := by
    rw [← Finset.add_sum_erase (Finset.range (n+1)) _ (Finset.mem_range.mpr (show 0 < n+1 by omega))]
    simp only [ite_true, zero_add]
    apply Finset.sum_congr rfl
    intro i hi
    rw [if_neg (Finset.mem_erase.mp hi).1]
  rw [hs]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero] at hl
  linarith

/-- Global scalar Gevrey-2 bounds are preserved by reciprocation when
the function is bounded away from zero. -/
theorem shellScalar_inverse_gevrey_bound (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (δ A B : ℝ) (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B)
    (hlower : ∀ x, δ ≤ ‖f x‖)
    (hjet : ∀ n x, ‖iteratedDeriv n f x‖ ≤ A*B^n*(n.factorial : ℝ)^2) :
    ∀ n x, ‖iteratedDeriv n (fun y => (f y)⁻¹) x‖ ≤
      δ⁻¹ * (4*B*(1+δ⁻¹*A))^n * (n.factorial : ℝ)^2 := by
  have hne (x : ℝ) : f x ≠ 0 := norm_pos_iff.mp (hδ.trans_le (hlower x))
  intro n x
  let u : ℕ → ℕ → ℝ := fun a b => if b=0 then ‖iteratedDeriv a (fun y => (f y)⁻¹) x‖ else 0
  have hh := infraredJet_reciprocal_bound_of_recursion u A B δ⁻¹ δ⁻¹
    (4*B*(1+δ⁻¹*A)) hA.le hB.le (by positivity) (by positivity) (by positivity)
    (by nlinarith [mul_pos hA (inv_pos.mpr hδ)]) (by nlinarith)
  have hbase : u 0 0 ≤ δ⁻¹ := by
    simp only [u, ite_true, iteratedDeriv_zero, norm_inv]
    exact inv_anti₀ hδ (hlower x)
  have hrec : ∀ a b, 0 < a+b → u a b ≤ δ⁻¹*A*
      ∑ i ∈ Finset.range (a+1), ∑ j ∈ Finset.range (b+1), if i+j=0 then 0 else
        (a.choose i : ℝ)*(b.choose j : ℝ)*B^(i+j)*((i+j).factorial : ℝ)^2*u (a-i) (b-j) := by
    intro a b hab
    by_cases hb : b=0
    · subst b
      simp only [Finset.sum_range_one, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one,
        mul_one, Nat.sub_zero, u, ite_true] at *
      have ha : 0 < a := by omega
      let S : ℝ := ∑ i ∈ Finset.range (a+1), if i=0 then 0 else
        (a.choose i : ℝ)*iteratedDeriv i f x*iteratedDeriv (a-i) (fun y => (f y)⁻¹) x
      have he : iteratedDeriv a (fun y => (f y)⁻¹) x = (f x)⁻¹ * (-S) := by
        rw [← shellScalar_inverse_derivative_recursion f hf hne x a ha]
        exact (inv_mul_cancel_left₀ (hne x) _).symm
      rw [he, norm_mul, norm_neg]
      have hi : ‖(f x)⁻¹‖ ≤ δ⁻¹ := by rw [norm_inv]; exact inv_anti₀ hδ (hlower x)
      calc
        _ ≤ δ⁻¹ * ‖S‖ := mul_le_mul_of_nonneg_right hi (norm_nonneg _)
        _ ≤ δ⁻¹ * (A * ∑ i ∈ Finset.range (a+1), if i=0 then 0 else
            (a.choose i : ℝ)*B^i*(i.factorial : ℝ)^2*
              ‖iteratedDeriv (a-i) (fun y => (f y)⁻¹) x‖) := by
          gcongr
          apply (norm_sum_le _ _).trans
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro i hi
          split_ifs with hi0
          · simp
          · simp only [norm_mul, Real.norm_natCast]
            calc
              _ ≤ (a.choose i : ℝ)*(A*B^i*(i.factorial : ℝ)^2)*
                  ‖iteratedDeriv (a-i) (fun y => (f y)⁻¹) x‖ := by gcongr; exact hjet i x
              _ = _ := by ring
        _ = _ := by
          rw [mul_assoc]
          congr 1
          congr 1
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_range_one]
          simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero, ite_true]

    · simp only [u, if_neg hb]
      positivity
  simpa [u] using hh hbase hrec n 0

end TiltedIsing.Impl.RG
