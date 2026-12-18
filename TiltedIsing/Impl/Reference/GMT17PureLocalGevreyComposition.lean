-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic

/-! # Gevrey composition with analytic derivative bounds

The estimate is local on open sets. It is used to transfer the scalar cutoff
bounds to the radial momentum chart required.
-/

public section

open scoped ContDiff BigOperators
open Set

namespace TiltedIsing.Impl.Reference

private theorem factorial_composition_bound (i n m : ℕ) (hi : i ≤ n) :
    (n.choose i : ℝ) * ((i + (m + 1)).factorial : ℝ)^2 *
      ((n - i + 1).factorial : ℝ) ≤
      (n - i + 1 : ℕ) * ((n + 1 + m).factorial : ℝ)^2 := by
  have he : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hfac (k : ℕ) : ((i + k).factorial : ℝ) / (i.factorial : ℝ) ≤
      ((n + k).factorial : ℝ) / (n.factorial : ℝ) := by
    induction k with
    | zero => simp [ne_of_gt (show (0 : ℝ) < (i.factorial : ℝ) by positivity),
        ne_of_gt (show (0 : ℝ) < (n.factorial : ℝ) by positivity)]
    | succ k ih =>
      rw [Nat.add_succ, Nat.add_succ, Nat.factorial_succ, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_mul, mul_div_assoc, mul_div_assoc]
      gcongr
  have h₁ : (n.factorial : ℝ) * ((i + (m + 1)).factorial : ℝ) ≤
      (i.factorial : ℝ) * ((n + 1 + m).factorial : ℝ) := by
    have h := hfac (m + 1)
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
    rw [show n + 1 + m = n + (m + 1) by omega, mul_comm (i.factorial : ℝ)]
    simpa only [mul_comm (n.factorial : ℝ) _] using h
  have h₂ : ((i + (m + 1)).factorial : ℝ) ≤ ((n + 1 + m).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (show i + (m + 1) ≤ n + 1 + m by omega)
  rw [Nat.factorial_succ, Nat.cast_mul]
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < (i.factorial : ℝ) by positivity)
  calc
    _ = (n - i + 1 : ℕ) * ((n.factorial : ℝ) * ((i + (m + 1)).factorial : ℝ)) *
        ((i + (m + 1)).factorial : ℝ) := by rw [← he]; ring
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left h₃ (show (0 : ℝ) ≤ (n - i + 1 : ℕ) by positivity)
        using 1 <;> ring

private theorem composition_geometric_sum (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (n - i + 1 : ℕ) * ((1 / 4 : ℝ) ^ (n - i))) ≤ 2 := by
  rw [show (∑ i ∈ Finset.range (n + 1), (n - i + 1 : ℕ) * ((1 / 4 : ℝ) ^ (n - i))) =
      ∑ i ∈ Finset.range (n + 1), (i + 1 : ℕ) * ((1 / 4 : ℝ) ^ i) by
    simpa only [Nat.add_sub_cancel] using
      Finset.sum_range_reflect (fun i => (i + 1 : ℕ) * ((1 / 4 : ℝ) ^ i)) (n + 1)]
  calc
    (∑ i ∈ Finset.range (n + 1), (i + 1 : ℕ) * ((1 / 4 : ℝ) ^ i)) ≤
        ∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ)^i := by
      apply Finset.sum_le_sum
      intro i hi
      clear hi
      have hi : (i + 1 : ℝ) ≤ 2 ^ i := by
        induction i with
        | zero => norm_num
        | succ i ih =>
          rw [Nat.cast_succ, pow_succ]
          linarith [Nat.cast_nonneg (α := ℝ) i]
      push_cast
      calc
        _ ≤ (2 : ℝ)^i * (1 / 4)^i := by gcongr
        _ = _ := by rw [← mul_pow]; norm_num
    _ ≤ _ := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      rw [div_le_iff_of_neg (by norm_num : (1 / 2 : ℝ) - 1 < 0)]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n + 1)]

universe u v

/-- Composing Gevrey-2 outer jets with factorial-bounded inner jets preserves
the factorial-square bound, with a common geometric constant. -/
theorem norm_iteratedFDerivWithin_comp_gevreyTwo_le
    {E : Type u} {F G : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f : E → F} {s : Set E} {t : Set F} {x : E}
    (hs : IsOpen s) (ht : IsOpen t) (hx : x ∈ s) (hst : MapsTo f s t)
    (hg : ContDiffOn ℝ ∞ g t) (hf : ContDiffOn ℝ ∞ f s)
    {A B D : ℝ} (hA : 0 ≤ A) (hB : 1 ≤ B) (hD : 0 < D) (n m : ℕ)
    (houter : ∀ j ≤ n, ‖iteratedFDerivWithin ℝ j g t (f x)‖ ≤
      A * B ^ (j + m) * (((j + m).factorial : ℕ) : ℝ)^2)
    (hinner : ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDerivWithin ℝ j f s x‖ ≤
      (j.factorial : ℝ) * D^j) :
    ‖iteratedFDerivWithin ℝ n (g ∘ f) s x‖ ≤
      A * B^m * (4 * B * D)^n * (((n + m).factorial : ℕ) : ℝ)^2 := by
  let R := 4 * B * D
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have hR : 0 < R := by dsimp [R]; positivity
  change _ ≤ A * B^m * R^n * _
  induction n using Nat.case_strong_induction_on generalizing G m with
  | hz =>
    simpa [norm_iteratedFDerivWithin_zero] using houter 0 le_rfl
  | hi n ih =>
    have hgs : ContDiffOn ℝ ∞ (fderivWithin ℝ g t) t :=
      hg.fderivWithin ht.uniqueDiffOn (by simp)
    have hfs : ContDiffOn ℝ ∞ (fderivWithin ℝ f s) s :=
      hf.fderivWithin hs.uniqueDiffOn (by simp)
    have hg' (i : ℕ) (hi : i ≤ n) :
        ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ g t ∘ f) s x‖ ≤
          A * B^(m + 1) * R^i * ((i + (m + 1)).factorial : ℝ)^2 := by
      apply ih i hi hgs (m + 1)
      · intro j hj
        have he := houter (j + 1) (Nat.succ_le_succ (hj.trans hi))
        rw [iteratedFDerivWithin_succ_eq_comp_right ht.uniqueDiffOn (hst hx),
          Function.comp_apply, LinearIsometryEquiv.norm_map] at he
        simpa only [Nat.add_assoc, Nat.add_comm 1 m] using he
      · exact fun j hj hj' => hinner j hj (hj'.trans (hi.trans n.le_succ))
    have hle :
        ‖iteratedFDerivWithin ℝ (n + 1) (g ∘ f) s x‖ ≤
          ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ g t ∘ f) s x‖ *
            ‖iteratedFDerivWithin ℝ (n - i) (fderivWithin ℝ f s) s x‖ := by
      rw [iteratedFDerivWithin_succ_eq_comp_right hs.uniqueDiffOn hx, Function.comp_apply,
        LinearIsometryEquiv.norm_map]
      rw [iteratedFDerivWithin_congr (s := s) (fun y hy => fderivWithin_comp _
        (hg.differentiableOn (by simp) _ (hst hy)) (hf.differentiableOn (by simp) _ hy)
        hst (hs.uniqueDiffOn y hy)) hx _]
      exact (ContinuousLinearMap.compL ℝ E F G).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
        ((hgs.comp hf hst).of_le (by simp)) (hfs.of_le (by simp))
        hs.uniqueDiffOn hx le_rfl (ContinuousLinearMap.norm_compL_le ℝ E F G)
    apply hle.trans
    let W := A * B^m * R^(n + 1) * ((n + 1 + m).factorial : ℝ)^2
    have hW : 0 ≤ W := by dsimp [W]; positivity
    have hterm (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
        (n.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ g t ∘ f) s x‖ *
          ‖iteratedFDerivWithin ℝ (n - i) (fderivWithin ℝ f s) s x‖ ≤
          (W / 4) * ((n - i + 1 : ℕ) * (1 / 4 : ℝ)^(n - i)) := by
      have hin := Finset.mem_range_succ_iff.mp hi
      have hfj : ‖iteratedFDerivWithin ℝ (n - i) (fderivWithin ℝ f s) s x‖ ≤
          ((n - i + 1).factorial : ℝ) * D^(n - i + 1) := by
        have he := hinner (n - i + 1) (by omega) (by omega)
        rwa [iteratedFDerivWithin_succ_eq_comp_right hs.uniqueDiffOn hx, Function.comp_apply,
          LinearIsometryEquiv.norm_map] at he
      calc
        _ ≤ (n.choose i : ℝ) * (A * B^(m + 1) * R^i * ((i + (m + 1)).factorial : ℝ)^2) *
              (((n - i + 1).factorial : ℝ) * D^(n - i + 1)) := by
          gcongr
          exact hg' i hin
        _ = (A * B^(m + 1) * R^i * D^(n - i + 1)) *
              ((n.choose i : ℝ) * ((i + (m + 1)).factorial : ℝ)^2 *
                ((n - i + 1).factorial : ℝ)) := by ring
        _ ≤ (A * B^(m + 1) * R^i * D^(n - i + 1)) *
            ((n - i + 1 : ℕ) * ((n + 1 + m).factorial : ℝ)^2) :=
          mul_le_mul_of_nonneg_left (factorial_composition_bound i n m hin) (by positivity)
        _ = (W / 4) * ((n - i + 1 : ℕ) * (D/R)^(n - i)) := by
          dsimp [W]
          have he : R^(n + 1) = R^i * R^(n - i) * R := by
            rw [← pow_add, Nat.add_sub_of_le hin, pow_succ]
          rw [he, div_pow, pow_succ D, pow_succ B]
          field_simp
          dsimp [R]
          ring
        _ ≤ _ := by
          have hbase : D / R ≤ 1 / 4 := by
            rw [div_le_iff₀ hR]
            dsimp [R]
            nlinarith [mul_nonneg (sub_nonneg.mpr hB) hD.le]
          gcongr
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (composition_geometric_sum n) (by positivity)).trans
      (by change W / 4 * 2 ≤ W; linarith)

end TiltedIsing.Impl.Reference
