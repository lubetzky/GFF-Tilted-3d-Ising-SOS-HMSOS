-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarFiniteSizeMemory
public import TiltedIsing.Impl.RG.DefsAnalytic
import Mathlib.Tactic

/-! # Finite-size memory with a nonzero matching-scale defect -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- A matching-scale defect with stretched exponential decay enters
the stopping-scale comparison as the last dyadic forcing term. The
constant stays uniform in the number of infrared shells. -/
theorem referencePlanar_p115_stoppingMemory_of_recurrence
    (β c cstar : ℝ) (hβ : 0 ≤ β) (hc : 0 < c) (hcstar : 0 < cstar) :
    ∃ C > 0, ∀ (x A B : ℝ), cstar ≤ x → 0 ≤ A → 0 ≤ B →
      ∀ (N : ℕ) (D : ℕ → ℝ≥0∞),
      D N ≤ ENNReal.ofReal (B * Real.exp (-c * √(2^N*x))) →
      (∀ k < N, D k ≤ ENNReal.ofReal β * D (k+1) +
        ENNReal.ofReal (A * Real.exp (-c * √(2^k*x)))) →
      D 0 ≤ ENNReal.ofReal ((A+B) * C * Real.exp (-(c/2) * √x)) := by
  obtain ⟨C,hC,H⟩ := referencePlanar_p115_finiteSizeMemory_of_recurrence β c cstar hβ hc hcstar
  refine ⟨C,hC,?_⟩
  intro x A B hx hA hB N D htop hstep
  have hfinite (k : ℕ) (hk : k ≤ N) : D k ≠ ⊤ := by
    have aux (m : ℕ) (hm : m ≤ N) : D (N-m) ≠ ⊤ := by
      induction m with
      | zero =>
        simpa only [Nat.sub_zero] using ne_top_of_le_ne_top ENNReal.ofReal_ne_top htop
      | succ m ih =>
        have hkm : N-(m+1) < N := by omega
        have he : N-(m+1)+1 = N-m := by omega
        refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨?_,ENNReal.ofReal_ne_top⟩)
          (hstep (N-(m+1)) hkm)
        rw [he]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ih (by omega))
    simpa only [Nat.sub_sub_self hk] using aux (N-k) (Nat.sub_le _ _)
  let E (k : ℕ) := if k ≤ N then (D k).toReal else 0
  have he (k : ℕ) (hk : k < N+1) :
      E k ≤ β * E (k+1) + (A+B) * Real.exp (-c * √(2^k*x)) := by
    by_cases h : k < N
    · have ht := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (hfinite _ (by omega)), ENNReal.ofReal_ne_top⟩) (hstep k h)
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfinite _ (by omega)))
          ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal hβ,
          ENNReal.toReal_ofReal (by positivity)] at ht
      simp only [E, ite_eq_left (show k ≤ N by omega), ite_eq_left (show k+1 ≤ N by omega)]
      exact ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hB) (Real.exp_nonneg _)))
    · have hkN : k = N := by omega
      subst k
      have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top htop
      rw [ENNReal.toReal_ofReal (by positivity)] at ht
      simp only [E, le_refl, ite_eq_left, ite_eq_right (Nat.not_succ_le_self _), mul_zero, zero_add]
      exact ht.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (Real.exp_nonneg _))
  have hstop := H x (A+B) hx (add_nonneg hA hB) (N+1) E
    (by simp [E]) he
  rw [← ENNReal.ofReal_toReal (hfinite 0 (Nat.zero_le _))]
  exact ENNReal.ofReal_le_ofReal (by simpa [E] using hstop)

/-- In the stopping-scale convention of Corollary 5.35 [`cor:infrared-torus`] the shell
index increases towards the infrared. Reverse the index to apply
dyadic finite-size memory, including the matching-scale defect. -/
theorem referencePlanar_p115_stoppingDefect_le_of_recurrence
    (β c cstar : ℝ) (hβ : 0 ≤ β) (hc : 0 < c) (hcstar : 0 < cstar) :
    ∃ C > 0, ∀ (S : InfraredShellData) (L A B : ℝ) (J : ℕ) (D : ℕ → ℝ≥0∞),
      cstar ≤ L * infraredScale S J → 0 ≤ A → 0 ≤ B →
      D 0 ≤ ENNReal.ofReal (B * Real.exp (-c * √(L * infraredScale S 0))) →
      (∀ j < J, D (j+1) ≤ ENNReal.ofReal β * D j +
        ENNReal.ofReal (A * Real.exp (-c * √(L * infraredScale S (j+1))))) →
      D J ≤ ENNReal.ofReal ((A+B) * C * Real.exp (-(c/2) * √(L * infraredScale S J))) := by
  obtain ⟨C, hC, H⟩ := referencePlanar_p115_stoppingMemory_of_recurrence β c cstar hβ hc hcstar
  refine ⟨C,hC,?_⟩
  intro S L A B J D hx hA hB htop hstep
  let x := L * infraredScale S J
  have hscale (k : ℕ) (hk : k ≤ J) : L * infraredScale S (J-k) = 2^k*x := by
    have hpow : (2 : ℝ)^J = 2^(J-k) * 2^k := by rw [← pow_add, Nat.sub_add_cancel hk]
    dsimp [x, infraredScale]
    rw [hpow]
    field_simp
    <;> ring
  let E (k : ℕ) := D (J-k)
  have hfirst : E J ≤ ENNReal.ofReal (B * Real.exp (-c * √(2^J*x))) := by
    rw [← hscale J le_rfl, Nat.sub_self]
    simpa only [E, Nat.sub_self] using htop
  have hrec (k : ℕ) (hk : k < J) :
      E k ≤ ENNReal.ofReal β * E (k+1) +
        ENNReal.ofReal (A * Real.exp (-c * √(2^k*x))) := by
    have he : J-(k+1)+1 = J-k := by omega
    simpa only [E, he, hscale k hk.le] using hstep (J-(k+1)) (by omega)
  simpa only [E, Nat.sub_zero] using H x A B hx hA hB J E hfirst hrec

end TiltedIsing.Impl.RG
