-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTrimCoefficients
public import TiltedIsing.Impl.RG.JetKernelMoments
import Mathlib.Tactic

/-!
# The scale gap pays the actual Taylor coefficients

(W3). These are estimates for the multi-factorial
Taylor coefficients used in the constructed trimming map, rather than
an unrelated spatial moment assumption.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- A coordinate Taylor monomial is bounded by the corresponding
power of the position norm, with its multi-factorial retained. -/
theorem jetTaylorMonomial_norm_le (z : ℤ × ℤ) (m : JetMultiIndex) :
    ‖jetTaylorMonomial z m‖ ≤ ‖rgIntegerDisplacement z‖ ^ m.order := by
  have hb (e : Fin 2) :
      ‖(jetMomentumCoordinate (rgIntegerDisplacement z) e : ℂ) ^ m.val e /
          (Nat.factorial (m.val e) : ℂ)‖ ≤ ‖rgIntegerDisplacement z‖ ^ m.val e := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    have he : |jetMomentumCoordinate (rgIntegerDisplacement z) e| ≤
        ‖rgIntegerDisplacement z‖ := by
      fin_cases e
      · simpa [jetMomentumCoordinate, Real.norm_eq_abs] using
          norm_fst_le (rgIntegerDisplacement z)
      · simpa [jetMomentumCoordinate, Real.norm_eq_abs] using norm_snd_le (rgIntegerDisplacement z)
    have hfac : (1 : ℝ) ≤ (Nat.factorial (m.val e) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (m.val e)
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial (m.val e) : ℝ))).mpr
    exact (pow_le_pow_left₀ (abs_nonneg _) he _).trans
      (le_mul_of_one_le_right (pow_nonneg (norm_nonneg _) _) hfac)
  rw [jetTaylorMonomial, norm_prod]
  calc
    _ ≤ ∏ e : Fin 2, ‖rgIntegerDisplacement z‖ ^ m.val e :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun e _ => hb e)
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum]; rfl

/-- The input diameter bounds the monomial on every anchored leg. -/
theorem jetTaylorMonomial_norm_le_diameter {n : ℕ}
    (x : RGAnchoredPositionTuple n) (j : Fin (n + 1)) (m : JetMultiIndex) :
    ‖jetTaylorMonomial (x.val j) m‖ ≤ (jetPositionDiameter x.val : ℝ) ^ m.order :=
  (jetTaylorMonomial_norm_le _ m).trans
    (pow_le_pow_left₀ (norm_nonneg _) (jetAnchoredPosition_norm_le_diameter x j) _)

/-- The dyadic scale gap pays all first- and second-order monomials
of the actual trimming formulas, uniformly in the number of legs. -/
theorem jetTaylorMonomial_scale_moment (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s t : ℝ), 0 < s → 0 ≤ t → 2 * t ≤ s →
      ∀ (n : ℕ) (x : RGAnchoredPositionTuple n) (j : Fin (n + 1))
        (m : JetMultiIndex),
      t ^ m.order * ‖jetTaylorMonomial (x.val j) m‖ * jetPositionWeight κ t x.val ≤
        C * jetPositionWeight κ s x.val := by
  obtain ⟨C, hC, hb⟩ := jetPositionWeight_scale_moment κ hκ
  refine ⟨C, hC, ?_⟩
  intro s t hs ht hts n x j m
  calc
    _ ≤ t ^ m.order * (jetPositionDiameter x.val : ℝ) ^ m.order *
        jetPositionWeight κ t x.val := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (jetTaylorMonomial_norm_le_diameter x j m)
          (pow_nonneg ht _)) (Real.exp_pos _).le
    _ = (t * (jetPositionDiameter x.val : ℝ)) ^ m.order *
        jetPositionWeight κ t x.val := by rw [mul_pow]
    _ ≤ _ := hb s t hs ht hts (n + 1) x.val m.order m.property

end TiltedIsing.Impl.RG
