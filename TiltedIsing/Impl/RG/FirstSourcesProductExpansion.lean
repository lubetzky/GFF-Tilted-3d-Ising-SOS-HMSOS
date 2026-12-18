-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesHomogeneousSeries
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-! # Absolute Taylor expansion of mixed source vertices

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. Removing the constant Taylor coefficient at each
pure source keeps its small radius factor throughout all interchanges.
-/

@[expose] public section
open Classical
open scoped BigOperators Topology
namespace TiltedIsing.Impl.RG

/-- Finite products of absolutely convergent series, with one
independent summation index for every factor. -/
theorem firstSource_fin_product_hasSum {R : Type*} [NormedCommRing R] [CompleteSpace R]
    (n : ℕ) (f : Fin n → ℕ → R) (z : Fin n → R)
    (hn : ∀ v, Summable (fun m => ‖f v m‖)) (hz : ∀ v, HasSum (f v) (z v)) :
    Summable (fun a : Fin n → ℕ => ‖∏ v, f v (a v)‖) ∧
    HasSum (fun a : Fin n → ℕ => ∏ v, f v (a v)) (∏ v, z v) := by
  induction n with
  | zero =>
      constructor
      · exact (hasSum_fintype _).summable
      · simpa using hasSum_fintype (fun a : Fin 0 → ℕ => ∏ v, f v (a v))
  | succ n ih =>
      obtain ⟨ht,hs⟩ := ih (fun v => f v.succ) (fun v => z v.succ)
        (fun v => hn v.succ) (fun v => hz v.succ)
      let e := Fin.consEquiv (fun _ : Fin (n+1) => ℕ)
      have hp := (hn 0).mul_norm ht
      have heval (a : ℕ × (Fin n → ℕ)) :
          (∏ v, f v (e a v)) = f 0 a.1 * ∏ v : Fin n, f v.succ (a.2 v) := by
        simp [e,Fin.prod_univ_succ]
      have hnp : Summable (fun a : Fin (n+1) → ℕ => ‖∏ v, f v (a v)‖) := by
        apply e.summable_iff.mp
        simpa only [Function.comp_def,heval] using hp
      refine ⟨hnp,?_⟩
      rw [Fin.prod_univ_succ]
      apply e.hasSum_iff.mp
      simpa only [Function.comp_def,heval] using (hz 0).mul hs hp.of_norm

/-- A source exponential's actual Taylor coefficients. Pure sources
have no degree-zero coefficient. -/
noncomputable def firstSource_expCoefficient (pure : Bool) (z : ℂ) (n : ℕ) : ℂ :=
  if pure = true ∧ n = 0 then 0 else z^n/(n.factorial : ℂ)

theorem firstSource_expCoefficient_hasSum (pure : Bool) (z : ℂ) :
    HasSum (firstSource_expCoefficient pure z)
      (if pure then Complex.exp z-1 else Complex.exp z) := by
  unfold firstSource_expCoefficient
  cases pure
  · simpa only [Bool.false_eq_true,false_and,ite_false,← Complex.exp_eq_exp_ℂ] using
      NormedSpace.expSeries_div_hasSum_exp z
  · simp only [Bool.true_eq,ite_true]
    have h := (NormedSpace.expSeries_div_hasSum_exp z).sub (hasSum_ite_eq 0 (1 : ℂ))
    rw [← Complex.exp_eq_exp_ℂ] at h
    convert h using 1
    funext n
    by_cases hn : n = 0
    · subst n
      simp [firstSource_expCoefficient]
    · simp [firstSource_expCoefficient,hn]

theorem firstSource_expCoefficient_norm_summable (pure : Bool) (z : ℂ) :
    Summable (fun n => ‖firstSource_expCoefficient pure z n‖) := by
  have hs := (NormedSpace.expSeries_div_hasSum_exp ‖z‖).summable
  apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  unfold firstSource_expCoefficient
  split_ifs
  · simp only [norm_zero]
    positivity
  · simp [norm_div,norm_pow,Complex.norm_natCast]

/-- The positive Taylor envelope of one source factor. -/
noncomputable def firstSource_expMajorant (pure : Bool) (t : ℝ) (n : ℕ) : ℝ :=
  if pure = true ∧ n = 0 then 0 else t^n/(n.factorial : ℝ)

theorem firstSource_expMajorant_hasSum (pure : Bool) (t : ℝ) :
    HasSum (firstSource_expMajorant pure t) (if pure then Real.exp t-1 else Real.exp t) := by
  unfold firstSource_expMajorant
  cases pure
  · simpa only [Bool.false_eq_true,false_and,ite_false,← Real.exp_eq_exp_ℝ] using
      NormedSpace.expSeries_div_hasSum_exp t
  · simp only [Bool.true_eq,ite_true]
    have h := (NormedSpace.expSeries_div_hasSum_exp t).sub (hasSum_ite_eq 0 (1 : ℝ))
    rw [← Real.exp_eq_exp_ℝ] at h
    convert h using 1
    funext n
    by_cases hn : n = 0
    · subst n
      simp [firstSource_expMajorant]
    · simp [firstSource_expMajorant,hn]

theorem firstSource_expMajorant_nonneg (pure : Bool) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ firstSource_expMajorant pure t n := by
  unfold firstSource_expMajorant
  split_ifs <;> positivity

theorem firstSource_expMajorant_norm_summable (pure : Bool) (t : ℝ) (ht : 0 ≤ t) :
    Summable (fun n => ‖firstSource_expMajorant pure t n‖) := by
  simpa only [Real.norm_eq_abs,abs_of_nonneg (firstSource_expMajorant_nonneg pure ht _)]
    using (firstSource_expMajorant_hasSum pure t).summable

end TiltedIsing.Impl.RG
