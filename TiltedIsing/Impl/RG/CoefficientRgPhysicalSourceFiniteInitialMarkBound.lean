-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMark
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Absolute single-mark extraction from the finite ultraviolet bound -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann Lozenge

/-- The saturated source factor pays for the ordinary input and one
derivative, including on the bare-source branch whose ordinary input
vanishes (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTreesInputSourceFactor_zero_add_mark_le
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)}
    (p : TorusFirstTreesInput T F) (a : RGTorusEdgeOrbit T → ℂ)
    (ha : ∀ e, ‖a e‖ ≤ 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ‖torusFirstTreesInputSourceFactor 0 p‖ +
        ρ * ‖∑ e ∈ torusFirstTreesInputSourceEdges p, a e‖ ≤
      ‖torusFirstTreesInputSourceFactor (fun _ => (ρ : ℂ)) p‖ := by
  classical
  cases p with
  | inl P =>
    have hs : ‖∑ e ∈ P.val, a e‖ ≤ (P.val.card : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _e ∈ P.val, (1 : ℝ) := Finset.sum_le_sum (fun e _ => ha e)
        _ = _ := by simp
    simp only [torusFirstTreesInputSourceFactor, torusFirstTreesInputSourceEdges,
      rgTorusPatternSourceMultiplier, Pi.zero_apply, Complex.exp_zero, Finset.prod_const_one,
      norm_one, Finset.prod_const, norm_pow, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos ρ), ← Real.exp_nat_mul]
    calc
      1 + ρ * ‖∑ e ∈ P.val, a e‖ ≤ 1 + ρ * (P.val.card : ℝ) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hs hρ) _
      _ ≤ Real.exp ((P.val.card : ℝ) * ρ) := by
        simpa [mul_comm, add_comm] using Real.add_one_le_exp ((P.val.card : ℝ) * ρ)
  | inr e =>
    have he : ρ ≤ Real.exp ρ - 1 := by linarith [Real.add_one_le_exp ρ]
    simp only [torusFirstTreesInputSourceFactor, torusFirstTreesInputSourceEdges,
      Pi.zero_apply, Complex.exp_zero, sub_self, norm_zero, zero_add, Finset.sum_singleton,
      ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hρ.trans he)]
    exact (mul_le_of_le_one_right hρ (ha e.val)).trans he

/-- For a fixed signed ultraviolet tuple the sum of the absolute single-mark
contributions, multiplied by the source radius, is bounded by the saturated
tuple norm before the logarithmic factorial is divided out. The estimate is
per tuple and holds independently of the number of inputs and the torus
(the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem torusFirstTreesActualSiteTupleCoefficient_markedMass_le
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {r d : ℕ}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin r → TorusFirstTreesInput T F) (base : TorusFirstTreesInput T F → ℂ)
    (a : RGTorusEdgeOrbit T → ℂ) (ha : ∀ e, ‖a e‖ ≤ 1) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (b : Finset (Fin (2 * d))) :
    ρ * (∑ i : Fin r,
      ‖((∏ j ∈ Finset.univ.erase i, torusFirstTreesInputSourceFactor 0 (p j)) *
          ∑ e ∈ torusFirstTreesInputSourceEdges (p i), a e) *
        torusFirstTreesBaseSiteTupleCoefficient cut y c out p base b‖) ≤
      ‖torusFirstTreesActualSiteTupleCoefficient cut y c out p base (fun _ => (ρ : ℂ)) b‖ := by
  classical
  let ordinary (i : Fin r) := ‖torusFirstTreesInputSourceFactor 0 (p i)‖
  let marked (i : Fin r) := ρ * ‖∑ e ∈ torusFirstTreesInputSourceEdges (p i), a e‖
  let weight (s : Finset (Fin r)) :=
    (∏ i ∈ s, marked i) * ∏ j ∈ Finset.univ \ s, ordinary j
  have hnn (s : Finset (Fin r)) : 0 ≤ weight s := by
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => mul_nonneg hρ (norm_nonneg _))
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have hs :
      (∑ i : Fin r, marked i * ∏ j ∈ Finset.univ.erase i, ordinary j) ≤
        ∏ i : Fin r, (marked i + ordinary i) := by
    rw [Finset.prod_add]
    change _ ≤ ∑ s ∈ Finset.univ.powerset, weight s
    have hsub : (Finset.univ.image (fun i : Fin r => ({i} : Finset (Fin r)))) ⊆
        Finset.univ.powerset := by simp
    have hinj : Set.InjOn (fun i : Fin r => ({i} : Finset (Fin r))) (↑(Finset.univ : Finset (Fin r))) :=
      fun _ _ _ _ he => Finset.singleton_inj.mp he
    have h := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => hnn s)
    rw [Finset.sum_image hinj] at h
    simpa [weight, Finset.sdiff_singleton_eq_erase] using h
  have hprod : (∏ i, (marked i + ordinary i)) ≤
      ∏ i, ‖torusFirstTreesInputSourceFactor (fun _ => (ρ : ℂ)) (p i)‖ := by
    apply Finset.prod_le_prod₀
    · intro i _
      exact add_nonneg (mul_nonneg hρ (norm_nonneg _)) (norm_nonneg _)
    · intro i _
      exact (add_comm (marked i) (ordinary i)).le.trans
        (torusFirstTreesInputSourceFactor_zero_add_mark_le (p i) a ha hρ)
  rw [torusFirstTrees_actualSiteTupleCoefficient_eq, norm_mul, norm_prod]
  apply le_trans _ (mul_le_mul_of_nonneg_right (hs.trans hprod) (norm_nonneg _))
  rw [Finset.mul_sum, Finset.sum_mul]
  exact le_of_eq (Finset.sum_congr rfl fun _ _ => by
    simp only [ordinary, marked, norm_mul, norm_prod]
    ring)

end TiltedIsing.Impl.RG
