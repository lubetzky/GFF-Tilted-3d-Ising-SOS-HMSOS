-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchActivity
public import TiltedIsing.Impl.RG.CoefficientRgSourceInitialVacuumDegree

import TiltedIsing.Impl.RG.ReferencePlanarSampledRow
import Mathlib.Tactic

/-! # Count vacuum colors using the complete child label activities -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- At a fixed degree tuple, the original vacuum colors partition the
complete labels of each child. In particular there is no second
color-counting factor in the product of child masses. -/
theorem item5_vacuumColorFiber_sum_le {r : ℕ} (f : Fin r → ℕ)
    (A : (i : Fin r) → (Fin (f i + 2) → JetLeg) → ENNReal) :
    (∑ d : {d : SourceRGVacuumColorDatum r // d.degree = f},
      ∏ i, ∑ l, if jetKernelOneStepWordColorMask
        (fun j => d.val.color i (Fin.cast (congrArg (fun k : Fin r → ℕ => k i + 2)
          d.property.symm) j)) l then A i l else 0) ≤ ∏ i, ∑ l, A i l := by
  let color (d : {d : SourceRGVacuumColorDatum r // d.degree = f}) (i : Fin r)
      (j : Fin (f i + 2)) :=
    d.val.color i (Fin.cast (congrArg (fun k : Fin r → ℕ => k i + 2) d.property.symm) j)
  let M (i : Fin r) (c : Fin (f i + 2) → Bool) :=
    ∑ l, if jetKernelOneStepWordColorMask c l then A i l else 0
  change (∑ d, ∏ i, M i (color d i)) ≤ _
  calc
    _ ≤ ∑ c : (i : Fin r) → Fin (f i + 2) → Bool, ∏ i, M i (c i) :=
      Finset.sum_le_sum_of_injOn color (vacuumDegreeFiber_color_injective f).injOn
        (by simp) (fun _ _ => le_rfl) (fun _ _ _ => zero_le)
    _ = _ := by
      rw [← Fintype.prod_sum M]
      apply Finset.prod_congr rfl
      intro i _
      unfold M
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      let tag (j : Fin (f i + 2)) : Bool := decide ((l j).1.val % 2 = 0)
      have ht (c : Fin (f i + 2) → Bool) : jetKernelOneStepWordColorMask c l ↔ c = tag := by
        constructor
        · intro hc
          funext j
          cases h : c j
          · have hn : ¬ (l j).1.val % 2 = 0 := by simpa only [h, Bool.false_eq_true, iff_false] using hc j
            simp [tag, hn]
          · have hp : (l j).1.val % 2 = 0 := (hc j).mpr h
            simp [tag, hp]
        · rintro rfl j
          simp [tag]
      simp only [ht, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The field-free count includes the one-child shell. All its fields
are contracted, so the existing complete history count and the
contracted-leg reserve already give geometric decay in the arity. -/
theorem item5_vacuumColor_count_le_of_labelActivities {r : ℕ}
    (θ lam b s : ℝ) (hθ : 0 ≤ θ) (hlam : 0 ≤ lam) (hreserve : 4 * θ ≤ 1 / 2)
    (hb : 0 < b) (hs : 0 < s) (A : (i : Fin (r + 1)) → (f : ℕ) → (Fin f → JetLeg) → ℝ)
    (hA : ∀ i f l, 0 ≤ A i f l) :
    let mass (i : Fin (r + 1)) (k : ℕ) (l : Fin (k + 2) → JetLeg) :=
      ENNReal.ofReal (sineBranchDegreeWeight b s (k + 2) * A i (k + 2) l)
    (∑' d : SourceRGVacuumColorDatum (r + 1),
      ENNReal.ofReal ((Nat.card (JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) : ℝ) / ((r + 1).factorial : ℝ) *
        lam ^ r * ∏ i, θ ^ (d.degree i + 2)) *
      ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then mass i (d.degree i) l else 0) ≤
      ENNReal.ofReal (lam ^ r * (1 / 2 : ℝ) ^ r) * ∏ i, wickSineLabelActivity b s (A i) := by
  intro mass
  let I := Fin (r + 1)
  let C := SourceRGVacuumColorDatum (r + 1)
  let cap := ENNReal.ofReal (lam ^ r * (1 / 2 : ℝ) ^ r)
  let weight (d : C) := ENNReal.ofReal ((Nat.card (JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) : ℝ) /
    ((r + 1).factorial : ℝ) * lam ^ r * ∏ i, θ ^ (d.degree i + 2))
  let colorMass (d : C) :=
    ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then mass i (d.degree i) l else 0
  have hw (d : C) : weight d ≤ cap := by
    have hfac : 0 < ((r + 1).factorial : ℝ) := by positivity
    have hc : (Nat.card (JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) : ℝ) ≤
        ((r + 1).factorial : ℝ) * ∏ i, (4 : ℝ) ^ (d.degree i + 2) := by
      exact_mod_cast sourceRGVacuumHistories_card_le d
    have hdc : (Nat.card (JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) : ℝ) / ((r + 1).factorial : ℝ) ≤
        ∏ i, (4 : ℝ) ^ (d.degree i + 2) := (div_le_iff₀ hfac).mpr (by simpa only [mul_comm] using hc)
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (∏ i, (4 : ℝ) ^ (d.degree i + 2)) * lam ^ r * ∏ i, θ ^ (d.degree i + 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdc (pow_nonneg hlam _))
          (Finset.prod_nonneg fun _ _ => pow_nonneg hθ _)
      _ = lam ^ r * ∏ i, (4 * θ) ^ (d.degree i + 2) := by
        rw [mul_comm (∏ i, (4 : ℝ) ^ (d.degree i + 2)) (lam ^ r), mul_assoc, ← Finset.prod_mul_distrib]
        simp_rw [← mul_pow]
      _ ≤ lam ^ r * (1 / 2 : ℝ) ^ r := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hlam _)
        calc
          _ ≤ ∏ _i : I, (1 / 2 : ℝ) := by
            apply Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (by positivity) _)
            intro i _
            exact (pow_le_pow_left₀ (by positivity) hreserve _).trans
              (by simpa only [pow_one] using
                (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
                  (by norm_num) (by omega : 1 ≤ d.degree i + 2)))
          _ ≤ _ := by
            simp only [I, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ r)
  let E := Equiv.sigmaFiberEquiv (fun d : C => d.degree)
  have hfiber (f : I → ℕ) :
      (∑ d : {d : C // d.degree = f}, colorMass d.val) ≤ ∏ i, ∑ l, mass i (f i) l := by
    refine le_trans ?_ (item5_vacuumColorFiber_sum_le f (fun i l => mass i (f i) l))
    apply Finset.sum_le_sum
    rintro ⟨d, hd⟩ _
    subst f
    exact le_rfl
  have hdeg (i : I) :
      (∑' k : ℕ, ∑ l, mass i k l) ≤ wickSineLabelActivity b s (A i) := by
    rw [wickSineLabelActivity_eq_degreeWeights_of_nonneg b s (A i) hb hs (hA i)]
    apply ENNReal.tsum_le_tsum
    intro k
    unfold mass
    rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ =>
      mul_nonneg (by unfold sineBranchDegreeWeight; positivity) (hA i _ l)), Finset.mul_sum]
  change (∑' d, weight d * colorMass d) ≤ cap * _
  calc
    _ ≤ ∑' d, cap * colorMass d := ENNReal.tsum_le_tsum fun d => mul_le_mul' (hw d) le_rfl
    _ = cap * (∑' f : I → ℕ, ∑ d : {d : C // d.degree = f}, colorMass d.val) := by
      rw [ENNReal.tsum_mul_left, ← E.tsum_eq, ENNReal.tsum_sigma']
      simp only [tsum_fintype]
      rfl
    _ ≤ cap * (∑' f : I → ℕ, ∏ i, ∑ l, mass i (f i) l) :=
      mul_le_mul_right (ENNReal.tsum_le_tsum hfiber) _
    _ ≤ _ := mul_le_mul_right
      (referencePlanar_tsum_pi_prod_le (r + 1) (fun i k => ∑ l, mass i k l) _ hdeg) _

end TiltedIsing.Impl.RG.Packet3
