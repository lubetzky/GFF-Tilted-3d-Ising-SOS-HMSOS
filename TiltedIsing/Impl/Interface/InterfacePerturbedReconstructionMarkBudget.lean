-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.MarkBudget

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The reserved mass exponent for positive contact marking -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open scoped Classical ENNReal

/-- Source mark-budget step (the proof of Lemma 6.20 [`lem:interface-perturbed-positive-marks`]) for every choice of reserved exponent below
one quarter. The comparison uses the anchored budget at a lower inverse temperature, with the
same label family, masses, and coefficients. -/
theorem interfacePerturbedPositiveMarkBudget_of_lt_quarter {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (c₀ : ℝ) (hc₀ : c₀ < 1 / 4) :
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ β ≥ β₀,
      ∀ (w : Option U.family.Sector) (p : U.family.Plaquette w),
        (∑' x, if p ∈ U.family.carrier w x then
          ENNReal.ofReal (interfacePositiveMarkWeight U.family β w x *
            Real.exp (c₀ * β * (U.family.mass w x : ℝ))) else 0) ≤
          ENNReal.ofReal (C * Real.exp (-c * β)) := by
  classical
  obtain ⟨d, C, c, T, hd, hC, hc, hbudget⟩ := interfacePerturbedPositiveMarkBudgetBound U
  let θ := max c₀ 0
  have hθ : 0 ≤ θ := le_max_right _ _
  have hθ₁ : θ < 1 := max_lt (hc₀.trans (by norm_num)) zero_lt_one
  have hscale : 0 < 1 - θ := sub_pos.mpr hθ₁
  refine ⟨C, c * (1 - θ), max T 0 / (1 - θ), hC, mul_pos hc hscale, ?_⟩
  intro β hβ w p
  let t := (1 - θ) * β
  have htMax : max T 0 ≤ t := by
    have ht := (div_le_iff₀ hscale).mp hβ
    simpa [t, mul_comm] using ht
  have ht : T ≤ t := (le_max_left _ _).trans htMax
  have ht₀ : 0 ≤ t := (le_max_right _ _).trans htMax
  have hβ₀ : 0 ≤ β := (div_nonneg (le_max_right _ _) hscale.le).trans hβ
  have hcomp (x : U.family.Label w) :
      interfacePositiveMarkWeight U.family β w x *
          Real.exp (c₀ * β * (U.family.mass w x : ℝ)) ≤
        interfacePositiveMarkWeight U.family t w x *
          Real.exp (d * t * (U.family.mass w x : ℝ)) := by
    let m := (U.family.mass w x : ℝ)
    let a := |contactActivity U.family t w x|
    let k := Real.exp (-(θ * β * m))
    have hm : 0 ≤ m := Nat.cast_nonneg _
    have hk : 0 ≤ k := (Real.exp_pos _).le
    have hk₁ : k ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have ha : |contactActivity U.family β w x| = k * a := by
      dsimp only [a, k, m]
      simp only [contactActivity, abs_mul, abs_of_pos (Real.exp_pos _)]
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      simp only [t]
      ring
    have hconvex := convexOn_exp.2 (Set.mem_univ a) (Set.mem_univ (0 : ℝ))
      hk (sub_nonneg.mpr hk₁) (show k + (1 - k) = 1 by ring)
    have hdecay : Real.exp (k * a) - 1 ≤ k * (Real.exp a - 1) := by
      simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hconvex
      linarith
    have hnonneg : 0 ≤ Real.exp a - 1 :=
      sub_nonneg.mpr (Real.one_le_exp_iff.mpr (abs_nonneg _))
    have hcompExp : k * Real.exp (c₀ * β * m) ≤ 1 := by
      dsimp only [k]
      rw [← Real.exp_add, Real.exp_le_one_iff]
      have hθ' : c₀ ≤ θ := le_max_left _ _
      nlinarith only [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hθ' hβ₀) hm]
    unfold interfacePositiveMarkWeight
    rw [ha]
    calc
      _ ≤ (k * (Real.exp a - 1)) * Real.exp (c₀ * β * m) :=
        mul_le_mul_of_nonneg_right hdecay (Real.exp_pos _).le
      _ = (Real.exp a - 1) * (k * Real.exp (c₀ * β * m)) := by ring
      _ ≤ (Real.exp a - 1) * 1 := mul_le_mul_of_nonneg_left hcompExp hnonneg
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ d * t * m)) hnonneg
  calc
    _ ≤ ∑' x, if p ∈ U.family.carrier w x then
          ENNReal.ofReal (interfacePositiveMarkWeight U.family t w x *
            Real.exp (d * t * (U.family.mass w x : ℝ))) else 0 := by
      apply ENNReal.tsum_le_tsum
      intro x
      split_ifs
      · exact ENNReal.ofReal_le_ofReal (hcomp x)
      · exact le_rfl
    _ ≤ ENNReal.ofReal (C * Real.exp (-c * t)) := hbudget t ht w p
    _ = _ := by
      have he : -c * t = -(c * (1 - θ)) * β := by simp only [t]; ring
      rw [he]

/-- Sum all possible subsets of the allowed labels anchored at the selected changed plaquettes
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). The bound is uniform in the finite label list. Applying it once to each copy
with the same change set accounts for labels touching only the other copy. -/
theorem interfacePerturbedAttachedMarkSum_le {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (c₀ : ℝ) (hc₀ : c₀ < 1 / 4) :
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ β ≥ β₀,
      ∀ (w : Option U.family.Sector) (D : Finset (U.family.Plaquette w))
        (J : Finset (U.family.Label w)),
        (∑ M ∈ (J.filter (fun x => ∃ p ∈ D, p ∈ U.family.carrier w x)).powerset,
          ∏ x ∈ M, interfacePositiveMarkWeight U.family β w x *
            Real.exp (c₀ * β * (U.family.mass w x : ℝ))) ≤
          Real.exp (C * Real.exp (-c * β) * D.card) := by
  classical
  obtain ⟨C, c, T, hC, hc, hb⟩ := interfacePerturbedPositiveMarkBudget_of_lt_quarter U c₀ hc₀
  refine ⟨C, c, T, hC, hc, ?_⟩
  intro β hβ w D J
  let J' := J.filter (fun x => ∃ p ∈ D, p ∈ U.family.carrier w x)
  let a := fun x => interfacePositiveMarkWeight U.family β w x *
    Real.exp (c₀ * β * (U.family.mass w x : ℝ))
  let f := fun p x => if p ∈ U.family.carrier w x then a x else 0
  let B := C * Real.exp (-c * β)
  have ha (x) : 0 ≤ a x := mul_nonneg
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (abs_nonneg _))) (Real.exp_pos _).le
  have hf (p x) : 0 ≤ f p x := by
    dsimp only [f]
    split_ifs
    · exact ha x
    · exact le_rfl
  have hanchor (p : U.family.Plaquette w) : ∑ x ∈ J', f p x ≤ B := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (Real.exp_pos _).le)).mp
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ => hf p x]
    have hle : (∑ x ∈ J', ENNReal.ofReal (f p x)) ≤ ∑' x, ENNReal.ofReal (f p x) :=
      ENNReal.summable.sum_le_tsum _ fun x _ => bot_le
    refine hle.trans ?_
    simpa [f, a, B, apply_ite] using hb β hβ w p
  have hsum : ∑ x ∈ J', a x ≤ B * D.card := calc
    _ ≤ ∑ x ∈ J', ∑ p ∈ D, f p x := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨p, hp, hx⟩ := (Finset.mem_filter.mp hx).2
      exact (show a x = f p x from (ite_eq_left hx).symm).le.trans
        (Finset.single_le_sum (fun q _ => hf q x) hp)
    _ = ∑ p ∈ D, ∑ x ∈ J', f p x := Finset.sum_comm
    _ ≤ ∑ _p ∈ D, B := Finset.sum_le_sum (fun p _ => hanchor p)
    _ = B * D.card := by simp [mul_comm]
  change (∑ M ∈ J'.powerset, ∏ x ∈ M, a x) ≤ _
  rw [← Finset.prod_one_add]
  exact (Real.prod_one_add_le_exp_sum J' ha).trans (Real.exp_le_exp.mpr hsum)

/-- The attached-mark part of the marked two-copy budget (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
Both mark lists use the same union of changed faces as their anchor set. The lists may
differ, as in a full copy paired with a restricted copy. -/
theorem interfacePerturbedTwoCopyAttachedMarkSum_le {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (c₀ : ℝ) (hc₀ : c₀ < 1 / 4) :
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ β ≥ β₀,
      ∀ (w : Option U.family.Sector) (D : Finset (U.family.Plaquette w))
        (J₁ J₂ : Finset (U.family.Label w)),
        let attached (J : Finset (U.family.Label w)) :=
          (J.filter fun x => ∃ p ∈ D, p ∈ U.family.carrier w x).powerset
        let factor (x : U.family.Label w) := interfacePositiveMarkWeight U.family β w x *
          Real.exp (c₀ * β * (U.family.mass w x : ℝ))
        (∑ M₁ ∈ attached J₁, ∑ M₂ ∈ attached J₂,
          (∏ x ∈ M₁, factor x) * (∏ x ∈ M₂, factor x)) ≤
          Real.exp (2 * C * Real.exp (-c * β) * D.card) := by
  classical
  obtain ⟨C, c, β₀, hC, hc, hbound⟩ := interfacePerturbedAttachedMarkSum_le U c₀ hc₀
  refine ⟨C, c, β₀, hC, hc, fun β hβ w D J₁ J₂ => ?_⟩
  intro attached factor
  have hnonneg (x : U.family.Label w) : 0 ≤ factor x :=
    mul_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (abs_nonneg _))) (Real.exp_nonneg _)
  have h₁ : (∑ M ∈ attached J₁, ∏ x ∈ M, factor x) ≤
      Real.exp (C * Real.exp (-c * β) * D.card) := hbound β hβ w D J₁
  have h₂ : (∑ M ∈ attached J₂, ∏ x ∈ M, factor x) ≤
      Real.exp (C * Real.exp (-c * β) * D.card) := hbound β hβ w D J₂
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  refine (mul_le_mul h₁ h₂
    (Finset.sum_nonneg fun M _ => Finset.prod_nonneg fun x _ => hnonneg x)
    (Real.exp_nonneg _)).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-!
## Statement for `lem:interface-perturbed-positive-marks#mark-budget-bound`

```lean
theorem interfacePerturbedPositiveMarkBudget_of_lt_quarter {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (c₀ : ℝ) (hc₀ : c₀ < 1 / 4) :
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ β ≥ β₀,
      ∀ (w : Option U.family.Sector) (p : U.family.Plaquette w),
        (∑' x, if p ∈ U.family.carrier w x then
          ENNReal.ofReal (interfacePositiveMarkWeight U.family β w x *
            Real.exp (c₀ * β * (U.family.mass w x : ℝ))) else 0) ≤
          ENNReal.ofReal (C * Real.exp (-c * β))
```

* `U` is an admissible perturbation with labels indexed by cylinder.
* `c₀ < 1/4` is the reserved mass range in the proof of Lemma 6.20 [`lem:interface-perturbed-positive-marks`]. The constants and threshold
  follow this choice.
* Each `w,p` is a sector and anchoring plaquette. Bounding every anchored sum is equivalent to
  bounding their supremum.
* The terms are nonnegative. The finite upper bound ensures the extended nonnegative sum
  represents the ordinary sum. Each label retains its own coefficient and mass.
-/

end TiltedIsing.Impl.Interface
