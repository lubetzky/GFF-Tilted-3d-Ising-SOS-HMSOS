-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthRows
public import TiltedIsing.Impl.RG.JetKernelOneStepPositiveSum

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Telescope
import Mathlib.Tactic

/-! # Integrating one selected covariance line in the signed branch product -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private theorem weightedProductMark_norm {k : ℕ} (X Y : Fin k → ℂ)
    (w : Fin k → ℝ) (i : Fin k) :
    ‖item5ProductMark X Y i‖ * (∏ j, w j) =
      ∏ j, ‖(if j = i then Y j - X j else if j < i then Y j else X j)‖ * w j := by
  let A (j : Fin k) := ‖(if j = i then Y j - X j else if j < i then Y j else X j)‖
  have hi : A i = ‖Y i - X i‖ := by simp only [A, ite_true]
  have hA : ‖item5ProductMark X Y i‖ = ∏ j, A j := by
    rw [← Finset.prod_erase_mul Finset.univ A (Finset.mem_univ i),
      hi, item5ProductMark, norm_mul, norm_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    simp only [A, ite_eq_right (Finset.mem_erase.mp hj).1]
  rw [hA, Finset.prod_mul_distrib]

/-- Integrate one slot of the signed line telescope over independent
tree displacements. The selected slot uses its relative line budget;
earlier and later slots use their respective ordinary budgets. All
entries are signed centered values before any line norm is taken. -/
theorem item5_productLineBirth_sum_le {Z : Type*} {k : ℕ}
    (X Y : Fin k → Z → ℂ) (w : Fin k → Z → ℝ)
    (C : Fin k → ℝ) (d : ℝ) (i : Fin k)
    (hw : ∀ j x, 0 ≤ w j x)
    (hOrd : ∀ j, j ≠ i →
      let f (x : Z) := ‖(if j < i then Y j x else X j x)‖ * w j x
      Summable f ∧ (∑' x, f x) ≤ C j)
    (hChange :
      let f (x : Z) := ‖Y i x - X i x‖ * w i x
      Summable f ∧ (∑' x, f x) ≤ d * C i) :
    let mark (x : Fin k → Z) :=
      ‖item5ProductMark (fun j => X j (x j)) (fun j => Y j (x j)) i‖ *
        (∏ j, w j (x j))
    Summable mark ∧ (∑' x, mark x) ≤ d * ∏ j, C j := by
  intro mark
  let A (j : Fin k) (x : Z) :=
    ‖(if j = i then Y j x - X j x else if j < i then Y j x else X j x)‖ * w j x
  let cap (j : Fin k) := (if j = i then d else 1) * C j
  have hA (j : Fin k) : Summable (A j) ∧ (∑' x, A j x) ≤ cap j := by
    by_cases hj : j = i
    · subst j
      simpa only [A, cap, ite_true] using hChange
    · simpa only [A, cap, ite_eq_right hj, one_mul] using hOrd j hj
  have h := jetKernelOneStep_fintype_product_rows A cap
    (fun j x => mul_nonneg (norm_nonneg _) (hw j x))
    (fun j => (hA j).1) (fun j => (hA j).2)
  have hm (x : Fin k → Z) : mark x = ∏ j, A j (x j) :=
    weightedProductMark_norm (fun j => X j (x j)) (fun j => Y j (x j))
      (fun j => w j (x j)) i
  simp only [cap, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true] at h
  constructor
  · exact h.1.congr fun x => (hm x).symm
  · simpa only [hm] using h.2

/-- For every tree-line label, the relative budget of the two old-unit
pairing tables controls the marked line in either parent orientation.
The row includes the actual offsets of both line endpoints. -/
theorem Item5PrescribedExpansion.item5_productLineBirth_sum_le_of_budget
    {D : KernelChart} (X Y : Item5PrescribedExpansion D) (j k : ℕ)
    {κ c₁ cΓ M d : ℝ} (hXY : X.RelativePairing Y j κ c₁ cΓ M d)
    (l m : Fin k → JetLeg) (α β : Fin k → Option (Fin 2))
    (u v : Fin k → Pt) (rev : Fin k → Bool) (i : Fin k)
    (haxes : D.loc = .sine ∧ 0 < j ∨ α i = none ∧ β i = none) :
    let s := infraredScale D.shell j
    let left (p : Fin k) (x : Pt) := (l p, if rev p then u p else u p + x)
    let right (p : Fin k) (x : Pt) := (m p, if rev p then v p + x else v p)
    let line (Z : Item5PrescribedExpansion D) (p : Fin k) (x : Pt) :=
      sineWickCovariance (Z.oldPair j).value (α p) (β p) (left p x) (right p x)
    let w (p : Fin k) (x : Pt) := jetKernelOneStepLineWeight κ s ((left p x).2 - (right p x).2)
    let C (p : Fin k) := c₁ / s *
      item5CenteredLegCost (M * s) s (α p) (l p) *
      item5CenteredLegCost (M * s) s (β p) (m p)
    (∀ p, p ≠ i →
      let f (x : Pt) := ‖(if p < i then line Y p x else line X p x)‖ * w p x
      Summable f ∧ (∑' x, f x) ≤ C p) →
    let mark (x : Fin k → Pt) :=
      ‖item5ProductMark (fun p => line X p (x p)) (fun p => line Y p (x p)) i‖ *
        (∏ p, w p (x p))
    Summable mark ∧ (∑' x, mark x) ≤ d * ∏ p, C p := by
  intro s left right line w C hOrd mark
  apply item5_productLineBirth_sum_le (line X) (line Y) w C d i (fun _ _ => Real.exp_nonneg _) hOrd
  have eqCap :
      d * c₁ / infraredScale D.shell j *
        item5CenteredLegCost (M * infraredScale D.shell j) (infraredScale D.shell j) (α i) (l i) *
        item5CenteredLegCost (M * infraredScale D.shell j) (infraredScale D.shell j) (β i) (m i) =
        d * C i := by
    change d * c₁ / s * item5CenteredLegCost (M * s) s (α i) (l i) *
      item5CenteredLegCost (M * s) s (β i) (m i) = d * C i
    simp only [C, mul_div_assoc, mul_assoc]
  have h := X.relativePairing_pinnedLine_of_budget Y j hXY (α i) (β i) haxes (l i) (m i) (u i) (v i)
  dsimp only at h
  by_cases hrev : rev i = true
  · simpa only [line, w, left, right, hrev, ite_true, eqCap] using h.2
  · simpa only [line, w, left, right, ite_eq_right hrev, eqCap] using h.1

end TiltedIsing.Impl.RG.Packet3
