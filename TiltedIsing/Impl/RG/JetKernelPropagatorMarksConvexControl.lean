-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksControl
import Mathlib.Tactic

/-! # Uniform shell control along convex interpolation

The proof of Proposition 5.21 [`prop:conditional-beta-comparison`]. The left Gram row is the
unweighted direct sum; the right row carries the coefficients 1-t,t.
Thus the same doubled constants work at every point of the segment.
-/

public section
open Classical
open scoped InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- The complex affine interpolation of two physical shell pairings. -/
@[expose] noncomputable def jetPropagatorMarkConvex
    {p : Fin 2 → ℝ × ℝ} (g₀ g₁ : JetKernelOneStepPairingData p) (z : ℂ) :=
  (g₀.perturb g₀ (-z)).perturb g₁ z

/-- The actual complex affine pencil has coefficients 1-z,z. -/
theorem jetPropagatorMarkConvex_value
    {p : Fin 2 → ℝ × ℝ} (g₀ g₁ : JetKernelOneStepPairingData p) (z : ℂ) (l m) :
    (jetPropagatorMarkConvex g₀ g₁ z).value l m =
      (1 - z) * g₀.value l m + z * g₁.value l m := by
  dsimp [jetPropagatorMarkConvex, JetKernelOneStepPairingData.perturb]
  ring

/-- Convex combinations retain a common weighted summable envelope. -/
theorem jetPropagatorMark_convex_weighted
    {X : Type*} (f g : X → ℂ) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hf : Summable (fun x => ‖f x‖ * w x))
    (hg : Summable (fun x => ‖g x‖ * w x))
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Summable (fun x => ‖(1 - (t : ℂ)) * f x + (t : ℂ) * g x‖ * w x) ∧
    (∑' x, ‖(1 - (t : ℂ)) * f x + (t : ℂ) * g x‖ * w x) ≤
      (1 - t) * (∑' x, ‖f x‖ * w x) + t * (∑' x, ‖g x‖ * w x) := by
  have hnon : 0 ≤ 1 - t := by linarith
  have hb x : ‖(1 - (t : ℂ)) * f x + (t : ℂ) * g x‖ * w x ≤
      (1 - t) * (‖f x‖ * w x) + t * (‖g x‖ * w x) := by
    have hh := mul_le_mul_of_nonneg_right (norm_add_le
      ((1 - (t : ℂ)) * f x) ((t : ℂ) * g x)) (hw x)
    have hnorm1 : ‖1 - (t : ℂ)‖ = 1 - t := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hnon]
    simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht, abs_of_nonneg hnon, hnorm1, add_mul, mul_assoc] using hh
  have hs := (hf.mul_left (1 - t)).add (hg.mul_left t)
  have hm := Summable.of_nonneg_of_le (fun x => mul_nonneg (norm_nonneg _) (hw x)) hb hs
  refine ⟨hm, (hm.tsum_le_tsum hb hs).trans_eq ?_⟩
  rw [Summable.tsum_add (hf.mul_left (1 - t)) (hg.mul_left t), tsum_mul_left, tsum_mul_left]

/-- The entire real segment has one primitive shell certificate, with
constants independent of the interpolation point. -/
@[expose] noncomputable def JetKernelTreeShellControl.convex
    {p : Fin 2 → ℝ × ℝ} {g₀ g₁ : JetKernelOneStepPairingData p}
    {κ s c₁ cΓ : ℝ} (S₀ : JetKernelTreeShellControl g₀ κ s c₁ cΓ)
    (S₁ : JetKernelTreeShellControl g₁ κ s c₁ cΓ)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    JetKernelTreeShellControl (jetPropagatorMarkConvex g₀ g₁ (t : ℂ)) κ s (2 * c₁) (2 * cΓ) := by
  letI := S₀.normedGroup
  letI := S₀.innerSpace
  letI := S₁.normedGroup
  letI := S₁.innerSpace
  have hnorm : ‖(t : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  have hnorm' : ‖(1 - (t : ℂ))‖ ≤ 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ 1 - t)]
    linarith
  have hB l : ‖(1 - (t : ℂ)) • S₀.right l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order :=
    by
      apply le_trans ?_ (S₀.right_bound l)
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) hnorm'
  have hn l := jetPropagatorMark_norms 1 (cΓ * s) (s ^ l.1.2.order) (by norm_num)
    (mul_nonneg S₀.gram_pos.le S₀.scale_pos.le) (pow_nonneg S₀.scale_pos.le _)
    (t : ℂ) (by simpa using hnorm) (S₀.left l) ((1 - (t : ℂ)) • S₀.right l)
    (S₁.left l) (S₁.right l) (S₀.left_bound l) (hB l)
    (by simpa only [one_mul] using S₁.left_bound l)
    (by simpa only [one_mul] using S₁.right_bound l)
  refine {
    gramSpace := WithLp 2 (S₀.gramSpace × S₁.gramSpace)
    left := fun l => jetPropagatorMarkRow 1 (S₀.left l) (S₁.left l)
    right := fun l => jetPropagatorMarkColumn 1 (t : ℂ) ((1 - (t : ℂ)) • S₀.right l) (S₁.right l)
    kappa_nonneg := S₀.kappa_nonneg
    scale_pos := S₀.scale_pos
    line_pos := by linarith [S₀.line_pos]
    gram_pos := by linarith [S₀.gram_pos]
    gram := ?_
    left_bound := fun l => by simpa only [mul_assoc] using (hn l).1
    right_bound := fun l => by simpa only [mul_assoc] using (hn l).2
    line_summable := ?_
    line_bound := ?_ }
  · intro l m
    rw [jetPropagatorMark_inner 1 (by norm_num), inner_smul_right, ← S₀.gram, ← S₁.gram]
    exact jetPropagatorMarkConvex_value g₀ g₁ (t : ℂ) l m
  · intro l m
    simpa only [jetPropagatorMarkConvex_value] using
      (jetPropagatorMark_convex_weighted (fun x => g₀.value (l,x) (m,0))
        (fun x => g₁.value (l,x) (m,0)) (jetKernelOneStepLineWeight κ s)
        (fun x => by unfold jetKernelOneStepLineWeight; positivity)
        (S₀.line_summable l m) (S₁.line_summable l m) t ht ht1).1
  · intro l m
    have hh := (jetPropagatorMark_convex_weighted (fun x => g₀.value (l,x) (m,0))
      (fun x => g₁.value (l,x) (m,0)) (jetKernelOneStepLineWeight κ s)
      (fun x => by unfold jetKernelOneStepLineWeight; positivity)
      (S₀.line_summable l m) (S₁.line_summable l m) t ht ht1).2
    simp only [jetPropagatorMarkConvex_value]
    apply hh.trans
    have h0 := mul_le_mul_of_nonneg_left (S₀.line_bound l m) (by linarith : 0 ≤ 1 - t)
    have h1 := mul_le_mul_of_nonneg_left (S₁.line_bound l m) ht
    have hp : 0 ≤ c₁ * s ^ (l.2.order + m.2.order) / s := by positivity [S₀.line_pos, S₀.scale_pos]
    calc
      _ ≤ (1 - t) * (c₁ * s ^ (l.2.order + m.2.order) / s) +
          t * (c₁ * s ^ (l.2.order + m.2.order) / s) := add_le_add h0 h1
      _ = c₁ * s ^ (l.2.order + m.2.order) / s := by ring
      _ ≤ 2 * (c₁ * s ^ (l.2.order + m.2.order) / s) := by linarith
      _ = _ := by ring

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetPropagatorMarkConvex_value`

```lean
theorem jetPropagatorMarkConvex_value
 {p: Fin 2 → ℝ × ℝ} (g₀ g₁ : JetKernelOneStepPairingData p) (z: ℂ) (l m):
 (jetPropagatorMarkConvex g₀ g₁ z).value l m =
 (1 - z) * g₀.value l m + z * g₁.value l m
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMark_convex_weighted`

```lean
theorem jetPropagatorMark_convex_weighted
 {X: Type*} (f g: X → ℂ) (w: X → ℝ) (hw: ∀ x, 0 ≤ w x)
 (hf: Summable (fun x => ‖f x‖ * w x))
 (hg: Summable (fun x => ‖g x‖ * w x))
 (t: ℝ) (ht: 0 ≤ t) (ht1 : t ≤ 1):
 Summable (fun x => ‖(1 - (t: ℂ)) * f x + (t: ℂ) * g x‖ * w x) ∧
 (∑' x, ‖(1 - (t: ℂ)) * f x + (t: ℂ) * g x‖ * w x) ≤
 (1 - t) * (∑' x, ‖f x‖ * w x) + t * (∑' x, ‖g x‖ * w x)
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
-/
