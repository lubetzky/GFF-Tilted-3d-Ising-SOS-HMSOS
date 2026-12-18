-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeShellControl
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksGram
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksShell
import Mathlib.Tactic

/-!
# Primitive control of a perturbed shell

The proof of Proposition 5.21 [`prop:conditional-beta-comparison`]. The complete shell record,
including its Gram realization, is constructed from the two original
records. Thus normal tree expansion theorems apply throughout the
closed complex disc without any extra contraction or summability premise.
-/

public section
open scoped InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- The direct sum represents the pencil with doubled constants.
Only the original differentiated (G1)–(G2) data are fields of S and T. -/
@[expose] noncomputable def JetKernelTreeShellControl.perturb
    {p : Fin 2 → ℝ × ℝ} {g δg : JetKernelOneStepPairingData p}
    {κ s c₁ cΓ d : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (T : JetKernelTreeShellControl δg κ s (d * c₁) (d * cΓ))
    (hd : 0 < d) (θ : ℂ) (hθ : ‖θ‖ ≤ d⁻¹) :
    JetKernelTreeShellControl (g.perturb δg θ) κ s (2 * c₁) (2 * cΓ) := by
  letI := S.normedGroup
  letI := S.innerSpace
  letI := T.normedGroup
  letI := T.innerSpace
  refine {
    gramSpace := WithLp 2 (S.gramSpace × T.gramSpace)
    left := fun l => jetPropagatorMarkRow d (S.left l) (T.left l)
    right := fun l => jetPropagatorMarkColumn d θ (S.right l) (T.right l)
    kappa_nonneg := S.kappa_nonneg
    scale_pos := S.scale_pos
    line_pos := by linarith [S.line_pos]
    gram_pos := by linarith [S.gram_pos]
    gram := ?_
    left_bound := ?_
    right_bound := ?_
    line_summable := ?_
    line_bound := ?_ }
  · intro l m
    change g.value l m + θ * δg.value l m = _
    rw [jetPropagatorMark_inner d hd, S.gram, T.gram]
  · intro l
    have h := jetPropagatorMark_norms d (cΓ * s) (s ^ l.1.2.order) hd
      (mul_nonneg S.gram_pos.le S.scale_pos.le) (pow_nonneg S.scale_pos.le _)
      θ hθ (S.left l) (S.right l) (T.left l) (T.right l)
      (S.left_bound l) (S.right_bound l)
      (by simpa only [mul_assoc] using T.left_bound l)
      (by simpa only [mul_assoc] using T.right_bound l)
    simpa only [mul_assoc] using h.1
  · intro l
    have h := jetPropagatorMark_norms d (cΓ * s) (s ^ l.1.2.order) hd
      (mul_nonneg S.gram_pos.le S.scale_pos.le) (pow_nonneg S.scale_pos.le _)
      θ hθ (S.left l) (S.right l) (T.left l) (T.right l)
      (S.left_bound l) (S.right_bound l)
      (by simpa only [mul_assoc] using T.left_bound l)
      (by simpa only [mul_assoc] using T.right_bound l)
    simpa only [mul_assoc] using h.2
  · intro l m
    exact (jetPropagatorMark_weighted_sum
      (fun x => g.value (l,x) (m,0)) (fun x => δg.value (l,x) (m,0))
      (jetKernelOneStepLineWeight κ s) (fun x => by
        unfold jetKernelOneStepLineWeight; positivity)
      (S.line_summable l m) (T.line_summable l m) θ).1
  · intro l m
    have h := jetPropagatorMark_weighted_sum_le_two
      (fun x => g.value (l,x) (m,0)) (fun x => δg.value (l,x) (m,0))
      (jetKernelOneStepLineWeight κ s) (fun x => by
        unfold jetKernelOneStepLineWeight; positivity)
      (S.line_summable l m) (T.line_summable l m) d
      (c₁ * s ^ (l.2.order + m.2.order) / s) hd
      (by positivity [S.line_pos, S.scale_pos]) (S.line_bound l m)
      (by simpa only [mul_assoc, mul_div_assoc] using T.line_bound l m) θ hθ
    simpa only [JetKernelOneStepPairingData.perturb, mul_assoc, mul_div_assoc] using h.2

end TiltedIsing.Impl.RG

/-!
## Verbatim statement

```lean
noncomputable def JetKernelTreeShellControl.perturb
 {p: Fin 2 → ℝ × ℝ} {g δg: JetKernelOneStepPairingData p}
 {κ s c₁ cΓ d: ℝ}
 (S: JetKernelTreeShellControl g κ s c₁ cΓ)
 (T: JetKernelTreeShellControl δg κ s (d * c₁) (d * cΓ))
 (hd: 0 < d) (θ : ℂ) (hθ : ‖θ‖ ≤ d⁻¹):
 JetKernelTreeShellControl (g.perturb δg θ) κ s (2 * c₁) (2 * cΓ)
```

* Pairings and shell parameters: the implicit binders.
* Original and relative-difference differentiated Gram/line bounds: S and T.
* Positive relative size and closed complex disc: hd and hθ.
* Conclusion: the full primitive shell record with exactly doubled constants.
* Constant scope: no scale, degree, range or theta dependence is added.
* Source mapping: the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]. This is its
 primitive-shell ingredient, not a completed source node.
-/
