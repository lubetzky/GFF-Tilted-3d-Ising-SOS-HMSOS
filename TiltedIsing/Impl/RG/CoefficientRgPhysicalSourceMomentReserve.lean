-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceAnchoredMoment
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceAnchoredSpatial
import Mathlib.Tactic

/-! # Paying for the marked displacement in the anchored child mass -/

public section

namespace TiltedIsing.Impl.RG

/-- A reserve in the source-anchored exponent pays for one marked
first moment while preserving the entire base exponent. The mass
factor for a spatial row can therefore be absorbed in the marked
child alone (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceAnchoredAreaWeight_mul_displacement_le
    {n : ℕ} (x : Fin n → ℤ × ℤ) (i : Fin n) (κ : ℝ) {s a : ℝ}
    (hs : 0 ≤ s) (ha : 0 < a) :
    sourceAnchoredAreaWeight κ s 0 x * (s * ‖jetShellSite (x i)‖) ≤
      (2 / a ^ 2) * sourceAnchoredAreaWeight (κ + a * Real.sqrt (Real.sqrt 2)) s 0 x := by
  have hm := sourceShellSite_displacement_mul_exp_le_anchoredWeight x i
    (c := 0) le_rfl ha hs
  simp only [zero_mul, Real.exp_zero, mul_one, zero_add] at hm
  apply (mul_le_mul_of_nonneg_left hm ?_).trans_eq
  · unfold sourceAnchoredAreaWeight jetPositionWeight
    rw [add_mul, Real.exp_add]
    ring
  · unfold sourceAnchoredAreaWeight jetPositionWeight
    positivity

/-- On the physical external cutoff the retained phase after centering
can be absorbed in the same anchored exponent reserve. Both legs keep
their original labels and each first moment is charged only once
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceAnchoredAreaWeight_mul_retainedPhase_le_of_externalCutoff
    (D : AdaptedInfraredCutoffData) (j : ℕ) (p q : ℂ)
    {n : ℕ} (x : Fin n → ℤ × ℤ) (i k : Fin n) (κ : ℝ) {a : ℝ} (ha : 0 < a)
    (hp : jetAdaptedExternalCutoff D j (p.re, p.im) ≠ 0)
    (hq : jetAdaptedExternalCutoff D j (q.re, q.im) ≠ 0) :
    let s := infraredScale D.shell j
    sourceAnchoredAreaWeight κ s 0 x *
      ‖Complex.exp (Complex.I *
        ((inner ℝ p (jetShellSite (x i)) - inner ℝ q (jetShellSite (x k)) : ℝ) : ℂ)) - 1‖ ≤
      (16 * ‖jetAdaptedMomentumInverse D‖ / a ^ 2) *
        sourceAnchoredAreaWeight (κ + a * Real.sqrt (Real.sqrt 2)) s 0 x := by
  intro s
  have hs : 0 ≤ s := (show 0 < s by simp [s, infraredScale, D.shell.dStar.property]).le
  have hphase := norm_sourceBilinearRetainedPhase_sub_one_le_of_externalCutoff D j p q
    (x i) (x k) hp hq
  let W := sourceAnchoredAreaWeight κ s 0 x
  let W' := sourceAnchoredAreaWeight (κ + a * Real.sqrt (Real.sqrt 2)) s 0 x
  let L := ‖jetAdaptedMomentumInverse D‖
  have hW : 0 ≤ W := by unfold W sourceAnchoredAreaWeight jetPositionWeight; positivity
  have hi := sourceAnchoredAreaWeight_mul_displacement_le x i κ hs ha
  have hk := sourceAnchoredAreaWeight_mul_displacement_le x k κ hs ha
  apply (mul_le_mul_of_nonneg_left hphase hW).trans
  change W * (L * (4 * s) * (‖jetShellSite (x i)‖ + ‖jetShellSite (x k)‖)) ≤
    16 * L / a ^ 2 * W'
  calc
    _ = (4 * L) * (W * (s * ‖jetShellSite (x i)‖) + W * (s * ‖jetShellSite (x k)‖)) := by
      ring
    _ ≤ (4 * L) * ((2 / a ^ 2) * W' + (2 / a ^ 2) * W') :=
      mul_le_mul_of_nonneg_left (add_le_add hi hk) (by positivity)
    _ = _ := by ring

end TiltedIsing.Impl.RG
