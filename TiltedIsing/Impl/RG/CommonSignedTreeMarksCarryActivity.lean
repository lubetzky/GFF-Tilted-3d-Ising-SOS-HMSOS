-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPatternActivity
import TiltedIsing.Impl.RG.CommonSignedTreeMarksSourceMultiplicity
import Mathlib.Tactic

/-! # The carry term in the physical correction estimate -/

public section

namespace TiltedIsing.Impl.RG.P188

open Packet3
open scoped BigOperators ENNReal NNReal

/-- The absolute carry of the actual ordered field roots is the
unweighted single-child pattern activity. The equality includes the
empty source word and coincident source labels. -/
theorem correctionCarry_eq_patternMass
    {F : Weak51.Family} {β ξ η d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (ξ,η) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (a c : Pos) {ρ R : ℝ≥0}
    (hR : 0 < R) (hW : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight R < ⊤)
    (root : FieldOccurrence) :
    (∑' (n : ℕ) (z : Fin n → JetLeg × Pt) (m : ℕ) (e : Fin m → CoefficientRgEdge),
      let S := correctionPatternSupport ⟨n, z, counts e⟩
      if root ∈ S then ENNReal.ofReal
        (‖input T (List.ofFn e) n (fun j => (z j).1) (fun j => (z j).2)‖ *
          (c.val^n / n.factorial) * (ρ : ℝ)^m * Real.exp (a.val * anchoredTreeLength S)) else 0) =
    ∑' p : CorrectionPattern, if root ∈ correctionPatternSupport p then
      correctionPatternActivity T a c ρ p else 0 := by
  classical
  have hc : 0 < c.val := c.property
  let M (p : CorrectionPattern) :=
    if root ∈ correctionPatternSupport p then correctionPatternActivity T a c ρ p else 0
  have hrow (n : ℕ) (z : Fin n → JetLeg × Pt) (m : ℕ) (e : Fin m → CoefficientRgEdge) :
      let S := correctionPatternSupport ⟨n, z, counts e⟩
      (if root ∈ S then ENNReal.ofReal
        (‖input T (List.ofFn e) n (fun j => (z j).1) (fun j => (z j).2)‖ *
          (c.val^n / n.factorial) * (ρ : ℝ)^m * Real.exp (a.val * anchoredTreeLength S)) else 0) =
      ENNReal.ofReal ((∏ b ∈ (counts e).support, (((counts e b).factorial : ℝ))) /
        (m.factorial : ℝ)) * M ⟨n, z, counts e⟩ := by
    dsimp only
    have hcount : counts (List.ofFn e).get = counts e := by simp only [counts, List.ofFn_get]
    have hfactor : sourceWordFactor (List.ofFn e).get =
        (∏ b ∈ (counts e).support, (((counts e b).factorial : ℂ))) / (m.factorial : ℂ) := by
      rw [sourceWordFactor, hcount, List.length_ofFn]
    rw [input_eq_correctionChildCoefficient T T.spatialWeight T.fieldWeight R hR hW,
      hcount, hfactor]
    by_cases hr : root ∈ correctionPatternSupport ⟨n, z, counts e⟩
    · simp only [M, if_pos hr, correctionPatternActivity, norm_mul,
        norm_div, norm_prod, Complex.norm_natCast]
      have hd : firstBulkSourceDegree (counts e) = m := counts_degree e
      rw [hd, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    · simp [M, hr]
  simp_rw [hrow]
  rw [ENNReal.tsum_sigma' M]
  apply tsum_congr
  intro n
  refine (tsum_congr fun z => ?_).trans
    (ENNReal.tsum_prod' (f := fun z : (Fin n → JetLeg × Pt) × FirstBulkSourceMultiIndex =>
      M ⟨n, z.1, z.2⟩)).symm
  calc
    _ = ∑' m : ℕ, ∑' μ : FirstBulkSourceMultiIndex,
        if μ.sum (fun _ k => k) = m then M ⟨n, z, μ⟩ else 0 := by
      apply tsum_congr
      intro m
      exact tsum_sourceMultiplicity_factorial m (fun μ => M ⟨n, z, μ⟩)
    _ = _ := by
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro μ
      rw [tsum_eq_single (μ.sum fun _ k => k) (fun m hm => by simp [Ne.symm hm])]
      simp

end TiltedIsing.Impl.RG.P188
