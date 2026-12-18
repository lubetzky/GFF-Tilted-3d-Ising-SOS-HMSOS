-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksLineWeight
import TiltedIsing.Impl.RG.CoefficientRgCanonicalSmoothImages
import Mathlib.Tactic

/-! # Summable support-edge majorant for the fixed-scale covariance correction -/

public section

namespace TiltedIsing.Impl.RG.P188

open scoped ENNReal

/-- Leave half the decay of each correction line in the support-edge
kernel. Reflected field coordinates preserve the shell weight. -/
theorem correctionSupportLine_le_of_pointwise {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) {a κ s Co : ℝ}
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hCo : 0 ≤ Co)
    (hrate : 2 * a * Real.sqrt (Real.sqrt 2) ≤ (κ / 2) * Real.sqrt s)
    (hpoint : ∀ u v : JetLeg × (ℤ × ℤ),
      ‖g.value u v‖ * jetKernelOneStepLineWeight κ s (u.2 - v.2) ≤
        Co * s ^ (1 + (u.1.2.order + v.1.2.order)))
    (x y : FieldOccurrence) (l m : JetLeg) :
    ‖g.value (l, -x.2) (m, -y.2)‖ * Real.exp (2*a*occurrenceEdgeCost x y) ≤
      Co * s * Real.exp (2*a) * jetKernelOneStepLineWeight (-(κ/2)) s (x.2 - y.2) := by
  have h := hpoint (l, -x.2) (m, -y.2)
  change _ * jetKernelOneStepLineWeight κ s (-x.2 - -y.2) ≤
    Co * s ^ (1 + (l.2.order + m.2.order)) at h
  rw [show -x.2 - -y.2 = -(x.2 - y.2) by abel, jetKernelOneStepLineWeight_neg] at h
  have hpow : s ^ (1 + (l.2.order + m.2.order)) ≤ s := by
    rw [pow_add, pow_one]
    exact mul_le_of_le_one_right hs (pow_le_one₀ hs hs₁)
  have hsplit : jetKernelOneStepLineWeight (κ/2) s (x.2 - y.2) =
      jetKernelOneStepLineWeight κ s (x.2 - y.2) *
        jetKernelOneStepLineWeight (-(κ/2)) s (x.2 - y.2) := by
    unfold jetKernelOneStepLineWeight
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ ‖g.value (l, -x.2) (m, -y.2)‖ *
        (Real.exp (2*a) * jetKernelOneStepLineWeight (κ/2) s (x.2 - y.2)) :=
      mul_le_mul_of_nonneg_left
        (supportEdgeWeight_le_correctionLineWeight a (κ/2) s ha hs hrate x y) (norm_nonneg _)
    _ = (‖g.value (l, -x.2) (m, -y.2)‖ *
        jetKernelOneStepLineWeight κ s (x.2 - y.2)) *
        (Real.exp (2*a) * jetKernelOneStepLineWeight (-(κ/2)) s (x.2 - y.2)) := by
      rw [hsplit]
      ring
    _ ≤ _ := by
      rw [mul_assoc (Co * s)]
      exact mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left hpow hCo))
        (by unfold jetKernelOneStepLineWeight; positivity)

private theorem correctionLineWeight_summable {κ s : ℝ} (hκ : 0 < κ) (hs : 0 < s) :
    Summable (jetKernelOneStepLineWeight (-κ) s) := by
  classical
  let f (n : Fin 2 → ℤ) :=
    Real.exp (-κ * Real.sqrt (s * max |(n 0 : ℝ)| |(n 1 : ℝ)|))
  obtain ⟨_, _, h⟩ := coefficientRgSmoothImageEnvelope_tsum_le hκ hs
  have h₀ : Summable (fun n : {n : Fin 2 → ℤ // n ≠ 0} => f n.val) := (h s le_rfl).1
  have h₁ : Summable (({n : Fin 2 → ℤ | n ≠ 0} : Set (Fin 2 → ℤ)).indicator f) :=
    summable_subtype_iff_indicator.mp h₀
  have hz : Summable (({0} : Set (Fin 2 → ℤ)).indicator f) :=
    summable_subtype_iff_indicator.mp ((Set.finite_singleton 0).summable f)
  have hf : Summable f := (h₁.add hz).congr fun n => by
    by_cases hn : n = 0 <;> simp [hn]
  apply (finTwoArrowEquiv ℤ).summable_iff.mp
  exact hf.congr fun n => by
    rfl

/-- The support-edge kernel has the same finite row sum at every
anchor. The four field labels are counted in the row sum. -/
theorem correctionSupportLine_row_ne_top {κ s C : ℝ} (hκ : 0 < κ) (hs : 0 < s)
    (x : FieldOccurrence) :
    (∑' y : FieldOccurrence, ENNReal.ofReal
      (C * jetKernelOneStepLineWeight (-κ) s (x.2 - y.2))) ≠ ⊤ := by
  let f (z : ℤ × ℤ) := C * jetKernelOneStepLineWeight (-κ) s z
  have hf : Summable f := (correctionLineWeight_summable hκ hs).mul_left C
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) := (Equiv.subRight x.2).trans (Equiv.neg _)
  change (∑' y : FieldOccurrence, ENNReal.ofReal (f (x.2 - y.2))) ≠ ⊤
  rw [ENNReal.tsum_prod']
  have hrow :
      (∑' z : ℤ × ℤ, ENNReal.ofReal (f (x.2 - z))) =
        ∑' z : ℤ × ℤ, ENNReal.ofReal (f z) := by
    simpa [e, Function.comp_def] using e.tsum_eq (fun z => ENNReal.ofReal (f z))
  simp only [hrow, tsum_fintype, Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
  exact ENNReal.mul_ne_top (by norm_num) hf.tsum_ofReal_ne_top

end TiltedIsing.Impl.RG.P188
