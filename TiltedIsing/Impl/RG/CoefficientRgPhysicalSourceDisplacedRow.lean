-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourcePairingDisplacement
import Mathlib.Tactic

/-! # Selected shell rows with the displacement charged to the source child -/

public section

namespace TiltedIsing.Impl.RG

open scoped ContDiff

/-- The BBF parent coordinate may enter a selected line with either sign.
Translation or reflection of that coordinate preserves its counting sum. -/
theorem sourceShellLine_sum_parentCoord
    (f : ℤ × ℤ → ℝ) (offset : ℤ × ℤ) (reverse : Bool) :
    let row := fun x : ℤ × ℤ => f ((if reverse then -x else x) + offset)
    (Summable row ↔ Summable f) ∧ (∑' x, row x) = ∑' x, f x := by
  cases reverse
  · exact ⟨(Equiv.addRight offset).summable_iff, (Equiv.addRight offset).tsum_eq f⟩
  · let e := (Equiv.neg (ℤ × ℤ)).trans (Equiv.addRight offset)
    exact ⟨e.summable_iff, e.tsum_eq f⟩

/-- The selected line of the physical shell has summable first differences
in the BBF parent coordinate. The row includes the lattice counting
factor and retains the powers of both derivative labels. -/
theorem sourceShellSelectedDisplacedRow_of_rescaledJets
    (D : AdaptedInfraredCutoffData) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (j : ℕ) (G : Fin 2 → ℝ × ℝ → ℂ) (w : Fin 2),
        ContDiff ℝ ∞ (G w) →
        Function.support (G w) ⊆ adaptedInfraredMomentumAnnulus D j →
        ShellRescaledGevreyJets (G w) (infraredScale D.shell j) A B →
        ∀ (m n : JetMultiIndex) {κ : ℝ}, κ ≤ c / 2 →
        ∀ (u offset : ℤ × ℤ) (reverse : Bool),
          let s := infraredScale D.shell j
          let J := jetShellMultiplierJets (fun v => jetShellInverseDensity 1 (G v)) m n w
          let row (t : ℤ × ℤ) :=
            let y := (if reverse then -t else t) + offset
            s ^ 2 * jetKernelOneStepLineWeight κ s y * ‖J (y + u) - J y‖
          Summable row ∧ (∑' t, row t) ≤
            C * s ^ (2 + m.order + n.order) * ‖jetShellSite u‖ *
              Real.exp (c * Real.sqrt (s * ‖jetShellSite u‖)) := by
  obtain ⟨C, c, hC, hc, hdiff⟩ := jetShellMultiplierJets_weightedDifference_of_rescaledJets D A B hA hB
  refine ⟨C, c, hC, hc, ?_⟩
  intro j G w hG hsup hjets m n κ hκc u offset reverse s J row
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  let f (y : ℤ × ℤ) := s ^ 2 * jetKernelOneStepLineWeight κ s y * ‖J (y + u) - J y‖
  let major (y : ℤ × ℤ) :=
    Real.exp ((c / 2) * Real.sqrt (s * momentumNorm (y.1, y.2))) * ‖J (y + u) - J y‖
  have hmajor := hdiff j G w hG hsup hjets m n u
  change Summable major ∧ _ at hmajor
  have hline (y : ℤ × ℤ) :
      jetKernelOneStepLineWeight κ s y ≤
        Real.exp ((c / 2) * Real.sqrt (s * momentumNorm (y.1, y.2))) := by
    apply Real.exp_le_exp.mpr
    refine (mul_le_mul_of_nonneg_right hκc (Real.sqrt_nonneg _)).trans ?_
    apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ hs.le))
      (by positivity)
    change ‖rgIntegerDisplacement y‖ ≤ momentumNorm (rgIntegerDisplacement y)
    exact momentumProductNorm_le _
  have hle (y : ℤ × ℤ) : f y ≤ s ^ 2 * major y := by
    unfold f major
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hline y) (sq_nonneg s))
      (norm_nonneg _)
  have hf : Summable f := (hmajor.1.mul_left _).of_nonneg_of_le
    (fun y => by unfold f jetKernelOneStepLineWeight; positivity) hle
  have hsum := sourceShellLine_sum_parentCoord f offset reverse
  change (Summable row ↔ Summable f) ∧ (∑' t, row t) = ∑' y, f y at hsum
  change Summable row ∧ _
  refine ⟨hsum.1.mpr hf, ?_⟩
  rw [hsum.2]
  have hbound := hf.tsum_le_tsum hle (hmajor.1.mul_left (s ^ 2))
  rw [tsum_mul_left] at hbound
  calc
    _ ≤ s ^ 2 * ∑' y, major y := hbound
    _ ≤ s ^ 2 * (C * s ^ (m.order + n.order) * ‖jetShellSite u‖ *
        Real.exp (c * Real.sqrt (s * ‖jetShellSite u‖))) :=
      mul_le_mul_of_nonneg_left hmajor.2 (sq_nonneg s)
    _ = _ := by
      simp only [Nat.add_assoc, pow_add]
      ring

/-! ## Statement

The weighted line is the first difference of the actual differentiated
shell entry, with the displacement measured within its source child.
Smoothness, annular support and rescaled Gevrey bounds are the physical
shell hypotheses. The constants precede the scale, jet labels, offset and
orientation of the parent coordinate. The conclusion is the selected-row
summability estimate used in the proof of Proposition 5.31 [`prop:source-flow-bound`]. The explicit
displacement cost is bounded uniformly for each unit step of the path.
-/

end TiltedIsing.Impl.RG
