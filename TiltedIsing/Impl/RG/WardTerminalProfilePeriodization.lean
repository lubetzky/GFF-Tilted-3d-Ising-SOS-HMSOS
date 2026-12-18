-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumTorusLine
import TiltedIsing.Impl.RG.ReferenceUVTorusCellLift
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1

/-- The unoriented area integral of a periodic test is bounded by the
area integral of the absolute plane profile. The identity on the
fundamental square is sufficient for this estimate. -/
theorem wardTerminal_periodizedProfile_lintegral_le
    (T : ℝ) (hT : 0 < T) [Fact (0 < T)]
    (J : ReferenceUVSquareTorus T → ℂ) (F : ℝ × ℝ → ℂ)
    (hF : Measurable F)
    (hJ : ∀ p, J p = ∑' n : ℤ × ℤ,
      F (referenceUV_squareCellLift T p + (T*(n.1 : ℝ), T*(n.2 : ℝ)))) :
    (∫⁻ p, ‖J p‖ₑ) ≤ ∫⁻ x, ‖F x‖ₑ := by
  let M (x : ℝ × ℝ) := ∑' n : ℤ × ℤ, ‖F (x + (T*(n.1 : ℝ), T*(n.2 : ℝ)))‖ₑ
  have hM : Measurable M := Measurable.ennreal_tsum fun n =>
    (hF.comp (measurable_id.add measurable_const)).enorm
  calc
    _ ≤ ∫⁻ p, M (referenceUV_squareCellLift T p) := by
      apply lintegral_mono
      intro p
      change ‖J p‖ₑ ≤ M (referenceUV_squareCellLift T p)
      rw [hJ p]
      exact enorm_tsum_le_tsum_enorm
    _ = ∫⁻ x in Metric.closedBall (0 : ℝ × ℝ) (T/2), M x :=
      (referenceUV_squareCellLift_preserving T).lintegral_comp hM
    _ = _ := lintegral_square_images_eq T hT (fun x => ‖F x‖ₑ) hF.enorm

end TiltedIsing.Impl.RG.Weak51.WardMerger
