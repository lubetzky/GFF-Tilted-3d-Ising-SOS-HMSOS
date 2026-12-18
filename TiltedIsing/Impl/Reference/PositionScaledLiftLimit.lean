-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SquareChartCoherentLift
import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledContactSigns

/-! # The coherent Taylor lift at large period -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- On each fixed tuple, the coherent lift used by the first-order trim
eventually has the plane displacement and unit image sign. The bound
holds for every lift meeting the scaled reserve used in the trim. -/
theorem eventually_scaledCoherentLift_eq_reanchor
    {f m : ℕ} (x : (Fin f ⊕ Fin m) → ℝ × ℝ) (pin : Fin f ⊕ Fin m) (r : ℝ) (hr : 0 < r) :
    ∀ᶠ T : ℝ in atTop, ∀ [Fact (0 < T)] [Fact (0 < r*T)] (u : (Fin f ⊕ Fin m) → ℝ × ℝ),
      u pin = 0 →
      (∀ i, referenceUV_toSquareTorus T (u i) = referenceUV_relativeTorusPositions T pin x i) →
      referenceUV_steinerLength (Finset.univ.image (r • u)) ≤
        referenceUV_steinerLength (Finset.univ.image
          (referenceUV_relativeTorusPositions (r*T) pin (r • x))) + 1 →
      u = referenceUV_reanchor pin x ∧
        referenceUV_liftSign (fun i => referenceUV_liftImageIndex T (x i - x pin) (u i)) = 1 := by
  have hPeriod : Tendsto (fun T : ℝ => r * T) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hr).2 tendsto_id
  filter_upwards [hPeriod.eventually (eventually_coherentLift_image_eq_zero
    (r • x) pin (show (0 : ℝ) ≤ 1 by norm_num))] with T hT hPos hScale u hpin hquot hlen
  have hquot' (i : Fin f ⊕ Fin m) : referenceUV_toSquareTorus (r*T) ((r • u) i) =
      referenceUV_relativeTorusPositions (r*T) pin (r • x) i := by
    let n := referenceUV_liftImageIndex T (x i - x pin) (u i)
    have he : u i = (x i - x pin) + referenceUV_imageDisplacement T n :=
      referenceUV_add_image_of_quotient_eq T _ _ (hquot i)
    have hImage : r • referenceUV_imageDisplacement T n =
        referenceUV_imageDisplacement (r*T) n := by
      apply Prod.ext <;> simp [referenceUV_imageDisplacement, mul_assoc]
    change referenceUV_toSquareTorus (r*T) (r • u i) =
      referenceUV_toSquareTorus (r*T) (r • x i - r • x pin)
    rw [he, smul_add, hImage, referenceUV_toSquareTorus_add_image, smul_sub]
  have hZero := hT (r • u) (by simp [hpin]) hquot' hlen
  have hu : u = referenceUV_reanchor pin x := by
    funext i
    have he := referenceUV_add_image_of_quotient_eq (r*T) _ _ (hquot' i)
    have hImageZero : referenceUV_imageDisplacement (r*T) 0 = 0 := by
      ext <;> simp [referenceUV_imageDisplacement]
    rw [hZero i, hImageZero, add_zero] at he
    have hCompare : r • u i = r • (x i - x pin) := by
      simpa only [Pi.smul_apply, smul_sub] using he
    have := congrArg (fun z : ℝ × ℝ => r⁻¹ • z) hCompare
    simpa [referenceUV_reanchor, smul_smul, hr.ne'] using this
  refine ⟨hu, ?_⟩
  rw [hu]
  simp [referenceUV_reanchor, referenceUV_liftImageIndex, referenceUV_liftSign,
    referenceDensityTorusImageSign]

end TiltedIsing.Impl.Reference.Packet7R1
