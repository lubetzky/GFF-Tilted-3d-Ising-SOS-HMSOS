-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneChildCompensatorMass
import TiltedIsing.Impl.RG.JetKernelLocalSupport

/-! # The degree-radius payment of the actual quadratic compensator -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge
open scoped ENNReal

/-- The prescribed plane compensator has a quadratic degree only. -/
theorem physicalT3_uvPlaneCompensator_value_eq_zero_of_ne_two
    (p : Fin 2 → ℝ × ℝ) (y : PhysicalChartParameter)
    (s : ℝ) (m : ℕ) (hm : m ≠ 2) (a : Fin m → JetLeg) (x : Fin m → ℤ × ℤ) :
    (JetKernel.localize p s (coefficientRgCompensatingJet y)).value m a x = 0 := by
  simp [JetKernel.localize, JetKernel.add, JetKernel.finSum,
    jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite, coefficientRgCompensatingJet, hm]

/-- Multiplying the individual compensator by the common child radius
costs only its degree-two contribution at the same literal pin. -/
theorem physicalT3_uvPlaneCompensator_degreeRadiusMass_le
    (p : Fin 2 → ℝ × ℝ) (y : PhysicalChartParameter)
    {m : ℕ} (pivot : Fin m) (pin : ℤ × ℤ) (κ : ℝ) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    let l := coefficientRgCompensatingJet y
    let J := JetKernel.localize p s l
    (∑' v : {v : Fin m → JetLeg × (ℤ × ℤ) // (v pivot).2 = pin},
      ENNReal.ofReal (t^m) * (ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ v.val)) *
        ENNReal.ofReal (jetPositionWeight κ s (Prod.snd ∘ v.val)) *
          ‖J.value m (Prod.fst ∘ v.val) (Prod.snd ∘ v.val)‖ₑ)) ≤
      if m = 2 then ENNReal.ofReal (t^2) * ENNReal.ofReal (14 * s * (l.magnitude : ℝ)) else 0 := by
  intro l J
  by_cases hm : m = 2
  · subst m
    rw [ite_eq_left rfl, ENNReal.tsum_mul_left]
    apply mul_le_mul' le_rfl
    convert physicalT3_uvPlaneCompensator_pinnedMass_le p y pivot pin κ hs using 1
    apply tsum_congr
    intro v
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ ‖J.value 2 (Prod.fst ∘ v.val) (Prod.snd ∘ v.val)‖ *
        s ^ jetWordOrder (Prod.fst ∘ v.val)),
      ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
    ac_rfl
  · simp only [ite_eq_right hm, J, l, physicalT3_uvPlaneCompensator_value_eq_zero_of_ne_two p y s
      m hm, enorm_zero, mul_zero, tsum_zero, le_refl]

end TiltedIsing.Impl.RG.Packet3
