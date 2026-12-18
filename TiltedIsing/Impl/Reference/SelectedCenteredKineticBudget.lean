-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredKineticRestoration
import TiltedIsing.Impl.RG.ReferenceUVSteinerWeight
import Mathlib.Tactic

/-! # Weighted input size of the transported kinetic subtraction -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

private theorem torusProbeKernel_const_mul (c T : ℝ) (a : ℂ) (m : ℝ × ℝ → ℂ) (y : ℝ × ℝ) :
    torusProbeKernel c T (fun q => a * m q) y = a * torusProbeKernel c T m y := by
  unfold torusProbeKernel
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

private theorem fieldAreaNormalization (P : GMT20Parameters) {s : ℝ} (hs : 0 < s) :
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    a^2 * (s : ℂ)^3 = (P.sqrtDisc : ℂ)⁻¹ := by
  intro a
  have hD := P.sqrtDisc_pos
  have hsq : (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)^2 = (s : ℂ)^3 * P.sqrtDisc := by
    exact_mod_cast Real.sq_sqrt (mul_nonneg (pow_nonneg hs.le 3) hD.le)
  dsimp only [a]
  rw [inv_pow, hsq, mul_inv_rev]
  field_simp [Complex.ofReal_ne_zero.mpr hs.ne', Complex.ofReal_ne_zero.mpr hD.ne']

/-- The kinetic coefficient on the C.3 restart carrier has the
weight of one quadratic ordinary input in the outgoing shell units.
The inverse signed field conversion cancels the discriminant in the
position-kernel bound (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem nativeCenteredC3KineticCoefficient_weightedMass (Q : GMT20Parameters) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
      ∀ (P : GMT20Parameters), P.chi = Q.chi →
      ∀ (s T : ℝ), 0 < s → 0 < T → ∀ (j : ℕ) (z : ℂ) (w : ℤˣ),
        let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
        let t := (2 : ℝ) / (2 : ℝ)^j
        let μ := nativeCenteredC3KineticCoefficient P s T j z a w
        (∫⁻ x, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
          (t • (x (.inl 0) - x (.inl 1))) 0) ∂μ.variation) ≤
            ENNReal.ofReal (C * ‖z‖ * t) := by
  obtain ⟨C, κ, hC, hκ, H⟩ := nativeCenteredKinetic_weightedMass_and_limit Q
  refine ⟨C, κ, hC, hκ, ?_⟩
  intro P hχ s T hs hT j z w a t μ
  let W (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :=
    ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • (x (.inl 0) - x (.inl 1))) 0)
  have hW : Measurable W := by
    unfold W referenceUV_steinerEdgeWeight
    fun_prop
  let m := nativeCenteredKineticSymbol P 2 j z w
  let b := (P.sqrtDisc : ℂ)⁻¹
  have hμ : μ = pinnedKineticCoefficient 4 T (fun q => b * m q) := by
    unfold μ nativeCenteredC3KineticCoefficient b m
    rw [show a^2 * (s : ℂ)^3 = (P.sqrtDisc : ℂ)⁻¹ from fieldAreaNormalization P hs]
  have hD := P.sqrtDisc_pos
  have hb : ‖b‖ = P.sqrtDisc⁻¹ := by
    simp [b, abs_of_pos hD]
  change (∫⁻ x, W x ∂μ.variation) ≤ _
  rw [hμ]
  refine (pinnedKineticCoefficient_weightedMass_le 4 T _ W hW).trans ?_
  have hpos (y : ℝ × ℝ) :
      W (nativeCenteredKineticPositions y) =
        ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • y) 0) := by
    simp [W, nativeCenteredKineticPositions]
  let E (y : ℝ × ℝ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • y) 0)
  let cell := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (T/2))
  have hk :
      (∫⁻ y, W (nativeCenteredKineticPositions y) *
        ‖torusProbeKernel 4 T (fun q => b * m q) y‖ₑ ∂cell) =
      ‖b‖ₑ * ∫⁻ y, E y * ‖torusProbeKernel 4 T m y‖ₑ ∂cell := by
    rw [← lintegral_const_mul' _ _ enorm_ne_top]
    apply lintegral_congr
    intro y
    rw [hpos, torusProbeKernel_const_mul, enorm_mul]
    exact mul_left_comm _ _ _
  change (∫⁻ y, W (nativeCenteredKineticPositions y) *
    ‖torusProbeKernel 4 T (fun q => b * m q) y‖ₑ ∂cell) ≤ _
  rw [hk]
  have hraw := (H P hχ (c := 2) (by norm_num) j z w).1 T hT
  have hh : (∫⁻ y, E y * ‖torusProbeKernel 4 T m y‖ₑ ∂cell) ≤
      ENNReal.ofReal (C * ‖z‖ * P.sqrtDisc * t) := by
    simpa only [E, m, t, cell, show (2 : ℝ) * 2 = 4 by norm_num] using hraw
  refine (mul_le_mul' (le_refl ‖b‖ₑ) hh).trans_eq ?_
  rw [← ofReal_norm, hb, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp [hD.ne']

end TiltedIsing.Impl.Reference.Packet7R1
