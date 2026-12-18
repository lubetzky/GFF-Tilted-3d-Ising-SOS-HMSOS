-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledNorm
import Mathlib.Tactic

/-! # Finite and limiting local contacts in the full labelled comparison -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- A coefficient supported at the common contact has spatial weight one.
The engineering weight still records the power of momentum of its jet. -/
theorem nativeJetMass_dirac_contact
    {f m : ℕ} (h : Nonempty (Fin f ⊕ Fin m)) (T κ ρ s r : ℝ) [Fact (0 < r*T)]
    (dirs : Fin f → List (Fin 2)) (a : ℂ) :
    nativeJetMass (m := m) T κ ρ s r dirs (VectorMeasure.dirac 0 a) =
      ENNReal.ofReal (ρ^f * (Real.sqrt s)^f * s^(ordinaryJetOrder dirs+m) / s^2) * ‖a‖ₑ := by
  classical
  letI := h
  let w (x : (Fin f ⊕ Fin m) → ℝ × ℝ) :=
    referenceUV_torusSteinerWeight (r*T) κ (fun i => r • x i)
  have hw : Measurable w :=
    (referenceUV_torusSteinerWeight_measurable (r*T) κ).comp
      (Measurable.of_eval fun i => (measurable_pi_apply i).const_smul r)
  have hw₀ : w 0 = 1 := by
    unfold w referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight
    simp [referenceUV_steinerWeight, referenceUV_steinerLength_singleton, Finset.image_const]
  unfold nativeJetMass
  change _ * (∫⁻ x, w x ∂(VectorMeasure.dirac 0 a).variation) = _
  rw [VectorMeasure.variation_dirac, lintegral_smul_measure, lintegral_dirac' _ hw, hw₀]
  simp [enorm_eq_nnnorm]

/-- In the full labelled norm, the difference of two quartic contact
amplitudes is charged at its marginal engineering dimension, with no
period loss. This is the coefficient bound for retaining the contact
difference in a torus-to-sampled comparison. -/
theorem ordinaryJetMass_quartic_contact_error
    (T κ ρ s r : ℝ) [Fact (0 < r*T)] (hs : 0 < s) (a b : ℂ) :
    ordinaryJetMass (f := 4) T κ ρ s r (fun _ => []) (VectorMeasure.dirac 0 (a - b)) =
      ENNReal.ofReal (ρ^4) * ‖a - b‖ₑ := by
  rw [← nativeJetMass_zeroSources, nativeJetMass_dirac_contact (by infer_instance)]
  congr 2
  simp only [ordinaryJetOrder, List.length_nil, Finset.sum_const_zero, Nat.add_zero,
    pow_zero, mul_one, show (4 : ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt hs.le]
  field_simp

end TiltedIsing.Impl.Reference.Packet7R1
