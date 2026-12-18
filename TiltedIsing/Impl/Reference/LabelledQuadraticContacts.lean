-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledContacts
import Mathlib.Tactic

/-! # Quadratic contact errors in the labelled comparison norm -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- In the ordinary quadratic sector the finite-to-limiting contact
difference costs one inverse engineering radius. At a fixed depth
this factor is independent of the period. -/
theorem ordinaryJetMass_quadratic_contact_error
    (T κ ρ s r : ℝ) [Fact (0 < r*T)] (hs : 0 < s) (a b : ℂ) :
    ordinaryJetMass (f := 2) T κ ρ s r (fun _ => []) (VectorMeasure.dirac 0 (a-b)) =
      ENNReal.ofReal (ρ^2/s) * ‖a-b‖ₑ := by
  rw [← nativeJetMass_zeroSources, nativeJetMass_dirac_contact (by infer_instance)]
  congr 2
  simp only [ordinaryJetOrder, List.length_nil, Finset.sum_const_zero, Nat.add_zero,
    pow_zero, mul_one, Real.sq_sqrt hs.le]
  field_simp

/-- The kinetic contact already carries one unit derivative. Its finite
error is marginal in the engineering weight at any depth. -/
theorem ordinaryJetMass_kinetic_contact_error
    (T κ ρ s r : ℝ) [Fact (0 < r*T)] (hs : 0 < s)
    (dirs : Fin 2 → List (Fin 2)) (hd : ordinaryJetOrder dirs = 1) (a b : ℂ) :
    ordinaryJetMass T κ ρ s r dirs (VectorMeasure.dirac 0 (a-b)) =
      ENNReal.ofReal (ρ^2) * ‖a-b‖ₑ := by
  rw [← nativeJetMass_zeroSources, nativeJetMass_dirac_contact (by infer_instance)]
  congr 2
  rw [hd, Nat.add_zero, pow_one, Real.sq_sqrt hs.le]
  field_simp

end TiltedIsing.Impl.Reference.Packet7R1
