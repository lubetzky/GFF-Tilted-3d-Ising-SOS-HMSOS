-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneShiftBoundaryMass
public import TiltedIsing.Impl.Reference.PositionShellWithContacts
import all TiltedIsing.Impl.Reference.PositionPlaneDiracTrim
import Mathlib.Tactic

/-! # Dyadic transport of the prescribed ordinary contacts -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open MeasureTheory TiltedIsing.Impl.RG

/-- The transport to earlier position units fixes the prescribed ordinary
contact rows at any fixed history value. In these units the quartic
contact has engineering factor one and sits at the coincident point. -/
theorem nativePositionPlanePrescribedOrdinaryContacts_half
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) :
    let U := nativePositionContactAtoms nativePositionLocalWordLabels
      (nativePositionPrescribedContacts D g w j)
    nativePositionPlaneWords_half nativePositionLocalWordLabels U 0 = U 0 := by
  intro U
  funext l
  change ((Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2)) ⊕
    (Fin 4 → Bool × Bool) at l
  cases l with
  | inl l =>
    have hz : U 0 (.inl l) = 0 := by
      change VectorMeasure.dirac 0 (nativePositionPrescribedOrdinaryContacts D g j (.inl l)) = 0
      simp [nativePositionPrescribedOrdinaryContacts]
    unfold nativePositionPlaneWords_half
    rw [hz, VectorMeasure.map_zero, smul_zero]
  | inr l =>
    let X := (Fin 4 ⊕ Fin 0) → ℝ × ℝ
    let c := nativePositionPrescribedOrdinaryContacts D g j (.inr l)
    change ((Real.sqrt (1/2))^4 * (1/2 : ℝ)^(ordinaryJetOrder (fun _ : Fin 4 => []) + 0) /
      (1/2 : ℝ)^2) • ((VectorMeasure.dirac (0 : X) c).map
        (fun x : X => (1/2 : ℝ) • x)) = VectorMeasure.dirac (0 : X) c
    have hFactor : (Real.sqrt (1/2))^4 = (1/2 : ℝ)^2 := by
      rw [show (4 : ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt (by norm_num)]
    rw [map_dirac' _ (by fun_prop : Measurable (fun x : X => (1/2 : ℝ) • x)), smul_zero, hFactor]
    simp only [ordinaryJetOrder, List.length_nil, Finset.sum_const_zero, add_zero, pow_zero, mul_one]
    rw [div_self (by norm_num : ((1/2 : ℝ)^2) ≠ 0), one_smul]

end TiltedIsing.Impl.Reference.Packet7R1
