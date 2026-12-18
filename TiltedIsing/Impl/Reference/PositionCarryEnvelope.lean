-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTorusCarryBudget
public import TiltedIsing.Impl.Reference.PositionPlaneConnectedTrim
import Mathlib.Tactic

/-! # A period-independent envelope for each uncontracted trim block -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The comparison mass of all carry branches from one incoming label
is bounded by the mass of that plane coefficient with a constant
independent of the period and label. -/
theorem NativePositionTrim.carryDifference_mass_le_plane
    {f m : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m dirs) (hf : 0 < f) (hEven : Even f)
    (T κ ρ R : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hκ : 0 < κ) (hρ : 0 ≤ ρ) (hR : 0 < R) (d ζ : ℂ) (hDiv : ‖ζ⁻¹ * d‖ ≤ 2)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] :
    let D (G : NativePositionTrimGeometry) (b : trim.Branch) :=
      (ζ⁻¹ ^ (f/2)) • trim.measure G (d ^ (f/2) • U) b
    (∑' b, nativeJetMass T κ ρ (R/2) (R/2) (trim.directions b)
      (D (nativePositionTrimGeometryT T R hR) b - D nativePositionTrimGeometryP b)) ≤
        32 * (ENNReal.ofReal (nativePositionTorusTrimCost κ) +
          ENNReal.ofReal (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2)) *
        nativeJetPlaneFamilyMass (fun _ : Unit => f) κ ρ R R (fun _ => dirs) (fun _ => U) := by
  intro D
  let F := fun _ : Unit => f
  let dirs₁ := fun _ : Unit => dirs
  let u := fun _ : Unit => U
  let trim₁ := fun _ : Unit => trim
  let CT := ENNReal.ofReal (nativePositionTorusTrimCost κ)
  let CP := ENNReal.ofReal (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2)
  let P := nativeJetPlaneFamilyMass F κ ρ R R dirs₁ u
  let A := D (nativePositionTrimGeometryT T R hR)
  let B := D nativePositionTrimGeometryP
  let : Nonempty (Fin f ⊕ Fin m) := ⟨.inl ⟨0, hf⟩⟩
  have torus_le_plane {J : Type} (dirs' : J → Fin f → List (Fin 2))
      (a : J → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
      (s r : ℝ) [Fact (0 < r*T)] :
      nativeJetFamilyMass (fun _ : J => f) T κ ρ s r dirs' a ≤
        nativeJetPlaneFamilyMass (fun _ : J => f) κ ρ s r dirs' a := by
    have h := nativeJetFamilyMassAt_le_plane (fun _ : J => f) (fun _ => inferInstance)
      T κ ρ s r hκ.le dirs' a
    rwa [nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < r*T)] at h
  have hT := nativePositionTorusCarry_trimmedMass_le trim₁ (fun _ => hf) (fun _ => hEven)
    T κ ρ R hκ hρ hR d ζ hDiv u (fun _ => inferInstance)
  have hT' : (∑' b, nativeJetMass T κ ρ (R/2) (R/2) (trim.directions b) (A b)) ≤ 32*CT*P := by
    replace hT := hT.trans (mul_le_mul' le_rfl (torus_le_plane dirs₁ u R R))
    simp only [nativeJetFamilyMass, ENNReal.tsum_sigma', tsum_fintype (f := fun _ : Unit => _),
      Fintype.sum_unique] at hT
    exact hT
  have hP := nativePositionPlaneCarry_trimmedMass_le trim₁ (fun _ => hf) (fun _ => hEven)
    κ ρ R hκ hρ hR d ζ hDiv u (fun _ => inferInstance)
  have hP' : (∑' b, nativeJetMass T κ ρ (R/2) (R/2) (trim.directions b) (B b)) ≤ 32*CP*P := by
    refine (torus_le_plane trim.directions B (R/2) (R/2)).trans ?_
    simp only [nativeJetPlaneFamilyMass, ENNReal.tsum_sigma', tsum_fintype (f := fun _ : Unit => _),
      Fintype.sum_unique] at hP
    simpa only [P, F, dirs₁, u, CP, B, D, trim₁, nativePositionTrimFamily,
      nativeJetPlaneFamilyMass, tsum_fintype (f := fun _ : Unit => _), Fintype.sum_unique] using hP
  have hDiff (b : trim.Branch) :
      nativeJetMass T κ ρ (R/2) (R/2) (trim.directions b) (A b-B b) ≤
        nativeJetMass T κ ρ (R/2) (R/2) (trim.directions b) (A b) +
          nativeJetMass T κ ρ (R/2) (R/2) (trim.directions b) (B b) := by
    unfold nativeJetMass
    rw [← mul_add, ← lintegral_add_measure]
    exact mul_le_mul' le_rfl (lintegral_mono' VectorMeasure.variation_sub_le le_rfl)
  exact (ENNReal.tsum_le_tsum hDiff).trans (by
    rw [ENNReal.tsum_add]
    exact (add_le_add hT' hP').trans_eq (by rw [mul_add, add_mul]))

end TiltedIsing.Impl.Reference.Packet7R1
