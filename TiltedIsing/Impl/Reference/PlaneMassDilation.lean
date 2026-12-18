-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneComparison
import Mathlib.Tactic

/-! # Plane word mass under a simultaneous change of position and scale -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open MeasureTheory TiltedIsing.Impl.RG
open scoped ENNReal

/-- Dilating the positions and changing the engineering units preserves
the weighted mass. The coefficient factor includes the source degree and
all occurrence derivatives. -/
theorem nativeJetPlaneFamilyMass_dilate {I : Type*} {m : ℕ} (f : I → ℕ)
    (κ ρ s r a : ℝ) (hρ : 0 ≤ ρ) (hs : 0 < s) (ha : 0 < a)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ) :
    nativeJetPlaneFamilyMass f κ ρ (s/a) (r/a) dirs
      (fun l => ((Real.sqrt a)^(f l) * a^(ordinaryJetOrder (dirs l) + m) / a^2) •
        (U l).map (fun x => a • x)) =
      nativeJetPlaneFamilyMass f κ ρ s r dirs U := by
  unfold nativeJetPlaneFamilyMass
  congr 1
  funext l
  let X := (Fin (f l) ⊕ Fin m) → ℝ × ℝ
  let E : X ≃ᵐ X := (Homeomorph.smulOfNeZero a ha.ne').toMeasurableEquiv
  let n := f l
  let p := ordinaryJetOrder (dirs l) + m
  let factor := (Real.sqrt a)^n * a^p / a^2
  change ENNReal.ofReal (ρ^n * (Real.sqrt (s/a))^n * (s/a)^p / (s/a)^2) *
      (∫⁻ x, referencePlanar_steinerWeight κ ((r/a) • x)
        ∂(factor • (U l).map E).variation) =
    ENNReal.ofReal (ρ^n * (Real.sqrt s)^n * s^p / s^2) *
      (∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂(U l).variation)
  have hCoeff : ρ^n * (Real.sqrt (s/a))^n * (s/a)^p / (s/a)^2 * factor =
      ρ^n * (Real.sqrt s)^n * s^p / s^2 := by
    dsimp only [factor]
    rw [Real.sqrt_div hs.le]
    simp only [div_pow]
    field_simp [ha.ne', hs.ne', (Real.sqrt_pos.mpr ha).ne']
  have hWeight : (fun x : X => referencePlanar_steinerWeight κ ((r/a) • E x)) =
      (fun x : X => referencePlanar_steinerWeight κ (r • x)) := by
    funext x
    change referencePlanar_steinerWeight κ ((r/a) • (a • x)) = _
    rw [smul_smul, div_mul_cancel₀ _ ha.ne']
  rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
    ← enorm_eq_nnnorm, ← ofReal_norm, Real.norm_of_nonneg (by dsimp [factor]; positivity),
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hCoeff,
    E.measurableEmbedding.variation_map, E.measurableEmbedding.lintegral_map, hWeight]

end TiltedIsing.Impl.Reference.Packet7R1
