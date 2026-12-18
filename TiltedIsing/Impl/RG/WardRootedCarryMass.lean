-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardRootedWord
public import TiltedIsing.Impl.Reference.PositionShellAssembly
import TiltedIsing.Impl.RG.ReferencePlanarShellAccumulation
import Mathlib.Tactic

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1

/-- Variation in the current engineering units of an insertion with a
prescribed root. Each fermion pays `ρ * √R` and each derivative pays `R`. -/
noncomputable def rootedJetMass (T κ ρ R : ℝ) [Fact (0 < R*T)]
    {f m : ℕ} (dirs : Fin f → List (Fin 2)) (U : VectorMeasure (Slots f m) ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((ρ * Real.sqrt R)^f * R^(ordinaryJetOrder dirs)) *
    ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂U.variation

private theorem rootedCarry_engineeringFactor_le (ρ R : ℝ) (hρ : 0 ≤ ρ) (hR : 0 < R)
    (ζ : ℂ) (f J : ℕ) (hf : Even f) :
    ((ρ * Real.sqrt (R/2))^f * (R/2)^J) * ‖ζ^(f/2)‖ ≤
      (‖ζ‖/2)^(f/2) * ((ρ * Real.sqrt R)^f * R^J) := by
  obtain ⟨n, rfl⟩ := hf
  have hHalf : (n+n)/2 = n := by omega
  have hSq (t : ℝ) (ht : 0 ≤ t) : (ρ * Real.sqrt t)^(n+n) = (ρ^2*t)^n := by
    rw [← two_mul, pow_mul, mul_pow, Real.sq_sqrt ht]
  have hFields : (ρ^2*(R/2))^n * ‖ζ‖^n = (‖ζ‖/2)^n * (ρ^2*R)^n := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    ring
  rw [hHalf, norm_pow, hSq _ (by positivity), hSq _ hR.le, mul_right_comm, hFields, mul_assoc]
  gcongr
  linarith

/-- The engineering mass of a carried even word contracts by its
field-division factor times one half per pair. Shrinking the period
and all positions together preserves the spatial reserve. -/
theorem rootedJetMass_carry (T κ ρ R : ℝ) (hT : 0 < T) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ)
    (hR : 0 < R) [Fact (0 < R*T)] [Fact (0 < (R/2)*T)] (ζ : ℂ)
    {f m : ℕ} (hf : Even f) (hf' : 0 < f) (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure (Slots f m) ℂ) :
    rootedJetMass T κ ρ (R/2) dirs (ζ^(f/2) • U) ≤
      ENNReal.ofReal ((‖ζ‖/2)^(f/2)) * rootedJetMass T κ ρ R dirs U := by
  letI : Nonempty (Fin f ⊕ Fin m) := ⟨.inl ⟨0, hf'⟩⟩
  unfold rootedJetMass
  rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, ← ENNReal.ofReal_coe_nnreal (p := ‖ζ^(f/2)‖₊),
    coe_nnnorm,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal
    (rootedCarry_engineeringFactor_le ρ R hρ hR ζ f (ordinaryJetOrder dirs) hf)) ?_
  exact lintegral_mono fun y =>
    referencePlanar_scaledTorusSteinerWeight_mono T (R/2) R κ hT
      (half_pos hR) hR (by linarith) hκ y

end TiltedIsing.Impl.RG.Weak51.WardMerger
