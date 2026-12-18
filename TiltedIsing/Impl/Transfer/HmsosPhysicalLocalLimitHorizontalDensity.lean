-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitJointStatement
public import TiltedIsing.Impl.Transfer.PhysicalPalmLimit

/-! # The horizontal orientation density of the joint limit

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. The exact finite-volume Palm probability, rather
than a supplementary limiting-density assumption, fixes the mass of the
origin horizontal-face cylinder.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge
noncomputable section

/-- The horizontal orientation density passes from the actual finite
complete-fiber laws to any locally convergent decorated limit. This is
the third coordinate of the orientation-density step; the two remaining
orientation counts are not asserted by this helper. -/
theorem hmsosPhysicalLocalLimit_horizontalDensity
    (β θ₁ θ₂ : ℝ) (hβ : 0 < β) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (n Θ₁ Θ₂ : ℕ → ℕ+) (hw : HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂)
    (observe : ∀ k, PhysicalHmsosDiagonalOrbit (n k) (Θ₁ k) (Θ₂ k) →
      HmsosCommonDecoration)
    (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (hQ : Tendsto (fun k => physicalPalmDiagonalLaw β hβ (observe k)) atTop (𝓝 Q)) :
    (Q : Measure HmsosCommonDiagonalData).real
        (physicalPalmCylinder HmsosCommonDecoration) = 1 / (1 + θ₁ + θ₂) := by
  have hden : 1 + θ₁ + θ₂ ≠ 0 := by positivity
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hratio := hone.div ((hone.add hw.2.1).add hw.2.2) hden
  have hp : Tendsto (fun k => physicalPalmProbability β (n k) (Θ₁ k) (Θ₂ k))
      atTop (𝓝 (1 / (1 + θ₁ + θ₂))) := by
    convert hratio using 1
    funext k
    change physicalPalmProbability β (n k) (Θ₁ k) (Θ₂ k) =
      1 / (1 + ((Θ₁ k : ℕ) : ℝ) / (n k : ℕ) + ((Θ₂ k : ℕ) : ℝ) / (n k : ℕ))
    rw [(physicalPalm_probability β hβ (n k) (Θ₁ k) (Θ₂ k)).1]
    have hn : ((n k : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [physicalHmsosVerticalVolumePeriod, physicalHmsosDiagonalVolumePeriod,
      Nat.cast_pow, Nat.cast_mul, Nat.cast_add]
    field_simp [hn]
  have hc := physicalPalm_tendsto_measure_clopen hQ
    (physicalPalmCylinder HmsosCommonDecoration) physicalPalmCylinder_isClopen
  have hreal := NNReal.continuous_coe.tendsto (Q (physicalPalmCylinder _)) |>.comp hc
  have hfinite (k : ℕ) :
      ((physicalPalmDiagonalLaw β hβ (observe k)
        (physicalPalmCylinder HmsosCommonDecoration) : NNReal) : ℝ) =
      physicalPalmProbability β (n k) (Θ₁ k) (Θ₂ k) := by
    have hh := congrArg ENNReal.toReal (physicalPalmDiagonalLaw_cylinder β hβ (observe k))
    rw [ENNReal.toReal_ofReal (physicalPalm_probability β hβ (n k) (Θ₁ k) (Θ₂ k)).2.le]
      at hh
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hh
    simpa only [ENNReal.coe_toReal] using hh
  have heq := tendsto_nhds_unique
    (hreal.congr' (Filter.Eventually.of_forall hfinite)) hp
  simpa only [Measure.real, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ENNReal.coe_toReal] using heq

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction helper statements

This is the horizontal coordinate of the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`], not the full
three-orientation source node. The positive temperature and slopes have
their source meaning; `hw` is the exact admissible winding regime. `observe`
records arbitrary decorations on the actual complete finite-volume law,
so the result also applies to the faithful common observations. `hQ` is
local convergence, as supplied by the joint-limit statement. The conclusion
is the actual limit measure's horizontal-face cylinder mass, derived from
the compiled finite-volume Palm counting identity and clopen convergence.
Neither the mass nor a uniform lower bound is a premise.

Lean statements, verbatim:

```lean
theorem hmsosPhysicalLocalLimit_horizontalDensity
    (β θ₁ θ₂ : ℝ) (hβ : 0 < β) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (n Θ₁ Θ₂ : ℕ → ℕ+) (hw : HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂)
    (observe : ∀ k, PhysicalHmsosDiagonalOrbit (n k) (Θ₁ k) (Θ₂ k) →
      HmsosCommonDecoration)
    (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (hQ : Tendsto (fun k => physicalPalmDiagonalLaw β hβ (observe k)) atTop (𝓝 Q)) :
    (Q : Measure HmsosCommonDiagonalData).real
        (physicalPalmCylinder HmsosCommonDecoration) = 1 / (1 + θ₁ + θ₂)
```
-/
