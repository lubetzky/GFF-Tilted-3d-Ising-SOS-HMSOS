-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeBubbleAngular
public import TiltedIsing.Impl.RG.ReferenceDensityShells

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

/-- The angular factor in a zero-transfer chiral quadratic trace has zero mean. -/
theorem referenceLattice_chiralSquare_angular_integral (ω : Bool) :
    (∫ θ in Set.Ioo (-Real.pi) Real.pi,
      (Complex.I * (Real.cos θ : ℂ) +
        (((if ω then Real.sin θ else -Real.sin θ : ℝ) : ℂ))) ^ 2) = 0 := by
  let A := referenceLatticeBubbleAngularFactor ω (1, 0)
  let B := referenceLatticeBubbleAngularFactor ω (0, 1)
  have hA : Continuous A := by
    change Continuous (fun θ => referenceLatticeBubbleAngularFactor ω (1, 0) θ)
    cases ω <;> simp only [referenceLatticeBubbleAngularFactor, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  have hB : Continuous B := by
    change Continuous (fun θ => referenceLatticeBubbleAngularFactor ω (0, 1) θ)
    cases ω <;> simp only [referenceLatticeBubbleAngularFactor, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  have hAi : IntegrableOn A (Set.Ioo (-Real.pi) Real.pi) :=
    hA.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hBi : IntegrableOn B (Set.Ioo (-Real.pi) Real.pi) :=
    hB.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have ha := referenceLatticeBubbleAngularFactor_integral ω (1, 0)
  have hb := referenceLatticeBubbleAngularFactor_integral ω (0, 1)
  change (∫ θ in Set.Ioo (-Real.pi) Real.pi, A θ) = _ at ha
  change (∫ θ in Set.Ioo (-Real.pi) Real.pi, B θ) = _ at hb
  have heq : (fun θ : ℝ =>
      (Complex.I * (Real.cos θ : ℂ) +
        (((if ω then Real.sin θ else -Real.sin θ : ℝ) : ℂ))) ^ 2) =
      fun θ => Complex.I * A θ + (if ω then (1 : ℂ) else -1) * B θ := by
    funext θ
    cases ω <;> simp [A, B, referenceLatticeBubbleAngularFactor] <;> ring
  rw [heq, integral_add (hAi.const_mul _) (hBi.const_mul _), integral_const_mul,
    integral_const_mul, ha, hb]
  cases ω <;> simp [referenceDensityDiracDispersion] <;> ring_nf <;> simp [Complex.I_sq]

/-- On the unit circle the reciprocal squared dispersion is the angular factor above. -/
theorem referenceLattice_inv_shellDispersion_sq_unit (ω : Bool) (θ : ℝ) :
    (referenceDensityShellDispersion ω (Real.cos θ, Real.sin θ) ^ 2)⁻¹ =
      (Complex.I * (Real.cos θ : ℂ) +
        (((if ω then Real.sin θ else -Real.sin θ : ℝ) : ℂ))) ^ 2 := by
  have htrig : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  push_cast at htrig
  have hI := Complex.I_sq
  have hmul : referenceDensityShellDispersion ω (Real.cos θ, Real.sin θ) *
      (Complex.I * (Real.cos θ : ℂ) +
        (((if ω then Real.sin θ else -Real.sin θ : ℝ) : ℂ))) = 1 := by
    cases ω <;> simp [referenceDensityShellDispersion, referenceDensityDiracDispersion] <;>
      linear_combination htrig - (Complex.cos (θ : ℂ)) ^ 2 * hI
  apply inv_eq_of_mul_eq_one_right
  rw [← mul_pow, hmul, one_pow]

/-- The unit-circle reciprocal squared dispersion has zero angular integral. -/
theorem referenceLattice_inv_shellDispersion_sq_angular_integral (ω : Bool) :
    (∫ θ in Set.Ioo (-Real.pi) Real.pi,
      (referenceDensityShellDispersion ω (Real.cos θ, Real.sin θ) ^ 2)⁻¹) = 0 := by
  simp_rw [referenceLattice_inv_shellDispersion_sq_unit]
  exact referenceLattice_chiralSquare_angular_integral ω

end TiltedIsing.Impl.RG
