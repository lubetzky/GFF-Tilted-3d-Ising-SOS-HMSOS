-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPairing
public import TiltedIsing.Impl.RG.JetKernelReduction
import Mathlib.Tactic

/-!
# Cross-flavor nullness in the measure-integrated pairing

§5.4.1 [`sec:infrared-scales`]. The periodized density is
shown to vanish from reciprocal-lattice separation. This is an identity
of absolutely convergent anchor sums, rather than a claim that the
cross-flavor position kernel vanishes pointwise.
-/

public section
open Classical MeasureTheory
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- Angular representative of a momentum on the central reciprocal chart. -/
@[expose] noncomputable def jetMomentumRepresentative (q : ℝ × ℝ) : ℝ × ℝ :=
  (2 * Real.pi * infraredCentralRep (q.1 / (2 * Real.pi) : UnitAddCircle),
   2 * Real.pi * infraredCentralRep (q.2 / (2 * Real.pi) : UnitAddCircle))

/-- Periodization evaluates the original density at a representative.
The smooth-chart boundary condition makes this independent of seams. -/
theorem jetDensityPeriodization_representative (f : ℝ × ℝ → ℂ) (q : ℝ × ℝ) :
    jetDensityPeriodization f q = f (jetMomentumRepresentative q) := by
  rfl

/-- The chosen angular representative differs by a reciprocal momentum. -/
theorem jetMomentumRepresentative_reciprocal (q : ℝ × ℝ) :
    InfraredReciprocalMomentum (jetMomentumRepresentative q - q) := by
  have he (t : ℝ) : (infraredCentralRep (t : UnitAddCircle) : UnitAddCircle) =
      (t : UnitAddCircle) :=
    (AddCircle.equivIoc 1 (-(1 / 2 : ℝ))).symm_apply_apply _
  have hx : ((infraredCentralRep (q.1 / (2 * Real.pi) : UnitAddCircle) -
      q.1 / (2 * Real.pi) : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, he, sub_self]
  have hy : ((infraredCentralRep (q.2 / (2 * Real.pi) : UnitAddCircle) -
      q.2 / (2 * Real.pi) : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, he, sub_self]
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hx
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hy
  simp only [zsmul_eq_mul, mul_one] at hm hn
  refine ⟨m, n, ?_⟩
  ext <;> dsimp [jetMomentumRepresentative]
  · rw [hm]
    field_simp
  · rw [hn]
    field_simp

/-- The density is zero when no low spectral point represents the
selected total momentum. The no-resonance condition is used before any
norm; this helper applies to arbitrary total-momentum sectors. -/
theorem jetDensityPeriodization_zero_of_no_reciprocal
    (f : ℝ × ℝ → ℂ) (R : ℝ)
    (hsupp : ∀ q, f q ≠ 0 → momentumNorm q ≤ R) (Q : ℝ × ℝ)
    (hno : ∀ q, momentumNorm q ≤ R → ¬ InfraredReciprocalMomentum (q - Q)) :
    jetDensityPeriodization f Q = 0 := by
  rw [jetDensityPeriodization_representative]
  by_contra h
  exact hno _ (hsupp _ h) (jetMomentumRepresentative_reciprocal Q)

/-- Cross-flavor separation kills the periodized density selected by
the anchor sum. It does not require a zero position-space coefficient. -/
theorem jetDensityPeriodization_crossFlavor
    (p : Fin 2 → ℝ × ℝ) (R : ℝ)
    (hsep : ∀ w w', w ≠ w' → 2 * R < momentumTorusDistance (p w) (p w'))
    (f : ℝ × ℝ → ℂ) (hsupp : ∀ q, f q ≠ 0 → momentumNorm q ≤ R)
    (w w' : Fin 2) (hne : w ≠ w') (q : ℝ × ℝ) (hq : momentumNorm q ≤ R) :
    jetDensityPeriodization f (q - (p w - p w')) = 0 := by
  apply jetDensityPeriodization_zero_of_no_reciprocal f R hsupp
  intro r hr hc
  apply infraredSeparated_not_reciprocal p R hsep w w' hne r q hr hq
  convert hc using 1 <;> ext <;> simp <;> ring

/-- Nullness for the anchor pairing of a cross-flavor quadratic with a
smooth black spectral density and an arbitrary white spectral measure.
The absolutely convergent sum is zero. `g` may include the relative
kernel's Fourier factor and any white derivative multipliers. -/
theorem jetDensity_crossFlavor_pairing {Ω : Type*} [MeasurableSpace Ω]
    (p : Fin 2 → ℝ × ℝ) (R : ℝ)
    (hsep : ∀ w w', w ≠ w' → 2 * R < momentumTorusDistance (p w) (p w'))
    (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart f x = 0)
    (hsupp : ∀ q, f q ≠ 0 → momentumNorm q ≤ R)
    (w w' : Fin 2) (hne : w ≠ w')
    (Q : Ω → ℝ × ℝ) (hQ : Measurable Q)
    (μ : Measure Ω) (g : Ω → ℂ) (hg : Integrable g μ)
    (hlow : ∀ᵐ q ∂μ, momentumNorm (Q q) ≤ R) :
    HasSum (fun y : Fin 2 → ℤ =>
      shellInverseFourierInterpolation f (-(y 0 : ℝ), -(y 1 : ℝ)) *
        ∫ q, Complex.exp (Complex.I *
          (momentumPairing (Q q - (p w - p w'))
            ((y 0 : ℝ), (y 1 : ℝ)) : ℂ)) * g q ∂μ) 0 := by
  have hh := jetDensity_measure_pairing f hf hz
    (fun q => Q q - (p w - p w')) (hQ.sub_const _) μ g hg
  have he : (∫ q, jetDensityPeriodization f (Q q - (p w - p w')) * g q ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hlow] with q hq
    rw [jetDensityPeriodization_crossFlavor p R hsep f hsupp w w' hne (Q q) hq,
      zero_mul]
    rfl
  rw [he] at hh
  exact hh

end TiltedIsing.Impl.RG
