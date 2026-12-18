-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVPeriodization
public import TiltedIsing.Impl.RG.AllOrderReferenceSchwartzLattice
import Mathlib.Tactic

/-! # Shifted Poisson summation without a support-radius restriction

The spectral test may meet arbitrarily many reciprocal cells. The
evaluation point of its periodization supplies the character that
weights the planar images. In the antiperiodic case it is the
half-period point in both directions.
-/

public section
open MeasureTheory
open scoped SchwartzMap FourierTransform

namespace TiltedIsing.Impl.RG

/-- Full two-dimensional shifted Poisson summation for compact
spectral tests, with the image character in Mathlib's Fourier
convention. -/
theorem referenceUV_shifted_poisson (f : 𝓢(ReferenceSamplingPlane, ℂ)) (R : ℝ)
    (hz : ∀ x : Fin 2 → ℝ, (∃ i, R < |x i|) → f (WithLp.toLp 2 x) = 0)
    (a : Fin 2 → ℝ) :
    (∑' z : ℤ × ℤ, f (WithLp.toLp 2 (a + ![(z.1 : ℝ), (z.2 : ℝ)]))) =
      ∑' n : Fin 2 → ℤ,
        𝓕 f (referenceLatticePoint n) *
          UnitAddTorus.mFourier n (fun i => (a i : UnitAddCircle)) := by
  let g := fun x : Fin 2 → ℝ => f (WithLp.toLp 2 x)
  have hg : Integrable g := by
    change Integrable (f ∘ (WithLp.toLp 2 : (Fin 2 → ℝ) → ReferenceSamplingPlane))
    exact (PiLp.volume_preserving_toLp (Fin 2)).integrable_comp_of_integrable f.integrable
  let F : C(UnitAddTorus (Fin 2), ℂ) :=
    ⟨referenceUV_periodized g, referenceUV_periodized_continuous (by fun_prop) R hz⟩
  have hcoeff (n : Fin 2 → ℤ) :
      UnitAddTorus.mFourierCoeff F n = 𝓕 f (referenceLatticePoint n) := by
    change UnitAddTorus.mFourierCoeff (referenceUV_periodized g) n = _
    rw [referenceUV_fourierCoeff_of_periodization g hg _ (fun x _ => referenceUV_periodized_coe g x),
      SchwartzMap.fourier_coe, Real.fourier_eq']
    rw [← (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding
      (fun y : ReferenceSamplingPlane =>
        Complex.exp ((↑(-2 * Real.pi * inner ℝ y (referenceLatticePoint n)) * Complex.I)) • f y)]
    apply integral_congr_ae
    filter_upwards with x
    congr 1
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two,
      Pi.neg_apply, fourier_coe_apply, Int.cast_neg, div_one, PiLp.inner_apply,
      referenceLatticePoint, RCLike.inner_apply, conj_trivial, PiLp.toLp_apply,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat,
      Complex.ofReal_intCast]
    rw [← Complex.exp_add]
    congr 1
    simp only [Fin.sum_univ_two, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_one, Complex.ofReal_intCast, inv_one]
    ring
  have hs : Summable (UnitAddTorus.mFourierCoeff F) := by
    rw [funext hcoeff]
    exact referenceSchwartz_lattice_summable (𝓕 f)
  have h := (UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := F) hs
    (fun i => (a i : UnitAddCircle))).tsum_eq
  rw [← referenceUV_periodized_coe g a]
  change F (fun i => (a i : UnitAddCircle)) = _
  simpa only [hcoeff, smul_eq_mul] using h.symm

end TiltedIsing.Impl.RG
