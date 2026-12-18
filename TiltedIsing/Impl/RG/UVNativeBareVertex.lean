-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBareIntegratedFourier
public import TiltedIsing.Impl.RG.ReferenceUVTorusLabeledFourierUniqueness
import Mathlib.Tactic

/-! # Bare spatial integrals for the labelled finite UV vertices -/

public section

open MeasureTheory UnitAddTorus
open scoped TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.RG.Weak51

open Grassmann

/-- The positive Fourier test is the canonical positive torus
character evaluated at the quotient of the spatial argument. -/
theorem packet9UV_sourceFourierTest_eq_densityPhase (T : ℝ) (n : ℤ × ℤ) (x : ℝ × ℝ) :
    referenceUV_sourceFourierTest T n x =
      referenceUV_densityPhase T (-n) (referenceUV_toSquareTorus T x) := by
  change fourier n.1 ((x.1 / T : ℝ) : UnitAddCircle) *
    fourier n.2 ((x.2 / T : ℝ) : UnitAddCircle) =
      fourier (-(-n).1) (x.1 : AddCircle T) * fourier (-(-n).2) (x.2 : AddCircle T)
  simp only [Prod.fst_neg, Prod.snd_neg, neg_neg, fourier_coe_apply]
  congr 2 <;> push_cast <;> ring

/-- The integrated canonical vertices from the finite Taylor
calculation are exactly the spatial bare vertices entering the pinned
measure, with the coupling labels followed by the source labels. -/
theorem packet9UV_canonicalVertex_eq_bareSpatialIntegral
    {r m : ℕ} (T : ℝ) [Fact (0 < T)] (hT : 0 < T) (M : ℕ)
    (v : ReferenceUVSquareTorus T → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin m → Bool) (n : Fin m → ℤ × ℤ) (i : Fin r ⊕ Fin m) :
    let φ := fun j => referenceUV_sourceFourierTest T (n j)
    let cell := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (T/2))
    let j := finSumFinEquiv i
    (∫ z, referenceUV_bareSpatialVertex T hT M v χ φ j z
        ∂(Measure.pi fun _ : ReferenceUVBareFinVertexSites r m j => cell)) =
      match i with
      | .inl _ => referenceDensityTorusInteraction T hT M 1 (referenceUV_potentialFourier T v)
      | .inr s => ∫ z : ReferenceUVSquareTorus T, referenceUV_densityPhase T (-n s) z •
          referenceUV_densityOnTorus T hT M (χ s) z := by
  intro φ cell j
  cases i with
  | inl t =>
      exact referenceUV_bareSpatialVertex_integral_coupling T hT M v hv hev χ φ t
  | inr t =>
      have h := referenceUV_bareSpatialVertex_integral_source (r := r) (q := m)
        T hT M v χ φ (fun s => (referenceUV_sourceFourierTest_continuous T (n s)).measurable) t
      change _ = (∫ z : ReferenceUVSquareTorus T, φ t (referenceUV_squareCellLift T z) •
        referenceUV_densityOnTorus T hT M (χ t) z) at h
      refine h.trans (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_))
      change φ t (referenceUV_squareCellLift T z) • _ = referenceUV_densityPhase T (-n t) z • _
      rw [show φ t (referenceUV_squareCellLift T z) = _ from
        packet9UV_sourceFourierTest_eq_densityPhase T (n t) (referenceUV_squareCellLift T z),
        referenceUV_squareCellLift_quotient]

end TiltedIsing.Impl.RG.Weak51
