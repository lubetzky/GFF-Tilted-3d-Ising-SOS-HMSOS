-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopMarkedReadout
public import TiltedIsing.Impl.RG.ReferenceUVTorusLabeledFourierUniqueness
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopContractionFourier
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopOccupiedBlock
import Mathlib.Tactic

/-! # Ordered Fourier readout of the native UV cumulant -/

public section

open MeasureTheory
open scoped BigOperators TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- In the enlarged Fourier carrier, the factorial-normalized full-label
cumulant is one ordered Fourier pairing of the full-cell native measure.
The field factorial comes from the signed permutations of fermion slots. -/
theorem nativeUVC3TopFullCoefficient_pair_fourier_eq_bareCumulant
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ)
    (M ambient : ℕ) (hh : h ≤ (M+1 : ℕ)) (ha : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q)
    (α : Fin u.card → Bool × Bool)
    (p : Fin u.card → ReferenceDensityRetainedMode L hL ambient) (l : Fin q → ℤ × ℤ) :
    let φ := fun a => referenceUV_sourceFourierTest L (l a)
    let e := fun i => (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl i)
    let P := referenceUV_fourierTestMap L hL ambient α p e
    let cell := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let ν := fun i : Fin (r+q) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => cell
    let X := fun i => ∫ z, referenceUV_bareSpatialVertex L hL ambient v χ φ i z ∂ν i
    let C := -nativeUVC3TopBandCovarianceOn L hL top h M ambient
    ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹ * (monomialBasis d).coord u
        (gaussianCovarianceJointCumulant C (fun i => referenceUV_externalSubstitution P (X i))) =
      (u.card.factorial : ℂ) * ∫ᵛ y, (∏ i, φ i (y (.inr i))) *
        ∏ i, Complex.exp (referenceDensityTorusRawFourierPhase L (p i).val
          (if (α i).2 then y (.inl i) else -y (.inl i)))
        ∂[ContinuousLinearMap.mul ℝ ℂ;
          nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ α j] := by
  intro φ e P cell ν X C
  have hφ (a : Fin q) : Continuous (φ a) := referenceUV_sourceFourierTest_continuous L _
  have hbφ (a y) : ‖φ a y‖ ≤ 1 := (referenceUV_sourceFourierTest_norm L _ y).le
  let Q (a : Bool × Bool) x := P (referenceUV_positionFieldVector L hL ambient a.1 a.2 x)
  have hQc (a : Bool × Bool) : Continuous (Q a) :=
    P.continuous_of_finiteDimensional.comp
      (referenceUV_positionFieldVector_continuous L hL ambient a.1 a.2)
  have hbQ (a : Bool × Bool) : ∃ K : ℝ, ∀ x, ‖Q a x‖ ≤ K := by
    obtain ⟨K, hK⟩ := referenceUV_positionFieldVector_norm_le L hL ambient a.1 a.2
    let P' := P.toContinuousLinearMap
    exact ⟨‖P'‖ * K, fun x => (P'.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hK x) (norm_nonneg _))⟩
  have htest (β : Fin u.card → Bool × Bool) :=
    referenceUV_exteriorCoefficientTest_measurable_bounded u β Q hQc hbQ φ
      (fun a => (hφ a).measurable) hbφ
  have hpair := nativeUVC3TopFullCoefficient_pair_eq_bareCumulant_on (r := r)
    L hL top h M ambient hh ha v hv χ φ hφ u j P
    (fun β => (htest β).1) (fun β => (htest β).2)
  have hFourier := referenceUV_alternatingFamily_pair_fourier L hL ambient φ
    (fun a => (hφ a).measurable) hbφ u
    (fun β => nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ β j)
    (fun β => topFullCoefficient_finiteVariation L hL v hv top h M χ β j)
    (fun β σ => topFullCoefficient_map_fermionPerm L hL v top h M χ β j σ) α p
  exact hpair.symm.trans hFourier

end TiltedIsing.Impl.Reference
