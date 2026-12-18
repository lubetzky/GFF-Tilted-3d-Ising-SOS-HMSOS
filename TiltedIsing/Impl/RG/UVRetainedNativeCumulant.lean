-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVNativeProjectionReadout
public import TiltedIsing.Impl.Reference.UVNativeFourierCumulant
import TiltedIsing.Impl.Reference.NativeUVInputC3TopQuarticTracePinned
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import Mathlib.Tactic

/-! # The native cumulant of a retained UV coefficient -/

public section

open MeasureTheory UnitAddTorus
open scoped BigOperators TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT20Parameters
open TiltedIsing.Impl.Grassmann

/-- On the transported native band, the test of its pinned measure
equals the full-label native cumulant read with the same ordered modes.
The retained covariance and source vertex stay in their native units. -/
theorem projectionV2_nativeRetainedCoefficient_eq_bareCumulant
    {r m d : ℕ} [Nonempty (Fin (r+m))] {L T : ℝ} (hL : 0 < L) (hT : 0 < T) [Fact (0 < T)]
    (width : ℝ) (hw : 0 < width) (hv : Continuous (nativeUVTorusPotential T width hT hw))
    (top : NativeUVC3TopDilation) (h M ambient : ℕ) (hh : h ≤ M+1) (ha : M+1 ≤ ambient)
    (χ : Fin m → Bool) (u : Finset (Fin (2*d))) (hu : Even u.card) (hne : 0 < u.card + m)
    (α : Fin u.card → Bool × Bool)
    (p : Fin u.card → ReferenceDensityRetainedMode T hT ambient) (v : Fin m → ℤ × ℤ) :
    let φ := fun a => referenceUV_sourceFourierTest T (v a)
    let e := fun i => (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl i)
    let P := referenceUV_fourierTestMap T hT ambient α p e
    let cell := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (T/2))
    let ν := fun i : Fin (r+m) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r m i => cell
    let X := fun i => ∫ z, referenceUV_bareSpatialVertex T hT ambient
      (nativeUVTorusPotential T width hT hw) χ φ i z ∂ν i
    let C := -nativeUVC3TopBandCovarianceOn T hT top h M ambient
    let j := packet8UVNativeAnchor hne
    let μ := nativeUVC3TopCoefficient T width hT hw top h M r χ α j
    projectionV2 L (fun i => if !(α i).2 then adaptedMode L (p i).val else -adaptedMode L (p i).val)
      (fun i => (2*Real.pi/L*(v i).1, 2*Real.pi/L*(v i).2))
      (packet9UVNativeCellMeasure L (L/T) μ) =
      ((L : ℂ)^2 / ((L : ℂ)^(2*u.card) * (T : ℂ)^2)) *
        (((r.factorial : ℂ) * (m.factorial : ℂ))⁻¹ * (monomialBasis d).coord u
          (gaussianCovarianceJointCumulant C (fun i => referenceUV_externalSubstitution P (X i)))) := by
  intro φ e P cell ν X C j μ
  let F := nativeUVTorusPotential T width hT hw
  let B := ContinuousLinearMap.mul ℝ ℂ
  let : IsFiniteMeasure μ.variation := topCoefficient_finiteVariation T hT width hw hv top h M χ α j
  have hpinned := nativeUVC3TopCoefficient_pin_ae (r := r) T width hT hw hv top h M χ α j
  have hcell := projectionV2_nativeCellMeasure_eq_restored_pair hu hne hL hT
    (fun i => (p i).val) (fun i => !(α i).2) v μ hpinned
  have hrestore := nativeUVC3TopFullCoefficient_eq_restoreCoefficient (r := r)
    T hT width hw hv top h M χ α j
  rw [← hrestore] at hcell
  let q (i : Fin u.card) :=
    if !(α i).2 then adaptedMode T (p i).val else -adaptedMode T (p i).val
  let w (i : Fin m) : ℝ × ℝ := (2*Real.pi/T*(v i).1, 2*Real.pi/T*(v i).2)
  let k := Sum.elim q w
  have hfield (i : Fin u.card) (y : ℝ × ℝ) :
      Complex.exp (Complex.I * ((q i).1 * y.1 + (q i).2 * y.2 : ℝ)) =
        Complex.exp (referenceDensityTorusRawFourierPhase T (p i).val
          (if (α i).2 then y else -y)) := by
    have hmode : referenceDensityShellMomentum T (p i).val = adaptedMode T (p i).val := rfl
    cases hb : (α i).2 <;> congr 1 <;>
      simp [q, hb, referenceDensityTorusRawFourierPhase, hmode] <;> ring
  have hsource (i : Fin m) (y : ℝ × ℝ) :
      Complex.exp (Complex.I * ((w i).1 * y.1 + (w i).2 * y.2 : ℝ)) = φ i y := by
    unfold φ referenceUV_sourceFourierTest
    rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
    congr 1
    simp [w]
    ring
  have hphase (y : (Fin u.card ⊕ Fin m) → ℝ × ℝ) :
      Complex.exp (Complex.I * ((∑ i, ((k i).1 * (y i).1 + (k i).2 * (y i).2)) : ℝ)) =
        (∏ i, φ i (y (.inr i))) *
        ∏ i, Complex.exp (referenceDensityTorusRawFourierPhase T (p i).val
          (if (α i).2 then y (.inl i) else -y (.inl i))) := by
    rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum, Fintype.prod_sum_type]
    simp only [k, Sum.elim_inl, Sum.elim_inr, hfield, hsource]
    exact mul_comm _ _
  change _ = (u.card.factorial : ℂ) * (L : ℂ)^2 / ((L : ℂ)^(2*u.card) * (T : ℂ)^2) *
    (∫ᵛ y, Complex.exp (Complex.I * ((∑ i, ((k i).1 * (y i).1 + (k i).2 * (y i).2)) : ℝ))
      ∂[B; nativeUVC3TopFullCoefficient (r := r) T hT F top h M χ α j]) at hcell
  rw [hcell]
  simp_rw [hphase]
  have hc := nativeUVC3TopFullCoefficient_pair_fourier_eq_bareCumulant (r := r)
    T hT top h M ambient (by exact_mod_cast hh) ha F hv χ u j α p v
  dsimp only at hc
  rw [hc]
  ring

end TiltedIsing.Impl.RG.Weak51
