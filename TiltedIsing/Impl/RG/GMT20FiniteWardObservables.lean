-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityTorusSetup
import TiltedIsing.Impl.Grassmann.Wick
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! # Native finite-volume observables for GMT20 §4

Equations (4.3), (4.6)–(4.12), and (4.15). The adapted change of
coordinates is used for the mode index; the fields are evaluated at
physical positions. The covariance and interaction are constructed
before taking connected coefficients.
-/

public section
open Classical
open TiltedIsing.Impl.Grassmann
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- Parameters in the physical momentum chart (4.1). The Fourier
potential is expressed in the preimage of the determinant-one map M. -/
structure GMT20WardTorusParameters where
  momentumChart : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)
  momentumChart_det_one : LinearMap.det momentumChart.toLinearEquiv.toLinearMap = 1
  discriminant : {x : ℝ // 0 < x}
  wavefunction : {x : ℝ // 0 < x}
  bareQuartic : ℝ
  adaptedPotential : (ℝ × ℝ) → ℝ
  adaptedPotential_smooth : ContDiff ℝ ∞ adaptedPotential
  adaptedPotential_radial : ∀ x y, momentumNorm x = momentumNorm y →
    adaptedPotential x = adaptedPotential y
  adaptedPotential_decay : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x,
    |adaptedPotential x| ≤ C * Real.exp (-c * momentumNorm x)
  adaptedPotential_normalized : (∫ x, adaptedPotential x) = 1

/-- Fourier transform of the normalized potential before the coordinate
change (4.11)–(4.12). -/
@[expose] noncomputable def GMT20WardTorusParameters.adaptedPotentialFourier
    (P : GMT20WardTorusParameters) (p : ℝ × ℝ) : ℂ :=
  ∫ x, Complex.exp (-Complex.I * (momentumPairing p x : ℂ)) * (P.adaptedPotential x : ℂ)

/-- The zero Fourier mode is one in the physical normalization (4.12). -/
theorem GMT20WardTorusParameters.adaptedPotentialFourier_zero (P : GMT20WardTorusParameters) :
    P.adaptedPotentialFourier 0 = 1 := by
  simp only [GMT20WardTorusParameters.adaptedPotentialFourier, momentumPairing,
    Prod.fst_zero, Prod.snd_zero, zero_mul, mul_zero, add_zero, Complex.ofReal_zero,
    Complex.exp_zero, one_mul]
  rw [integral_complex_ofReal, P.adaptedPotential_normalized, Complex.ofReal_one]

/-- Diagonal covariance in the Fourier-mode basis, with the factor
L²/(Z√Δ) of (4.6). -/
@[expose] noncomputable def gmt20WardModeCovariance
    (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (i : ReferenceDensityTorusFieldMode L hL N) : ℂ :=
  ((L ^ 2 / (P.wavefunction.val * Real.sqrt P.discriminant.val) : ℝ) : ℂ) *
    referenceDensityPropagatorMultiplier L hL N i.1 i.2

private theorem gmt20WardModeCovariance_ne_zero
    (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (i : ReferenceDensityTorusFieldMode L hL N) :
    gmt20WardModeCovariance P L hL N i ≠ 0 := by
  have hZ := P.wavefunction.property
  have hΔ := Real.sqrt_pos.mpr P.discriminant.property
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    (referenceDensityPropagatorMultiplier_ne_zero L hL N i.1 i.2)

/-- Inverse of the finite Fourier covariance, in paired Berezin coordinates. -/
@[expose] noncomputable def gmt20WardGaussianKernel
    (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (N : ℕ) :
    Matrix (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N)))
      (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) ℂ :=
  Matrix.diagonal (fun i => (gmt20WardModeCovariance P L hL N
    (referenceDensityTorusDecode L hL N i))⁻¹)

theorem gmt20WardGaussianKernel_det_ne_zero
    (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (N : ℕ) :
    (gmt20WardGaussianKernel P L hL N).det ≠ 0 := by
  rw [gmt20WardGaussianKernel, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    inv_ne_zero (gmt20WardModeCovariance_ne_zero P L hL N _)

/-- The pair expectations realize (4.3) in the same order as
ψ̂⁻ ψ̂⁺. The finite algebra uses black for minus and white for plus. -/
theorem gmt20WardGaussianExpectation_pair
    (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (i j : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) :
    gaussianExpectation (gmt20WardGaussianKernel P L hL N)
      (gmt20WardGaussianKernel_det_ne_zero P L hL N) (pair i j) =
      if j = i then gmt20WardModeCovariance P L hL N (referenceDensityTorusDecode L hL N i)
      else 0 := by
  rw [gaussianExpectation_pair, gmt20WardGaussianKernel, Matrix.inv_diagonal]
  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl, Matrix.diagonal_apply_eq]
    let v := fun i => (gmt20WardModeCovariance P L hL N (referenceDensityTorusDecode L hL N i))⁻¹
    have hu : IsUnit v := Pi.isUnit_iff.mpr fun a =>
      isUnit_iff_ne_zero.mpr (inv_ne_zero (gmt20WardModeCovariance_ne_zero P L hL N _))
    have hv := congrFun (Ring.inverse_mul_cancel v hu) i
    change Ring.inverse v i * v i = 1 at hv
    exact (mul_inv_eq_iff_eq_mul₀ (gmt20WardModeCovariance_ne_zero P L hL N _)).mp hv |>.trans (one_mul _)
  · simp [h]

/-- Individual position fields, with e^{±ikx} and the L⁻² in (4.7).
The physical momentum is Mk on the antiperiodic torus. -/
@[expose] noncomputable def gmt20WardField
    (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (plus chirality : Bool) (x : ℝ × ℝ) :
    Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) :=
  ∑ i : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N)),
    let a := referenceDensityTorusDecode L hL N i
    let k := P.momentumChart (referenceDensityPhysicalModeMomentum L a.2.val)
    if a.1 = chirality then
      (((L : ℂ) ^ 2)⁻¹ * Complex.exp
        ((if plus then Complex.I else -Complex.I) * (momentumPairing k x : ℂ))) •
        (if plus then psiW i else psiB i)
    else 0

/-- The interaction uses V(√Z ψ), and its even density Fourier
coefficients are sampled at the periodic momenta. -/
@[expose] noncomputable def gmt20WardInteraction
    (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (N : ℕ) :
    Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) :=
  referenceDensityTorusInteraction L hL N
    (P.bareQuartic * P.wavefunction.val ^ 2 : ℝ)
    (fun p => P.adaptedPotentialFourier ((2 * Real.pi / L) • ((p.1 : ℝ), (p.2 : ℝ))))

/-- The native quartic interaction lies in the positive even algebra. -/
theorem gmt20WardInteraction_even_zeroScalar
    (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (N : ℕ) :
    GrassmannEven (gmt20WardInteraction P L hL N) ∧
      grassmannScalarPart _ (gmt20WardInteraction P L hL N) = 0 :=
  referenceDensityTorusInteraction_even_zeroScalar L hL N _ _

/-- Unnormalized interacting insertion at finite volume and cutoff.
The denominator for connected coefficients is this function at 1. -/
@[expose] noncomputable def gmt20WardInsertion
    (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (A : Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) : ℂ :=
  gaussianExpectation (gmt20WardGaussianKernel P L hL N)
    (gmt20WardGaussianKernel_det_ne_zero P L hL N)
    (grassmannExp (gmt20WardInteraction P L hL N)
      (gmt20WardInteraction_even_zeroScalar P L hL N).1
      (gmt20WardInteraction_even_zeroScalar P L hL N).2 * A)

/-- Fermion pair coefficient of the connected functional (4.15).
Its partition denominator is required to be nonzero. -/
@[expose] noncomputable def gmt20WardTwoPoint
    (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (_hZ : gmt20WardInsertion P L hL N 1 ≠ 0)
    (chirality : Bool) (x y : ℝ × ℝ) : ℂ :=
  gmt20WardInsertion P L hL N
    (gmt20WardField P L hL N false chirality x * gmt20WardField P L hL N true chirality y) /
      gmt20WardInsertion P L hL N 1

/-- Density insertion in the ordered source pair ψ⁺ ψ⁻, with the
disconnected contribution removed, as in (4.15). -/
@[expose] noncomputable def gmt20WardDensityVertex
    (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (_hZ : gmt20WardInsertion P L hL N 1 ≠ 0)
    (densityChirality fermionChirality : Bool) (x y z : ℝ × ℝ) : ℂ :=
  let ρ := gmt20WardField P L hL N true densityChirality x *
    gmt20WardField P L hL N false densityChirality x
  let F := gmt20WardField P L hL N false fermionChirality y *
    gmt20WardField P L hL N true fermionChirality z
  let W := gmt20WardInsertion P L hL N
  W (ρ * F) / W 1 - W ρ * W F / (W 1) ^ 2

end TiltedIsing.Impl.RG
