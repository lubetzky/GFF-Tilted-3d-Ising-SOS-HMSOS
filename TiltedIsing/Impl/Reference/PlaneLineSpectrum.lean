-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeShellPoisson
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickRoutedSpectrum
public import TiltedIsing.Impl.Reference.GMT20FiniteModelParameters
import TiltedIsing.Impl.RG.InfraredCovarianceFourier
import Mathlib.Tactic

/-! # Fourier datum of one plane covariance line, in the routed-integral conventions

Step (b2) of the plane readout, piece 1.  A plane covariance line is the inverse Fourier
interpolation `shellInverseFourierInterpolation M` of a smooth compactly supported multiplier `M`
(in adapted coordinates) evaluated at `s⁻¹ y`, where `y` is a displacement of the square chart.
The routed lattice integrals use instead the Euclidean sampling plane with the character
`p ↦ exp (-2 π i ⟪p, ·⟫)` and the spectrum `M (chartInv (referenceWickAngularMomentum p))`.
We identify the two:

* the displacement `y` corresponds to the Euclidean coordinate `planeLatticeEquiv P s y`, namely
  `(pair)⁻¹ (chartInvTranspose (s⁻¹ y))`, whose Jacobian is `s⁻²`;
* the momentum map `p ↦ chartInv (referenceWickAngularMomentum p)` has Jacobian `(2 π)²`
  (the chart has determinant one), which cancels the factor `(2 π)⁻²` of the inverse Fourier
  interpolation: the loop datum holds with no constant;
* the Fourier transform of the line over the plane `y` is `s²` times the spectrum.
-/

public section

open MeasureTheory
open scoped SchwartzMap FourierTransform RealInnerProductSpace ContDiff

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

section matrices

variable (P : GMT20Parameters)

/-- The matrix of the chart inverse acting on momenta. -/
@[expose] noncomputable def chartInvMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![P.sqrtDisc⁻¹ * (-P.alpha2), P.sqrtDisc⁻¹ * (-P.beta2);
     P.sqrtDisc⁻¹ * P.alpha1, P.sqrtDisc⁻¹ * P.beta1]

theorem chartInvMatrix_apply (q : ℝ × ℝ) :
    referenceLatticeMatrixApply (chartInvMatrix P) q = P.chartInv q := by
  ext <;> simp [referenceLatticeMatrixApply, chartInvMatrix, GMT20Parameters.chartInv] <;> ring

theorem chartInvMatrix_det : (chartInvMatrix P).det = 1 := by
  have h := P.sqrtDisc_pos.ne'
  have h2 : P.sqrtDisc * P.sqrtDisc = P.alpha1 * P.beta2 - P.alpha2 * P.beta1 :=
    P.sqrtDisc_mul_self
  simp only [chartInvMatrix, Matrix.det_fin_two_of]
  field_simp
  linear_combination -h2

/-- The matrix of the scaled transposed chart inverse acting on displacements. -/
@[expose] noncomputable def latticeDispMatrix (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![s⁻¹ * (P.sqrtDisc⁻¹ * (-P.alpha2)), s⁻¹ * (P.sqrtDisc⁻¹ * P.alpha1);
     s⁻¹ * (P.sqrtDisc⁻¹ * (-P.beta2)), s⁻¹ * (P.sqrtDisc⁻¹ * P.beta1)]

theorem latticeDispMatrix_apply (s : ℝ) (y : ℝ × ℝ) :
    referenceLatticeMatrixApply (latticeDispMatrix P s) y = P.chartInvTranspose (s⁻¹ • y) := by
  ext <;> simp [referenceLatticeMatrixApply, latticeDispMatrix, GMT20Parameters.chartInvTranspose]
    <;> ring

theorem latticeDispMatrix_det {s : ℝ} (hs : s ≠ 0) : (latticeDispMatrix P s).det = (s ^ 2)⁻¹ := by
  have h := P.sqrtDisc_pos.ne'
  have h2 : P.sqrtDisc * P.sqrtDisc = P.alpha1 * P.beta2 - P.alpha2 * P.beta1 :=
    P.sqrtDisc_mul_self
  simp only [latticeDispMatrix, Matrix.det_fin_two_of]
  field_simp
  linear_combination -h2

/-- The matrix of the momentum map `p ↦ chartInv (-2 π p)`. -/
@[expose] noncomputable def spectrumMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  (-(2 * Real.pi)) • chartInvMatrix P

theorem spectrumMatrix_det : (spectrumMatrix P).det = (2 * Real.pi) ^ 2 := by
  rw [spectrumMatrix, Matrix.det_smul, chartInvMatrix_det]
  simp

end matrices

section equivalences

/-- Integration of a function of the Euclidean coordinates over the sampling plane. -/
theorem integral_referencePairCoordinates (h : ℝ × ℝ → ℂ) :
    ∫ p : ReferenceSamplingPlane, h (referencePairCoordinates p) = ∫ z : ℝ × ℝ, h z := by
  have h1 := (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding
    (fun p : ReferenceSamplingPlane => h (referencePairCoordinates p))
  have h2 : (∫ x : Fin 2 → ℝ, h (MeasurableEquiv.finTwoArrow x)) = ∫ z : ℝ × ℝ, h z :=
    (measurePreserving_finTwoArrow (volume : Measure ℝ)).integral_comp
      MeasurableEquiv.finTwoArrow.measurableEmbedding h
  rw [← h1, ← h2]
  rfl

theorem measurePreserving_referencePairCoordinates :
    MeasurePreserving (fun p : ReferenceSamplingPlane => referencePairCoordinates p) volume volume :=
  (measurePreserving_finTwoArrow (volume : Measure ℝ)).comp (PiLp.volume_preserving_ofLp (Fin 2))

/-- The pushforward of Lebesgue measure under an invertible matrix. -/
theorem map_matrixApply_volume (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) :
    Measure.map (fun q : ℝ × ℝ => referenceLatticeMatrixApply B q) volume =
      ENNReal.ofReal |B.det⁻¹| • volume := by
  let e := referenceLatticeMatrixContinuousLinearEquiv B hB
  change Measure.map (fun q : ℝ × ℝ => referenceLatticeMatrixApply B q) (volume.prod volume) = _
  rw [← (measurePreserving_finTwoArrow (volume : Measure ℝ)).map_eq]
  have hmB : Measurable (fun q : ℝ × ℝ => referenceLatticeMatrixApply B q) :=
    e.continuous.measurable
  rw [Measure.map_map hmB MeasurableEquiv.finTwoArrow.measurable]
  have heq : (fun q : ℝ × ℝ => referenceLatticeMatrixApply B q) ∘ MeasurableEquiv.finTwoArrow =
      MeasurableEquiv.finTwoArrow ∘ Matrix.toLin' B := by
    funext q
    ext <;> simp [referenceLatticeMatrixApply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  rw [heq, ← Measure.map_map MeasurableEquiv.finTwoArrow.measurable
    (Matrix.toLin' B).continuous_of_finiteDimensional.measurable]
  rw [← volume_pi, Real.map_matrix_volume_pi_eq_smul_volume_pi hB]
  rw [Measure.map_smul _ MeasurableEquiv.finTwoArrow.measurable.aemeasurable, volume_pi,
    (measurePreserving_finTwoArrow (volume : Measure ℝ)).map_eq, Measure.volume_eq_prod]

/-- Integrability is preserved by an invertible matrix change of plane coordinates. -/
theorem integrable_comp_matrixApply (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (g : ℝ × ℝ → ℂ) :
    Integrable (fun q : ℝ × ℝ => g (referenceLatticeMatrixApply B q)) ↔ Integrable g := by
  let e := referenceLatticeMatrixContinuousLinearEquiv B hB
  have hemb : MeasurableEmbedding (fun q : ℝ × ℝ => referenceLatticeMatrixApply B q) :=
    e.toHomeomorph.measurableEmbedding
  show Integrable (g ∘ fun q : ℝ × ℝ => referenceLatticeMatrixApply B q) volume ↔ _
  rw [← hemb.integrable_map_iff, map_matrixApply_volume B hB]
  have hc : ENNReal.ofReal |B.det⁻¹| ≠ 0 := by
    simpa using hB
  exact integrable_smul_measure hc ENNReal.ofReal_ne_top

variable (P : GMT20Parameters)

theorem spectrumMatrix_det_ne : (spectrumMatrix P).det ≠ 0 := by
  rw [spectrumMatrix_det]; positivity

/-- The momentum map `p ↦ chartInv (-2 π p)` of the routed spectra, as a linear equivalence. -/
@[expose] noncomputable def planeSpectrumEquiv : ReferenceSamplingPlane ≃L[ℝ] (ℝ × ℝ) :=
  referencePairCoordinates.trans
    (referenceLatticeMatrixContinuousLinearEquiv (spectrumMatrix P) (spectrumMatrix_det_ne P))

theorem planeSpectrumEquiv_apply (p : ReferenceSamplingPlane) :
    planeSpectrumEquiv P p = P.chartInv (referenceWickAngularMomentum p) := by
  have h := chartInvMatrix_apply P
  simp only [planeSpectrumEquiv, ContinuousLinearEquiv.trans_apply,
    referenceLatticeMatrixContinuousLinearEquiv_apply, referenceWickAngularMomentum,
    referencePairCoordinates, spectrumMatrix, ContinuousLinearEquiv.trans_apply,
    PiLp.continuousLinearEquiv_apply, ContinuousLinearEquiv.finTwoArrow_apply, PiLp.neg_apply,
    PiLp.smul_apply, smul_eq_mul, ← h, referenceLatticeMatrixApply, chartInvMatrix]
  ext <;> simp <;> ring

theorem integral_planeSpectrumEquiv (h : ℝ × ℝ → ℂ) :
    ∫ p : ReferenceSamplingPlane, h (planeSpectrumEquiv P p) =
      (((2 * Real.pi) ^ 2)⁻¹ : ℝ) • ∫ z : ℝ × ℝ, h z := by
  have h1 := integral_referencePairCoordinates
    (fun z => h (referenceLatticeMatrixApply (spectrumMatrix P) z))
  have h2 := referenceLatticeMatrixApply_integral (spectrumMatrix P) (spectrumMatrix_det_ne P) h
  rw [spectrumMatrix_det] at h2
  have h3 : |((2 * Real.pi) ^ 2)⁻¹| = ((2 * Real.pi) ^ 2)⁻¹ := abs_of_pos (by positivity)
  rw [h3] at h2
  rw [← h2, ← h1]
  rfl

theorem latticeDispMatrix_det_ne {s : ℝ} (hs : 0 < s) : (latticeDispMatrix P s).det ≠ 0 := by
  rw [latticeDispMatrix_det P hs.ne']; positivity

/-- The Euclidean coordinate of the lattice displacement of a square-chart displacement. -/
@[expose] noncomputable def planeLatticeEquiv {s : ℝ} (hs : 0 < s) :
    (ℝ × ℝ) ≃L[ℝ] ReferenceSamplingPlane :=
  (referenceLatticeMatrixContinuousLinearEquiv (latticeDispMatrix P s)
    (latticeDispMatrix_det_ne P hs)).trans referencePairCoordinates.symm

theorem pair_planeLatticeEquiv {s : ℝ} (hs : 0 < s) (y : ℝ × ℝ) :
    referencePairCoordinates (planeLatticeEquiv P hs y) = P.chartInvTranspose (s⁻¹ • y) := by
  simp [planeLatticeEquiv, referenceLatticeMatrixContinuousLinearEquiv_apply,
    latticeDispMatrix_apply]

theorem integral_planeLatticeEquiv {s : ℝ} (hs : 0 < s) (J : ReferenceSamplingPlane → ℂ) :
    ∫ y : ℝ × ℝ, J (planeLatticeEquiv P hs y) = (s ^ 2 : ℝ) • ∫ w, J w := by
  have h1 := referenceLatticeMatrixApply_integral (latticeDispMatrix P s)
    (latticeDispMatrix_det_ne P hs) (fun z => J (referencePairCoordinates.symm z))
  rw [latticeDispMatrix_det P hs.ne'] at h1
  have h3 : |((s ^ 2)⁻¹)⁻¹| = s ^ 2 := by
    rw [inv_inv]; exact abs_of_pos (by positivity)
  rw [h3] at h1
  have h2 := integral_referencePairCoordinates (fun z => J (referencePairCoordinates.symm z))
  simp only [ContinuousLinearEquiv.symm_apply_apply] at h2
  rw [← h2] at h1
  exact h1

theorem integrable_planeLatticeEquiv {s : ℝ} (hs : 0 < s) (J : ReferenceSamplingPlane → ℂ)
    (hJ : Integrable J) : Integrable (fun y : ℝ × ℝ => J (planeLatticeEquiv P hs y)) := by
  have h1 := (integrable_comp_matrixApply (latticeDispMatrix P s) (latticeDispMatrix_det_ne P hs)
    (fun z => J (referencePairCoordinates.symm z))).2
  refine h1 ?_
  have hmp := measurePreserving_referencePairCoordinates
  have hemb : MeasurableEmbedding (fun p : ReferenceSamplingPlane => referencePairCoordinates p) :=
    referencePairCoordinates.toHomeomorph.measurableEmbedding
  have hJ' : Integrable ((fun z : ℝ × ℝ => J (referencePairCoordinates.symm z)) ∘
      (fun p : ReferenceSamplingPlane => referencePairCoordinates p)) := by
    simpa [Function.comp_def] using hJ
  exact (hmp.integrable_comp_emb hemb).1 hJ'

end equivalences

section line

variable (P : GMT20Parameters) {s : ℝ}

/-- The routed Fourier exponent of a plane displacement: the character of the sampling plane at
the lattice displacement `planeLatticeEquiv P hs y`, in cycles per lattice unit. -/
@[expose] noncomputable def planeLinePairing (hs : 0 < s) :
    ReferenceSamplingPlane →+ (ℝ × ℝ) →+ ℂ where
  toFun p :=
    { toFun := fun y => ((-2 * Real.pi * ⟪p, planeLatticeEquiv P hs y⟫ : ℝ) : ℂ) * Complex.I
      map_zero' := by simp
      map_add' := by
        intro x y
        simp only [map_add, inner_add_right, mul_add, Complex.ofReal_add, add_mul] }
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    simp
  map_add' := by
    intro k l
    apply AddMonoidHom.ext
    intro y
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply, inner_add_left,
      mul_add, Complex.ofReal_add, add_mul]

theorem planeLinePairing_apply (hs : 0 < s) (p : ReferenceSamplingPlane) (y : ℝ × ℝ) :
    planeLinePairing P hs p y =
      ((-2 * Real.pi * ⟪p, planeLatticeEquiv P hs y⟫ : ℝ) : ℂ) * Complex.I := rfl

theorem measurable_planeLinePairing (hs : 0 < s) (y : ℝ × ℝ) :
    Measurable (fun p : ReferenceSamplingPlane => Complex.exp (planeLinePairing P hs p y)) := by
  apply Continuous.measurable
  simp only [planeLinePairing_apply]
  fun_prop

theorem measurable_planeLinePairing' (hs : 0 < s) :
    Measurable (fun z : ReferenceSamplingPlane × (ℝ × ℝ) =>
      Complex.exp (planeLinePairing P hs z.1 z.2)) := by
  apply Continuous.measurable
  simp only [planeLinePairing_apply]
  fun_prop

theorem norm_exp_planeLinePairing (hs : 0 < s) (p : ReferenceSamplingPlane) (y : ℝ × ℝ) :
    ‖Complex.exp (planeLinePairing P hs p y)‖ = 1 := by
  simp [planeLinePairing_apply, Complex.norm_exp]

/-- The routed exponent is the adapted-coordinate phase `exp (i q · s⁻¹ y)` at the spectral
momentum `q = chartInv (referenceWickAngularMomentum p)` (the chart has determinant one, and the
routed physical momentum carries the sign and `2 π` of `referenceWickAngularMomentum`). -/
theorem planeLinePairing_eq (hs : 0 < s) (p : ReferenceSamplingPlane) (y : ℝ × ℝ) :
    planeLinePairing P hs p y =
      Complex.I * ((momentumPairing (planeSpectrumEquiv P p) (s⁻¹ • y) : ℝ) : ℂ) := by
  have hdual : ∀ t x : ℝ × ℝ, momentumPairing (P.chartInv t) x =
      momentumPairing t (P.chartInvTranspose x) := by
    intro t x
    simp only [momentumPairing, GMT20Parameters.chartInv, GMT20Parameters.chartInvTranspose]
    ring
  have hz := pair_planeLatticeEquiv P hs y
  have key : momentumPairing (planeSpectrumEquiv P p) (s⁻¹ • y) =
      -2 * Real.pi * ⟪p, planeLatticeEquiv P hs y⟫ := by
    rw [planeSpectrumEquiv_apply, hdual, ← hz]
    simp only [momentumPairing, referenceWickAngularMomentum, referencePairCoordinates,
      ContinuousLinearEquiv.trans_apply, PiLp.continuousLinearEquiv_apply,
      ContinuousLinearEquiv.finTwoArrow_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    ring
  rw [key, planeLinePairing_apply, mul_comm]

variable {M : ℝ × ℝ → ℂ}

/-- The routed spectrum of a smooth compactly supported multiplier, as a Schwartz function. -/
@[expose] noncomputable def planeLineSchwartz (hM : ContDiff ℝ ∞ M) (hc : HasCompactSupport M) :
    𝓢(ReferenceSamplingPlane, ℂ) :=
  (hc.comp_homeomorph (planeSpectrumEquiv P).toHomeomorph).toSchwartzMap
    (hM.comp (planeSpectrumEquiv P).contDiff)

theorem planeLineSchwartz_apply (hM : ContDiff ℝ ∞ M) (hc : HasCompactSupport M)
    (p : ReferenceSamplingPlane) :
    planeLineSchwartz P hM hc p = M (planeSpectrumEquiv P p) := rfl

/-- Loop datum: the plane line is the routed Fourier integral of its spectrum, with no constant. -/
theorem planeLine_loop (hs : 0 < s) (hM : ContDiff ℝ ∞ M) (hc : HasCompactSupport M)
    (y : ℝ × ℝ) :
    shellInverseFourierInterpolation M (s⁻¹ • y) =
      ∫ p : ReferenceSamplingPlane,
        Complex.exp (planeLinePairing P hs p y) * M (planeSpectrumEquiv P p) := by
  have h := integral_planeSpectrumEquiv P
    (fun q => Complex.exp (Complex.I * ((momentumPairing q (s⁻¹ • y) : ℝ) : ℂ)) * M q)
  simp_rw [planeLinePairing_eq]
  rw [h]
  unfold shellInverseFourierInterpolation
  rw [← Measure.volume_eq_prod]
  congr 1
  apply integral_congr_ae
  filter_upwards with q
  ring

/-- The plane line is the Fourier transform of the routed spectrum at the lattice displacement. -/
theorem planeLine_eq_fourier (hs : 0 < s) (hM : ContDiff ℝ ∞ M) (hc : HasCompactSupport M)
    (y : ℝ × ℝ) :
    shellInverseFourierInterpolation M (s⁻¹ • y) =
      𝓕 (planeLineSchwartz P hM hc) (planeLatticeEquiv P hs y) := by
  rw [planeLine_loop P hs hM hc y, SchwartzMap.fourier_coe, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with p
  rw [planeLinePairing_apply, planeLineSchwartz_apply, smul_eq_mul]

include P in
/-- The plane line is integrable over the displacement plane. -/
theorem integrable_planeLine (hs : 0 < s) (hM : ContDiff ℝ ∞ M) (hc : HasCompactSupport M) :
    Integrable (fun y : ℝ × ℝ => shellInverseFourierInterpolation M (s⁻¹ • y)) := by
  have h := integrable_planeLatticeEquiv P hs _ (𝓕 (planeLineSchwartz P hM hc)).integrable
  refine h.congr (ae_of_all _ fun y => ?_)
  exact (planeLine_eq_fourier P hs hM hc y).symm

/-- Tree datum: the Fourier transform of the plane line over the displacement plane is `s²` times
the routed spectrum. -/
theorem planeLine_tree (hs : 0 < s) (hM : ContDiff ℝ ∞ M) (hc : HasCompactSupport M)
    (p : ReferenceSamplingPlane) :
    ∫ y : ℝ × ℝ, shellInverseFourierInterpolation M (s⁻¹ • y) *
        Complex.exp (-planeLinePairing P hs p y) =
      ((s ^ 2 : ℝ) : ℂ) * M (planeSpectrumEquiv P p) := by
  set f := planeLineSchwartz P hM hc with hf
  have hinv : 𝓕⁻ (𝓕 (f : ReferenceSamplingPlane → ℂ)) = f :=
    Continuous.fourierInv_fourier_eq f.continuous f.integrable
      (by rw [← SchwartzMap.fourier_coe]; exact (𝓕 f).integrable)
  let J : ReferenceSamplingPlane → ℂ := fun w =>
    Complex.exp ((2 * Real.pi * ⟪w, p⟫ : ℝ) * Complex.I) * 𝓕 (f : ReferenceSamplingPlane → ℂ) w
  have hJ : ∀ y : ℝ × ℝ, shellInverseFourierInterpolation M (s⁻¹ • y) *
        Complex.exp (-planeLinePairing P hs p y) = J (planeLatticeEquiv P hs y) := by
    intro y
    rw [planeLine_eq_fourier P hs hM hc y, SchwartzMap.fourier_coe]
    simp only [J, planeLinePairing_apply, real_inner_comm]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  have hint : (∫ y : ℝ × ℝ, shellInverseFourierInterpolation M (s⁻¹ • y) *
        Complex.exp (-planeLinePairing P hs p y)) =
      ∫ y : ℝ × ℝ, J (planeLatticeEquiv P hs y) := integral_congr_ae (ae_of_all _ hJ)
  rw [hint, integral_planeLatticeEquiv P hs J, Complex.real_smul]
  have h2 := Real.fourierInv_eq' (𝓕 (f : ReferenceSamplingPlane → ℂ)) p
  rw [hinv] at h2
  have h3 : (∫ w : ReferenceSamplingPlane, J w) = f p := by
    rw [h2]
    simp only [J, smul_eq_mul]
  rw [h3]
  rfl

end line

end TiltedIsing.Impl.Reference.Packet7R1
