-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgComplexReferenceInversion
import TiltedIsing.Impl.RG.JetKernelBetaNormalization
import Mathlib.Tactic

/-! # The positive scalar readout on the complex reference history -/

public section

namespace TiltedIsing.Impl.RG

/-- The normalized reference slope in the outgoing fields. The scalar is the
one selected from the same unrescaled reference history (§5.4.1 [`sec:infrared-scales`]). -/
@[expose] def CoefficientRgComplexReferenceSlopeAt
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalComplexHistory) : Prop :=
  ∀ j w i,
    let z := criticalComplexScalarHistory D H.lambda
    (criticalComplexOutputReadout D (criticalComplexPureHistory H.lambda)
      (JetKernel.zero D.shell.p) z true j).2.1 w i =
        z (j + 1) * linearDispersion D.shell w (jetMomentumBasis i) / (1 + z (j + 1))

/-- Mass and slope identities on the same pure-reference history. -/
structure CoefficientRgComplexReferenceReadoutAt
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalComplexHistory) : Prop where
  reference_mass : ∀ j,
    let z := criticalComplexScalarHistory D H.lambda
    (criticalComplexOutputReadout D (criticalComplexPureHistory H.lambda)
      (JetKernel.zero D.shell.p) z true j).1 = 0
  reference_slope : CoefficientRgComplexReferenceSlopeAt D H

/-- The inversion symmetry supplies the mass identity in the complex
reference readout. Only the common slope identity remains as an input. -/
theorem CoefficientRgComplexReferenceReadoutAt.of_referenceSlope
    {D : AdaptedInfraredCutoffData} {H : SourceCriticalComplexHistory}
    (hslope : CoefficientRgComplexReferenceSlopeAt D H) :
    CoefficientRgComplexReferenceReadoutAt D H :=
  ⟨fun j => criticalComplexReferenceOutputReadout_mass_eq_zero D H.lambda
    (criticalComplexScalarHistory D H.lambda) j, hslope⟩

/-- The unrescaled reference slope as a real-linear form in adapted
momentum coordinates, with complex-valued coefficients. -/
@[expose] noncomputable def coefficientRgComplexReferenceAdaptedSlope
    (D : AdaptedInfraredCutoffData) (l : ℕ → ℂ) (j : ℕ) (w : Fin 2) :
    (ℝ × ℝ) →ₗ[ℝ] ℂ :=
  let z := criticalComplexScalarHistory D l
  let U := criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory l)
    (JetKernel.zero D.shell.p) z true j
  let slope := (U.localReadout (infraredScale D.shell (j + 1))).slope w
  (((LinearMap.fst ℝ ℝ ℝ).smulRight (slope 0)) +
    ((LinearMap.snd ℝ ℝ ℝ).smulRight (slope 1))).comp D.A.symm.toLinearMap

private theorem complexReferenceSlope_linear_ne_zero
    (D : AdaptedInfraredCutoffData) :
    linearDispersion D.shell 0 (jetMomentumBasis 0) ≠ 0 := by
  intro h
  have h' : D.shell.differential 0 (jetMomentumBasis 0) = D.shell.differential 0 0 := by
    rw [map_zero]
    exact h
  have he := (D.shell.differential_bijective 0).1 h'
  simp [jetMomentumBasis] at he

private theorem complexReferenceSlope_normalize
    (D : AdaptedInfraredCutoffData) (l : ℕ → ℂ) (j : ℕ) (w i : Fin 2) :
    let z := criticalComplexScalarHistory D l
    let U := criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory l)
      (JetKernel.zero D.shell.p) z true j
    (criticalComplexOutputReadout D (criticalComplexPureHistory l)
      (JetKernel.zero D.shell.p) z true j).2.1 w i =
        (U.localReadout (infraredScale D.shell (j + 1))).slope w i / (1 + z (j + 1)) := by
  intro z U
  unfold criticalComplexOutputReadout
  change (jetFlowLocalEncode ((U.normalize (1 + z (j + 1))).localReadout
    (infraredScale D.shell (j + 1)))).2.1 w i = _
  rw [U.localReadout_normalize]
  change (1 + z (j + 1))⁻¹ *
    (U.localReadout (infraredScale D.shell (j + 1))).slope w i = _
  rw [div_eq_mul_inv, mul_comm]

/-- The positive scalar slope identity already holds at the coordinate
used to extract the causal scalar, for every complex prescribed history
(§5.4.1 [`sec:infrared-scales`]). -/
theorem coefficientRgComplexReferenceSlope_first_eq
    (D : AdaptedInfraredCutoffData) (l : ℕ → ℂ) (j : ℕ) :
    let z := criticalComplexScalarHistory D l
    (criticalComplexOutputReadout D (criticalComplexPureHistory l)
      (JetKernel.zero D.shell.p) z true j).2.1 0 0 =
        z (j + 1) * linearDispersion D.shell 0 (jetMomentumBasis 0) / (1 + z (j + 1)) := by
  intro z
  have hs := criticalComplexScalarHistory_step D l j
  dsimp only at hs
  rw [complexReferenceSlope_normalize]
  congr 1
  conv_rhs => rw [show z (j + 1) = _ from hs,
    div_mul_cancel₀ _ (complexReferenceSlope_linear_ne_zero D)]

/-- Adapted quarter-turn covariance and flavor reflection of the actual
unrescaled reference slope imply the normalized slope identity in every
coordinate. The common coefficient is the positive causal scalar
(the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]; §5.4.1 [`sec:infrared-scales`]). -/
theorem coefficientRgComplexReferenceSlope_of_adaptedSymmetries
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalComplexHistory)
    (hrot : ∀ j (p : ℝ × ℝ),
      coefficientRgComplexReferenceAdaptedSlope D H.lambda j 0 (-p.2, p.1) =
        Complex.I * coefficientRgComplexReferenceAdaptedSlope D H.lambda j 0 p)
    (hreflect : ∀ j (p : ℝ × ℝ),
      coefficientRgComplexReferenceAdaptedSlope D H.lambda j 1 (p.1, -p.2) =
        -coefficientRgComplexReferenceAdaptedSlope D H.lambda j 0 p) :
    CoefficientRgComplexReferenceSlopeAt D H := by
  intro j w i z
  let U := criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory H.lambda)
    (JetKernel.zero D.shell.p) z true j
  let F := coefficientRgComplexReferenceAdaptedSlope D H.lambda j
  obtain ⟨a, ha⟩ := referenceComplexSlope_eq_common_scalar_of_rotation F (hrot j) (hreflect j)
  have he (v b : Fin 2) :
      F v (D.A (jetMomentumBasis b)) = (U.localReadout (infraredScale D.shell (j + 1))).slope v b := by
    fin_cases b <;> simp [F, U, z, coefficientRgComplexReferenceAdaptedSlope, jetMomentumBasis]
  have hL (v : Fin 2) (q : ℝ × ℝ) : linearDispersion D.shell v q =
      (if v = 0 then ((D.A q).1 : ℂ) else -((D.A q).1 : ℂ)) + Complex.I * (D.A q).2 := by
    fin_cases v
    · simpa using D.linear_plus_coordinates q
    · change linearDispersion D.shell 1 q =
        (if (1 : Fin 2) = 0 then ((D.A q).1 : ℂ) else -((D.A q).1 : ℂ)) + Complex.I * (D.A q).2
      rw [D.linear_minus_reflection, D.linear_plus_coordinates]
      simp [Complex.conj_I]
      ring
  have hjet (v b : Fin 2) : (U.localReadout (infraredScale D.shell (j + 1))).slope v b =
      a * linearDispersion D.shell v (jetMomentumBasis b) := by
    rw [← he, ha, hL]
  have hz' : z (j + 1) = a := by
    rw [show z (j + 1) = (U.localReadout (infraredScale D.shell (j + 1))).slope 0 0 /
      linearDispersion D.shell 0 (jetMomentumBasis 0) from criticalComplexScalarHistory_step D H.lambda j,
      hjet, mul_div_cancel_right₀ _ (complexReferenceSlope_linear_ne_zero D)]
  rw [complexReferenceSlope_normalize]
  change (U.localReadout (infraredScale D.shell (j + 1))).slope w i / (1 + z (j + 1)) = _
  rw [hjet, hz']

end TiltedIsing.Impl.RG
