-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightCurvatureComparison
public import TiltedIsing.Impl.RG.CoefficientRgComplexReferenceReadout
public import TiltedIsing.Impl.RG.CriticalFlowComplexBetaBound
import Mathlib.Tactic

/-! # Nonreference beta with the physical curvature contribution discharged -/

public section

namespace TiltedIsing.Impl.RG

open Dimers

/-- The remaining estimates after the marked-shell comparison. The
quadratic endpoint is measured in the outgoing outer chart, before
 converts the resulting mass difference to beta units. -/
structure CoefficientRgComplexBetaResidualBoundsAt
    (D : AdaptedInfraredCutoffData)
    (H : SourceCriticalComplexHistory) (e C : ℝ) : Prop
    extends CoefficientRgComplexReferenceReadoutAt D H where
  quadratic_endpoint : ∀ j,
    let z := criticalComplexScalarHistory D H.lambda
    let ζ := 1 + z (j + 1)
    let Z := JetKernel.zero D.shell.p
    let Q : JetFlowLocalVector := (ζ⁻¹ • (H.q j).1, ζ⁻¹ • (H.q j).2, 0)
    ‖criticalComplexOutputReadout D H Z z false j -
      criticalComplexOutputReadout D (criticalComplexPureHistory H.lambda) Z z false j - Q‖ ≤
      C * e * (∑ k ∈ Finset.range (j + 1), ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (j - k) * ‖H.q k‖)

/-- The initial perturbation estimate and the remaining direction bounds
are evaluated on the same normalized sampled history. -/
structure CoefficientRgComplexBetaEndpointBoundsAt
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
    (H : SourceCriticalComplexHistory) (e δ C : ℝ) : Prop
    extends CoefficientRgComplexBetaResidualBoundsAt D H e C where
  initial_endpoint : ∀ j,
    let z := criticalComplexScalarHistory D H.lambda
    ‖criticalComplexOutputReadout D H V z false j -
      criticalComplexOutputReadout D H (JetKernel.zero D.shell.p) z false j‖ ≤
        C * (δ * ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ j)

/-- The physical curvature comparison and the scalar ratio bound remove
those inputs from the nonreference beta estimate on the equal-weight
HMSOS chart. The endpoint and reference-symbol estimates remain
explicit dependencies. The radius and coefficient are fixed before the
chart, the complex history and scale (Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem hmsosEqualWeight_nonreferenceBeta_le_of_endpointBounds
    (W : DressedSourceWitness (kasteleynDressedDispersionSourceData honeycombUnitWeights))
    (C₀ : ℝ) :
    ∃ S r C B : ℝ, 0 < S ∧ 0 < r ∧ 0 < C ∧ 0 < B ∧
      ∀ {c : ℝ} (A : HmsosEqualWeightMovingSourceClass c),
        A.witness = W → A.b ≤ 1 → A.s.val ≤ S →
        ∀ (y : DressedSourceParameter A.s.val A.b) (D : AdaptedInfraredCutoffData),
          let P := sourceFastSetup A.fastFamily y
          D.shell.dStar = A.s →
          (∀ k, D.shell.D k = physicalDressedDispersion P k) →
          (∀ q, D.A q = physicalDispersionCoordinateMap P q) →
          (∀ q, D.shell.chi q = P.chi q) →
          ∀ (V : JetKernel D.shell.p) (H : SourceCriticalComplexHistory) (e δ : ℝ),
            0 ≤ e → e ≤ r → 0 ≤ δ → (∀ k, ‖H.lambda k‖ ≤ e) →
            CoefficientRgComplexBetaEndpointBoundsAt D V H e δ C₀ →
            ∀ j, let a := (2 : ℝ) ^ (-(3 / 4 : ℝ))
              ‖sourceCriticalComplexNonreferenceBeta D V H j‖ ≤
                C * (δ * a ^ j + e * ∑ k ∈ Finset.range (j + 1),
                  a ^ (j - k) * (‖H.q k‖ + A.s.val * (2 / 3 : ℝ) ^ k)) + B * e ^ 2 * ‖H.q j‖ := by
  obtain ⟨S₀, r₀, Cm, hS₀, hr₀, hCm, hmarks⟩ := hmsosEqualWeight_curvatureMarks_of_witness W
  obtain ⟨_, S₁, _, _, _, _, r₁, B₀, _, hS₁, _, _, _, _, hr₁, hB₀, hchart⟩ :=
    hmsosEqualWeight_smallOuterComplexShells_of_witness W
  let r := min (min r₀ r₁) (Real.sqrt (1 / (2 * B₀)))
  let C := max C₀ Cm
  have hr : 0 < r := lt_min (lt_min hr₀ hr₁) (Real.sqrt_pos.mpr (by positivity))
  have hC : 0 < C := hCm.trans_le (le_max_right _ _)
  refine ⟨min S₀ S₁, r, 2 * C, 4 * B₀, lt_min hS₀ hS₁, hr, by positivity, by positivity, ?_⟩
  intro c A hW hb hs y D P hscale hsymbol hmap hchi V H e δ he her hδ hl hEnd j a
  let z := criticalComplexScalarHistory D H.lambda
  let d k := A.s.val * (2 / 3 : ℝ) ^ k
  obtain ⟨hscalar, _⟩ := hchart A hW hb (hs.trans (min_le_right _ _)) y D hscale hsymbol hmap hchi
  have hz : ‖z (j + 1)‖ ≤ B₀ * e ^ 2 :=
    hscalar H.lambda e he (her.trans ((min_le_left _ _).trans (min_le_right _ _))) hl (j + 1)
  have hz' : ‖z (j + 1)‖ ≤ 1 / 2 := by
    have hsq := pow_le_pow_left₀ he (her.trans (min_le_right _ _)) 2
    rw [Real.sq_sqrt (by positivity : 0 ≤ 1 / (2 * B₀))] at hsq
    exact hz.trans ((mul_le_mul_of_nonneg_left hsq hB₀.le).trans_eq (by field_simp))
  have ha : 0 ≤ a := Real.rpow_nonneg (by norm_num) _
  have hdec : jetFlowDecay ≤ a := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  apply sourceCriticalComplexNonreferenceBeta_le_of_shellMarks D V H j a e δ C (4 * B₀) d
    hz' (by nlinarith [hz]) (hEnd.reference_mass j) (hEnd.reference_slope j)
  · exact (hEnd.initial_endpoint j).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hδ (pow_nonneg ha _)))
  · exact (hEnd.quadratic_endpoint j).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) he)
        (Finset.sum_nonneg (fun _ _ => mul_nonneg (pow_nonneg ha _) (norm_nonneg _))))
  · intro k hk t ht
    obtain ⟨v, hv, hvb⟩ := hmarks A hW hb (hs.trans (min_le_left _ _)) y D hscale hsymbol hmap hchi
      H.lambda e he (her.trans ((min_le_left _ _).trans (min_le_left _ _))) hl j k hk t ht
    have hq : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num) _
    have hd : 0 ≤ d k := mul_nonneg A.s.property.le (pow_nonneg (by norm_num) _)
    refine ⟨v, hv, hvb.trans ?_⟩
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) he)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq hdec _) hd)
      (mul_nonneg (pow_nonneg hq _) hd) (mul_nonneg hC.le he)

end TiltedIsing.Impl.RG
