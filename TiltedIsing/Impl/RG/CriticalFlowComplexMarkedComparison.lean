-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowComplexBetaBound
import Mathlib.Tactic

/-! # Exact marked directions of the canonical nonreference comparison -/

public section
namespace TiltedIsing.Impl.RG

/-- The adapted quarter turn and the reflection exchanging the
flavors give a common Dirac slope also for complex scalar histories.
Both identities are complex linear in the kernel coefficients. -/
theorem referenceComplexSlope_eq_common_scalar_of_rotation
    (F : Fin 2 → (ℝ × ℝ) →ₗ[ℝ] ℂ)
    (hrot : ∀ p : ℝ × ℝ, F 0 (-p.2, p.1) = Complex.I * F 0 p)
    (hreflect : ∀ p : ℝ × ℝ, F 1 (p.1, -p.2) = -F 0 p) :
    ∃ a : ℂ, ∀ (w : Fin 2) (p : ℝ × ℝ), F w p =
      a * ((if w = 0 then (p.1 : ℂ) else -(p.1 : ℂ)) + Complex.I * p.2) := by
  let a := F 0 (1, 0)
  have h₂ : F 0 (0, 1) = Complex.I * a := by
    simpa only [neg_zero] using hrot (1, 0)
  have h₀ (p : ℝ × ℝ) : F 0 p = a * ((p.1 : ℂ) + Complex.I * p.2) := by
    have hp : p = p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    calc
      F 0 p = (p.1 : ℂ) * a + (p.2 : ℂ) * (Complex.I * a) := by
        conv_lhs => rw [hp, map_add, map_smul, map_smul, h₂]
        rfl
      _ = _ := by ring
  refine ⟨a, fun w p => ?_⟩
  fin_cases w
  · simpa using h₀ p
  · have h := hreflect (p.1, -p.2)
    simp only [neg_neg, Prod.mk.eta] at h
    change F 1 p = a * ((if (1 : Fin 2) = 0 then (p.1 : ℂ) else -(p.1 : ℂ)) +
      Complex.I * p.2)
    rw [if_neg (by decide : (1 : Fin 2) ≠ 0), h, h₀, Complex.ofReal_neg]
    ring

/-- The outer-chart local coordinates after the common terminal field rescaling. -/
@[expose] noncomputable def criticalComplexOutputReadout
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalComplexHistory)
    (V : JetKernel D.shell.p) (z : ℕ → ℂ) (reference : Bool) (j : ℕ) :
    JetFlowLocalVector :=
  jetFlowLocalEncode (((criticalComplexCanonicalUnrescaled D H V z reference j).normalize
    (1 + z (j + 1))).localReadout (infraredScale D.shell (j + 1)))

/-- Convert outer-chart local differences to the outgoing beta units. -/
@[expose] noncomputable def criticalComplexHalfChart (X : JetFlowLocalVector) :
    JetFlowLocalVector := ((2 : ℂ) • X.1, X.2)

private theorem criticalComplexHalfChart_norm_le (X : JetFlowLocalVector) :
    ‖criticalComplexHalfChart X‖ ≤ 2 * ‖X‖ := by
  rw [criticalComplexHalfChart, Prod.norm_def, max_le_iff]
  constructor
  · calc
      ‖(2 : ℂ) • X.1‖ ≤ ‖(2 : ℂ)‖ * ‖X.1‖ := norm_smul_le _ _
      _ ≤ 2 * ‖X‖ := by
        rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  · have h : ‖X.2‖ ≤ ‖X‖ := le_max_right _ _
    linarith [norm_nonneg X]

set_option backward.isDefEq.respectTransparency false in
/-- In common normalized fields, the full minus reference comparison
is a sum of an endpoint change, a quadratic change with its propagated
local term removed, and a curvature change, each converted from the
outer chart to the beta units. The normalization drift and the residual
reference jet are already in beta units (the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem sourceCriticalComplexNonreferenceBeta_eq_markedDirections
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
    (H : SourceCriticalComplexHistory) (j : ℕ) :
    let z := criticalComplexScalarHistory D H.lambda
    let ζ := 1 + z (j + 1)
    let Href := criticalComplexPureHistory H.lambda
    let E := JetKernel.zero D.shell.p
    let F := criticalComplexOutputReadout D H V z false j
    let F₀ := criticalComplexOutputReadout D H E z false j
    let Fᵣ := criticalComplexOutputReadout D Href E z false j
    let R := criticalComplexOutputReadout D Href E z true j
    let Q : JetFlowLocalVector := (ζ⁻¹ • (H.q j).1, ζ⁻¹ • (H.q j).2, 0)
    let drift : JetFlowLocalVector :=
      ((2 / ζ - 2) • (H.q j).1, (ζ⁻¹ - 1) • (H.q j).2, 0)
    let residual : JetFlowLocalVector :=
      ((2 : ℂ) • R.1, fun w a => R.2.1 w a -
        z (j + 1) * linearDispersion D.shell w (jetMomentumBasis a) / ζ, 0)
    sourceCriticalComplexNonreferenceBeta D V H j =
      criticalComplexHalfChart (F - F₀) + criticalComplexHalfChart (F₀ - Fᵣ - Q) +
        criticalComplexHalfChart (Fᵣ - R) + drift + residual := by
  intro z ζ Href E F F₀ Fᵣ R Q drift residual
  apply Prod.ext
  · funext w
    change (((criticalComplexCanonicalUnrescaled D H V z false j).normalize ζ).localReadout
      (infraredScale D.shell (j + 1) / 2)).nu w - 2 * (H.q j).1 w = _
    rw [criticalComplexLocalReadout_halfScale_mass]
    change 2 * F.1 w - 2 * (H.q j).1 w = _
    simp only [criticalComplexHalfChart, Q, drift, residual, Prod.fst_add, Prod.fst_sub,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  · apply Prod.ext
    · funext w a
      change F.2.1 w a - (H.q j).2 w a -
        z (j + 1) * linearDispersion D.shell w (jetMomentumBasis a) / ζ = _
      simp only [criticalComplexHalfChart, Q, drift, residual, Prod.snd_add, Prod.snd_sub,
        Prod.fst_add, Prod.fst_sub, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · change F.2.2 - R.2.2 = (F.2.2 - F₀.2.2) + (F₀.2.2 - Fᵣ.2.2 - 0) +
        (Fᵣ.2.2 - R.2.2) + 0 + 0
      ring

/-- Outer-chart bounds for the three signed changes cost at most a
factor two in the beta units. The drift is controlled by the actual
complex scalar ratio. -/
theorem sourceCriticalComplexNonreferenceBeta_le_of_direction_bounds
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
    (H : SourceCriticalComplexHistory) (j : ℕ) (d₀ d₁ d₂ : ℝ) :
    let z := criticalComplexScalarHistory D H.lambda
    let ζ := 1 + z (j + 1)
    let Href := criticalComplexPureHistory H.lambda
    let E := JetKernel.zero D.shell.p
    let F := criticalComplexOutputReadout D H V z false j
    let F₀ := criticalComplexOutputReadout D H E z false j
    let Fᵣ := criticalComplexOutputReadout D Href E z false j
    let R := criticalComplexOutputReadout D Href E z true j
    let Q : JetFlowLocalVector := (ζ⁻¹ • (H.q j).1, ζ⁻¹ • (H.q j).2, 0)
    ‖z (j + 1)‖ ≤ 1 / 2 →
    R.1 = 0 →
    (∀ w a, R.2.1 w a = z (j + 1) * linearDispersion D.shell w (jetMomentumBasis a) / ζ) →
    ‖F - F₀‖ ≤ d₀ → ‖F₀ - Fᵣ - Q‖ ≤ d₁ → ‖Fᵣ - R‖ ≤ d₂ →
    ‖sourceCriticalComplexNonreferenceBeta D V H j‖ ≤
      2 * (d₀ + d₁ + d₂) + 4 * ‖z (j + 1)‖ * ‖H.q j‖ := by
  intro z ζ Href E F F₀ Fᵣ R Q hz hR hR' h₀ h₁ h₂
  let residual : JetFlowLocalVector :=
    ((2 : ℂ) • R.1, fun w a => R.2.1 w a -
      z (j + 1) * linearDispersion D.shell w (jetMomentumBasis a) / ζ, 0)
  let drift : JetFlowLocalVector :=
    ((2 / ζ - 2) • (H.q j).1, (ζ⁻¹ - 1) • (H.q j).2, 0)
  have hr : residual = 0 := by
    apply Prod.ext
    · change (2 : ℂ) • R.1 = 0
      rw [hR, smul_zero]
    · apply Prod.ext
      · funext w a
        change R.2.1 w a - z (j + 1) * linearDispersion D.shell w (jetMomentumBasis a) / ζ = 0
        exact sub_eq_zero.mpr (hR' w a)
      · rfl
  have hd : ‖drift‖ ≤ 4 * ‖z (j + 1)‖ * ‖H.q j‖ := by
    have hd := criticalComplexQuadraticDrift_norm_le (z (j + 1)) (H.q j) hz
    simpa only [drift, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), one_div] using hd
  have he := sourceCriticalComplexNonreferenceBeta_eq_markedDirections D V H j
  let A := criticalComplexHalfChart (F - F₀)
  let B := criticalComplexHalfChart (F₀ - Fᵣ - Q)
  let C := criticalComplexHalfChart (Fᵣ - R)
  change sourceCriticalComplexNonreferenceBeta D V H j =
    A + B + C + drift + residual at he
  rw [he, hr, add_zero]
  have hscaled (X : JetFlowLocalVector) (d : ℝ) (h : ‖X‖ ≤ d) :
      ‖criticalComplexHalfChart X‖ ≤ 2 * d :=
    (criticalComplexHalfChart_norm_le X).trans (mul_le_mul_of_nonneg_left h (by norm_num))
  calc
    _ ≤ ‖A + B + C‖ + ‖drift‖ := norm_add_le _ _
    _ ≤ (‖A + B‖ + ‖C‖) + ‖drift‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (2 * d₀ + 2 * d₁ + 2 * d₂) + 4 * ‖z (j + 1)‖ * ‖H.q j‖ :=
      add_le_add (add_le_add ((norm_add_le _ _).trans
        (add_le_add (hscaled _ _ h₀) (hscaled _ _ h₁))) (hscaled _ _ h₂)) hd
    _ = _ := by ring

end TiltedIsing.Impl.RG
