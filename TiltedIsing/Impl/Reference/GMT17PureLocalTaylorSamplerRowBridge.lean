-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplerSignedRow
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorReplacementScale
import Mathlib.Tactic

/-! # Oriented scale-one Taylor sampler rows -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

/-- The actual row is a scale-one Peano average with the orientation absorbed
into the segment's initial point and displacement. -/
theorem TaylorReplacement.row_eq_orientedAverage (R : TaylorReplacement)
    (c0 : ℝ) (hc : 0 < c0) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 0 < N) (k : ℕ) (plus : Bool)
    (x d : ℝ × ℝ) (j : Fin N × Fin N) :
    R.row c0 L N k plus x d j =
      (((L / (2 : ℝ)^k / N)^2 : ℝ) : ℂ) *
        ∫ τ : ℝ in 0..1, R.peanoWeight τ * torusProbeKernel c0 (L / (2 : ℝ)^k)
          (taylorSamplingProfile c0)
          ((if plus then ((2 : ℝ)^k)⁻¹ • (x - samplePoint L N j)
            else ((2 : ℝ)^k)⁻¹ • (samplePoint L N j - x)) +
           τ • (if plus then ((2 : ℝ)^k)⁻¹ • d else -(((2 : ℝ)^k)⁻¹ • d))) := by
  rw [R.row_eq_scaleOne c0 hc hL hN]
  congr 1
  apply intervalIntegral.integral_congr
  intro τ hτ
  apply congrArg (fun z : ℝ × ℝ => R.peanoWeight τ *
    torusProbeKernel c0 (L / (2 : ℝ)^k) (taylorSamplingProfile c0) z)
  cases plus <;> simp only [Bool.false_eq_true, ↓reduceIte, smul_sub, smul_add,
    smul_smul, smul_neg] <;> module

/-- The signed planar row differs from the finite-torus row by the
integrated sampler defect, with the same orientation and cell area. -/
theorem TaylorReplacement.row_sub_signedPlanarAverage (R : TaylorReplacement)
    (c0 : ℝ) (hc : 0 < c0) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 0 < N) (k : ℕ) (plus : Bool)
    (x d : ℝ × ℝ) (j : Fin N × Fin N) :
    let ℓ := L / (2 : ℝ)^k
    let a := if plus then ((2 : ℝ)^k)⁻¹ • (x - samplePoint L N j)
      else ((2 : ℝ)^k)⁻¹ • (samplePoint L N j - x)
    let v := if plus then ((2 : ℝ)^k)⁻¹ • d else -(((2 : ℝ)^k)⁻¹ • d)
    let area : ℂ := (((ℓ / N)^2 : ℝ) : ℂ)
    R.row c0 L N k plus x d j - area * R.signedPlanarAverage c0 ℓ a v =
      area * ∫ τ : ℝ in 0..1, R.peanoWeight τ *
        (torusProbeKernel c0 ℓ (taylorSamplingProfile c0) (a + τ • v) -
          signedTaylorPlanarSampler ℓ (taylorSamplingProfile c0) (a + τ • v)) := by
  dsimp only
  rw [R.row_eq_orientedAverage c0 hc hL hN]
  rw [← R.torusAverage_sub_signedPlanarAverage c0 hc]
  ring

/-- The actual row inherits the inverse-square sampler defect in either
orientation. -/
theorem TaylorReplacement.norm_row_sub_signedPlanarAverage_le
    (c0 : ℝ) (hc : 0 < c0) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ ∀ {L : ℝ} (hL : 0 < L)
      {N : ℕ} (hN : 0 < N) (k : ℕ), 1 ≤ L / (2 : ℝ)^k →
      ∀ (R : TaylorReplacement) (plus : Bool) (x d : ℝ × ℝ)
        (j : Fin N × Fin N),
      let ℓ := L / (2 : ℝ)^k
      let a := if plus then ((2 : ℝ)^k)⁻¹ • (x - samplePoint L N j)
        else ((2 : ℝ)^k)⁻¹ • (samplePoint L N j - x)
      let v := if plus then ((2 : ℝ)^k)⁻¹ • d else -(((2 : ℝ)^k)⁻¹ • d)
      ‖R.row c0 L N k plus x d j - (((ℓ / N)^2 : ℝ) : ℂ) *
        R.signedPlanarAverage c0 ℓ a v‖ * Real.exp (b * Real.sqrt (quotientRadius ℓ a)) ≤
        (ℓ / N)^2 * ((A / ℓ^2) * Real.exp (b * Real.sqrt ‖v‖)) := by
  obtain ⟨A,b,hA,hb,h⟩ := TaylorReplacement.norm_torusAverage_sub_signedPlanarAverage_le c0 hc
  refine ⟨A,b,hA,hb,?_⟩
  intro L hL N hN k hℓ R plus x d j
  dsimp only
  rw [R.row_eq_orientedAverage c0 hc hL hN, ← mul_sub, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc
    _ = (L / (2 : ℝ)^k / N)^2 *
      (‖(∫ τ : ℝ in 0..1, R.peanoWeight τ * torusProbeKernel c0 (L / (2 : ℝ)^k)
        (taylorSamplingProfile c0) ((if plus then ((2 : ℝ)^k)⁻¹ • (x - samplePoint L N j)
        else ((2 : ℝ)^k)⁻¹ • (samplePoint L N j - x)) + τ •
        (if plus then ((2 : ℝ)^k)⁻¹ • d else -(((2 : ℝ)^k)⁻¹ • d)))) -
        R.signedPlanarAverage c0 (L / (2 : ℝ)^k)
        (if plus then ((2 : ℝ)^k)⁻¹ • (x - samplePoint L N j)
        else ((2 : ℝ)^k)⁻¹ • (samplePoint L N j - x))
        (if plus then ((2 : ℝ)^k)⁻¹ • d else -(((2 : ℝ)^k)⁻¹ • d))‖ *
        Real.exp (b * Real.sqrt (quotientRadius (L / (2 : ℝ)^k)
          (if plus then ((2 : ℝ)^k)⁻¹ • (x - samplePoint L N j)
          else ((2 : ℝ)^k)⁻¹ • (samplePoint L N j - x))))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h hℓ R _ _) (sq_nonneg _)

end TiltedIsing.Impl.Reference.GMT20Parameters
