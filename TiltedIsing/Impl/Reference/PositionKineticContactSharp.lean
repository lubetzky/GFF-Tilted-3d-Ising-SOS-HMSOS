-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionContactVariation
import all TiltedIsing.Impl.Reference.PositionContactVariation
import Mathlib.Tactic

/-! # The quadratic contact amplitudes at a depth-uniform engineering cost

`nativePositionContactAmplitudeT_enorm_le_engineeringMass` charges every
contact label with the constant `24 (1 + 2/R)/p_c`,
`p_c = min((a√R)², (a√R)⁴) · min(1, R)`, which grows like `R^{-3}` at
small `R`. For the ordinary labels of degree two (the quadratic, slope and
kinetic labels) only quadratic rows contribute: a bare quadratic row pays
its first moment `1/R` out of its weight `a² R`, and a slope row pays its
coincident mass out of its weight `a² R²`. Both are charged by the
engineering mass with the constant `72/(a² R²)`, and after the `R²` of the
engineering budget the kinetic contact series is bounded uniformly in the
depth. -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- **Depth-uniform cost of the degree-two contacts.** On the torus, for a
positive row in the ordinary sector and an ordinary local label of degree
two, the oriented contact amplitude is at most `‖ζ⁻¹‖ · 72/(a² R²)` times
the pretrim engineering mass of the row, for `R ≤ 1`. -/
theorem nativePositionContactAmplitudeT_enorm_le_engineeringMass_degreeTwo
    {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f (0 : Fin 2).val dirs) (T κ R a : ℝ)
    [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hR : 0 < R) (hR1 : R ≤ 1) (hκ : 0 < κ) (ha : 0 < a) (β : Fin f → Bool × Bool) (ζ : ℂ)
    (U : VectorMeasure ((Fin f ⊕ Fin (0 : Fin 2).val) → ℝ × ℝ) ℂ)
    (l : NativePositionLocalLabel 0) (hl : nativePositionLocalWordLabels.degree 0 l = 2) :
    ‖nativePositionContactAmplitude trim (nativePositionTrimGeometryT T R hR) β ζ U l‖ₑ ≤
      (‖ζ⁻¹‖ₑ * 72 * ENNReal.ofReal ((a^2 * R^2)⁻¹)) *
        (ENNReal.ofReal ((a * Real.sqrt R)^f * R^(ordinaryJetOrder dirs)) *
          ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂U.variation) := by
  classical
  let geom := nativePositionTrimGeometryT T R hR
  let M := ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂U.variation
  let C := ENNReal.ofReal (1/R)
  let S : ℝ≥0∞ := 72 * ENNReal.ofReal (R^(ordinaryJetOrder dirs) / R) * M
  have hC1 : 1 ≤ C := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ hR]; linarith)
  have hSum (hf2 : f = 2) (sign : (Fin f → List (Fin 2)) → ℂ) (hSign : ∀ d, ‖sign d‖ₑ ≤ 24) :
      ‖((trim.contactAmplitudes geom U).map fun (d, a) => sign d * a).sum‖ₑ ≤ S := by
    have hProd (d : Fin f → List (Fin 2)) (z : ℂ) (K : ℝ≥0∞) (hz : ‖z‖ₑ ≤ K) :
        ‖sign d * z‖ₑ ≤ 24 * K := by
      rw [enorm_mul]
      exact mul_le_mul' (hSign d) hz
    cases trim with
    | keep => simp [NativePositionTrim.contactAmplitudes]
    | quadratic hf hm hD =>
      subst f
      simp only [NativePositionTrim.contactAmplitudes, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      have hS : S = 72 * C * M := by
        simp only [S, C, hD, pow_zero, one_div]
      rw [hS]
      calc
        _ ≤ 24 * M + (24 * (C*M) + 24 * (C*M)) :=
          (enorm_add_le _ _).trans (add_le_add
            (hProd _ _ M (nativePositionQuadraticContactT_enorm_le T κ R hR hκ.le U))
            ((enorm_add_le _ _).trans (add_le_add
              (hProd _ _ (C*M) (nativePositionQuadraticSlopeContactT_enorm_le T κ R hR hκ.le U 0))
              (hProd _ _ (C*M) (nativePositionQuadraticSlopeContactT_enorm_le T κ R hR hκ.le U 1)))))
        _ = (24 + 48 * C) * M := by ring
        _ ≤ (72 * C) * M := by
          refine mul_le_mul' ?_ le_rfl
          calc
            (24 : ℝ≥0∞) + 48 * C ≤ 24 * C + 48 * C :=
              add_le_add (le_mul_of_one_le_right' hC1) le_rfl
            _ = 72 * C := by ring
    | slope hf hm hD =>
      subst f
      simp only [NativePositionTrim.contactAmplitudes, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      have hS : S = 72 * M := by
        simp only [S, hD, pow_one, div_self hR.ne', ENNReal.ofReal_one, mul_one]
      rw [hS]
      exact (hProd _ _ M (nativePositionQuadraticContactT_enorm_le T κ R hR hκ.le U)).trans
        (mul_le_mul' (by norm_num : (24 : ℝ≥0∞) ≤ 72) le_rfl)
    | quartic hf _ _ => omega
    | marked _ hm _ => exact absurd hm (by decide)
  by_cases h : f = nativePositionLocalWordLabels.degree 0 l
  swap
  · simp [nativePositionContactAmplitude, h]
  have hf2 : f = 2 := h.trans hl
  simp only [nativePositionContactAmplitude, dite_eq_left h]
  let γ := fun k : Fin f => nativePositionLocalWordLabels.colors 0 l (Fin.cast h k)
  let store := fun k : Fin f => nativePositionLocalWordLabels.directions 0 l (Fin.cast h k)
  let sign (d : Fin f → List (Fin 2)) : ℂ :=
    if h₂ : f = 2 then
      let back := Fin.cast h₂.symm
      nativePositionQuadraticContactSign (β ∘ back) (γ ∘ back) (d ∘ back) (store ∘ back)
    else if h₄ : f = 4 then
      let back := Fin.cast h₄.symm
      nativePositionQuarticContactSign (β ∘ back) (γ ∘ back)
    else 0
  have hSign (d : Fin f → List (Fin 2)) : ‖sign d‖ₑ ≤ 24 := by
    unfold sign
    split
    · exact (nativePositionQuadraticContactSign_enorm_le _ _ _ _).trans (by norm_num)
    · contradiction
  change ‖ζ⁻¹ ^ (f/2) * ((trim.contactAmplitudes geom U).map fun (d, a) => sign d * a).sum‖ₑ ≤ _
  rw [enorm_mul]
  have hZ : ‖ζ⁻¹ ^ (f/2)‖ₑ = ‖ζ⁻¹‖ₑ := by
    rw [hf2]
    norm_num
  rw [hZ]
  have hW : ENNReal.ofReal (R^(ordinaryJetOrder dirs) / R) =
      ENNReal.ofReal ((a^2 * R^2)⁻¹) *
        ENNReal.ofReal ((a * Real.sqrt R)^f * R^(ordinaryJetOrder dirs)) := by
    have hP : (a * Real.sqrt R)^f = a^2 * R := by rw [hf2, mul_pow, Real.sq_sqrt hR.le]
    rw [← ENNReal.ofReal_mul (by positivity), hP]
    congr 1
    field_simp
  calc
    _ ≤ ‖ζ⁻¹‖ₑ * S := mul_le_mul' le_rfl (hSum hf2 sign hSign)
    _ = _ := by
      simp only [S, M, hW]
      ac_rfl

end TiltedIsing.Impl.Reference.Packet7R1
