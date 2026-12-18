-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopMarginalDifference
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopScalarSeries
public import TiltedIsing.Impl.Reference.NativeUVInputC3ScalarCutoffMemory
import Mathlib.Tactic

/-! # The marginal cutoff recurrence with signed four-source shell memory -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The signed comparison pays the two upper-cutoff terms and the
summed four-source shell memory. The normalized positive-fermion difference
in the memory is taken at the incoming scale of each shell.

This is the marginal recurrence of the proof of Lemma 5.49 [`lem:gaussian-uv-input`] on the transported
C.3 coefficients, conditional on the absolute and boundary budgets. -/
theorem nativeUVC3TopMarginalDifference_le_of_shellMemory
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hside : 1 ≤ L)
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ) (hh : h ≤ M) (hcut : M ≤ M')
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (hev : ∀ z, nativeUVTorusPotential L width hL hw (-z) = nativeUVTorusPotential L width hL hw z)
    (κ ε ρ C C₀ : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ)
    (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hbound : ∀ z, ‖nativeUVTorusPotential L width hL hw z‖ ≤ C₀)
    (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (hEdge : ∀ k ∈ Finset.Ico h M, ∀ ω,
      (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M'+1) (k+1) ω κ z ∂volume) ≤
        ENNReal.ofReal (C * (2 : ℝ)^(-((k+1 : ℕ) : ℤ))))
    (γ N A Y B T E V : ℝ≥0∞) (hγ : γ ≤ 1) :
    let v := nativeUVTorusPotential L width hL hw
    let lam := ENNReal.ofReal (C/1000)
    let scope (t : NativeUVC3TopDilation) (n k : ℕ) :=
      referenceUV_uvNormScale k * referenceUV_uvJointMass γ (referenceUV_sourceFugacity ρ k)
        (nativeUVC3TopSteinerInputMass L width hL hw t n k κ (referenceUV_fermionFugacity ε k))
    let d (k : ℕ) := nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' k κ
      (referenceUV_fermionFugacity ε k)
    let τ (k : ℕ) := referenceUV_uvNormScale k
    let ζ (k : ℕ) := referenceUV_sourceFugacity ρ k
    let D (k : ℕ) := τ k * referenceUV_uvJointMass γ (ζ k) (d k)
    let I := τ h * referenceUV_uvIrrelevantJointMass γ (ζ h) (d h)
    let memory := ∑ k ∈ Finset.Ico h M, τ (k+1)*D (k+1)
    let a (t : NativeUVC3TopDilation) (n r : ℕ) := ∑ χ : Fin 1 → Bool, ∑ α : Fin 2 → Bool × Bool,
      nativeUVC3TopOneSourceMass L κ (nativeUVC3TopCoefficient L width hL hw t h n r χ α (.inr 0))
    let y (t : NativeUVC3TopDilation) (n : ℕ) := nativeUVC3TopSmoothedScalarDifferenceOrderMass
      L width hL hw hv t ⟨1, by norm_num⟩ h n h κ
    let δy := nativeUVC3TopSmoothedScalarDifferenceOrderMass L width hL hw hv top top' h M M' κ
    let trace := nativeUVC3TopFourSourceDifferenceOrderMass L width hL hw top top' M M M' κ
    let R := 2*(1024*ENNReal.ofReal C₀*(ENNReal.ofReal (ρ^3/ε^2))⁻¹+128*A)
    let K := 4*ENNReal.ofReal C₀*(ENNReal.ofReal ρ ^ 2)⁻¹ +
      ENNReal.ofReal (ε⁻¹^4)*(256*E*(R*A+A*R)) + ENNReal.ofReal (ρ*ε⁻¹^2)*R
    let S := 2*(B+576*ENNReal.ofReal C₀*V*(T+ENNReal.ofReal (ρ⁻¹^4)))
    lam*N ≤ 1 → (1/32 : ℝ≥0∞)+lam*N ≤ 1 →
    (∀ k ∈ Finset.Ico h M, scope top' M' (k+1) ≤ N ∧ scope top M (k+1) ≤ N) →
    (∑' r, γ^r*a top M r) ≤ A → (∑' r, γ^r*a top' M' r) ≤ A →
    (∑' r, γ^r*y top M r) ≤ Y → (∑' r, γ^r*y top' M' r) ≤ Y → γ*128*Y ≤ 1/2 →
    (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(volume.withDensityᵥ v).variation) ≤ V →
    (∫⁻ d, referenceUV_torusProductEdgeWeight L κ d * ‖v (referenceUV_toSquareTorus L (-d))‖ₑ
      ∂(volume.restrict (Metric.closedBall 0 (L/2)))) ≤ E →
    δy 0 ≤ B*τ M → (∑' r, γ^r*trace r) ≤ T*τ M →
    τ h * referenceUV_uvDangerousJointMass γ (ζ h) (d h) ≤ γ*(K*(1+S))*(I+τ M+memory) := by
  intro v lam scope d τ ζ D I memory a y δy trace R K S hN hN' hScope hA hA' hY hY' hYsmall
    hV hE hFree hTrace
  let X := τ M+memory
  let J := T+ENNReal.ofReal (ρ⁻¹^4)
  let traceAt := nativeUVC3TopFourSourceDifferenceOrderMass L width hL hw top top' h M M' κ
  have hTraceAt : (∑' r, γ^r*traceAt r) ≤ J*X := by
    unfold traceAt
    rw [nativeUVC3TopFourSourceDifferenceOrderMass_series]
    have hMemBound := nativeUVC3TopFourSourceMemory_le_of_mass L width hL hw hside top top'
      M M' _ hh hcut hv κ ε ρ C hκ hε hρ hC hsmall hEdge γ N 1 hN hScope
    dsimp only at hMemBound
    have hupper : referenceUV_uvScalarSeries L κ γ (fun r (χ : Fin 4 → Bool) α =>
        nativeUVC3TopCoefficient L width hL hw top' M M' r χ α (.inr 1) -
          nativeUVC3TopCoefficient L width hL hw top M M r χ α (.inr 1)) ≤ T*τ M := by
      rw [← nativeUVC3TopFourSourceDifferenceOrderMass_series]
      exact hTrace
    have hscale (k : ℕ) (hk : k ∈ Finset.Ico h M) :
        ENNReal.ofReal (ρ⁻¹^4 * (2 : ℝ)^(-2*((k+1 : ℕ) : ℤ))) *
          (((1/32 : ℝ≥0∞)+lam*N)*D (k+1)) ≤ ENNReal.ofReal (ρ⁻¹^4)*(τ (k+1)*D (k+1)) := by
      rw [ENNReal.ofReal_mul (by positivity)]
      change (ENNReal.ofReal (ρ⁻¹^4)*τ (k+1))*(((1/32 : ℝ≥0∞)+lam*N)*D (k+1)) ≤ _
      exact (mul_le_mul' le_rfl (mul_le_of_le_one_left' hN')).trans_eq (mul_assoc _ _ _)
    refine hMemBound.trans ((add_le_add hupper (Finset.sum_le_sum hscale)).trans ?_)
    rw [← Finset.mul_sum]
    change T*τ M+ENNReal.ofReal (ρ⁻¹^4)*memory ≤ J*X
    unfold J
    rw [add_mul]
    exact add_le_add (mul_le_mul' le_rfl (le_add_right le_rfl))
      (mul_le_mul' le_rfl (le_add_left le_rfl))
  have hδ : (∑' r, γ^r*δy r) ≤ S*X := by
    let V' := ∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(volume.withDensityᵥ v).variation
    have hSmall' : γ*64*(Y+Y) ≤ 1/2 := (show γ*64*(Y+Y) = γ*128*Y by ring).le.trans hYsmall
    have H := nativeUVC3TopSmoothedScalarDifferenceSeries_le_of_fourSourceMass L width hL hw
      top top' h M M' (by omega) (by omega) hv hev C₀ hC₀ hbound κ hκ γ
      (B*τ M) (J*X) Y Y hFree hTraceAt hY' hY hSmall'
    change (∑' r, γ^r*δy r) ≤ 2*(B*τ M+γ*((576*ENNReal.ofReal C₀*V')*(J*X))) at H
    have hBX : B*τ M ≤ B*X := mul_le_mul' le_rfl (le_add_right le_rfl)
    have hprod : γ*((576*ENNReal.ofReal C₀*V')*(J*X)) ≤ (576*ENNReal.ofReal C₀*V)*(J*X) :=
      (mul_le_of_le_one_left' hγ).trans (mul_le_mul' (mul_le_mul' le_rfl hV) le_rfl)
    exact (H.trans (mul_le_mul' le_rfl (add_le_add hBX hprod))).trans_eq (by unfold S J; ring)
  have H := nativeUVC3TopMarginalDifference_le_of_scalarMass L width hL hw hside
    top top' h M M' (by omega) (by omega) hv hev C₀ hC₀ hbound κ ε ρ hκ hε hρ
    γ A A Y (S*X) E hγ hA hA' hY hδ hYsmall hE
  have hIX : I+S*X ≤ (1+S)*(I+X) := by
    refine (add_le_add (show I ≤ I+X from le_add_right le_rfl)
      (mul_le_mul' le_rfl (show X ≤ I+X from le_add_left le_rfl))).trans_eq ?_
    rw [add_mul, one_mul]
  exact H.trans ((mul_le_mul' le_rfl hIX).trans_eq (by unfold X; ring))

end TiltedIsing.Impl.Reference
