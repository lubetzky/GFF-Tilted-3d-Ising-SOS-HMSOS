-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellIrrelevant
public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellScalar
public import TiltedIsing.Impl.RG.ReferenceUVTorusNormalizedScalarShell
import TiltedIsing.Impl.RG.ReferenceUVTorusScalarIncrementReadout

/-! # Normalized C.3 UV one-step inequalities -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- At an ordinary shell of the compact-width C.3 restart, the weighted
irrelevant norm satisfies the (5/8) estimate and every positive source
order obeys the scalar shell bound. The top dilation is held fixed and the
line budget is for the canonical shell actually being integrated. -/
theorem nativeUVC3Input_oneStep_of_shellBudget
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hL₁ : 1 ≤ L)
    (top : NativeUVC3TopDilation) (M h : ℕ) (hh : 1 ≤ h) (hM : h ≤ M)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (κ ε b C : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hb : 0 < b) (hC : 0 ≤ C)
    (hreserve : Real.sqrt 1000 * ε ≤ 1/64)
    (hEdge : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M+1) h ω κ z ∂volume) ≤
      ENNReal.ofReal (C * (2 : ℝ)^(-(h : ℤ)))) (γ : ℝ≥0∞) :
    let lam := ENNReal.ofReal (C/1000)
    let mass (k : ℕ) := nativeUVC3TopSteinerInputMass L width hL hw top M k κ
      (referenceUV_fermionFugacity ε k)
    let T := referenceUV_uvNormScale h *
      referenceUV_uvJointMass γ (referenceUV_sourceFugacity b h) (mass h)
    let I (k : ℕ) := referenceUV_uvNormScale k *
      referenceUV_uvIrrelevantJointMass γ (referenceUV_sourceFugacity b k) (mass k)
    lam*T ≤ 1 →
    I (h-1) ≤ (5/8 : ℝ≥0∞) * I h + 2 * lam * T^2 ∧
    ∀ (m : ℕ) (j : Fin m),
      (∑' r, γ^r * nativeUVFamilyMass (f := 0) (referenceUV_torusSteinerWeight L κ)
        (fun χ α => nativeUVC3TopCoefficient L width hL hw top (h-1) M r χ α (.inr j) -
          nativeUVC3TopCoefficient L width hL hw top h M r χ α (.inr j))) ≤
        ENNReal.ofReal (b⁻¹^m * (2 : ℝ)^((h : ℤ) * (2 - (m : ℤ)))) *
          ((1/32 : ℝ≥0∞) * T + lam * T^2 / 2) := by
  classical
  intro lam mass T I hsmall
  let A := referenceUV_fermionFugacity ε h
  let ζ := referenceUV_sourceFugacity b h
  let μ := C * (2 : ℝ)^(-(h : ℤ))
  let τ := referenceUV_uvNormScale h
  let N := referenceUV_uvJointMass γ ζ (mass h)
  let NI := referenceUV_uvIrrelevantJointMass γ ζ (mass h)
  have hlam : ENNReal.ofReal (μ/(1000*(2 : ℝ)^h)) = lam*τ := by
    exact_mod_cast referenceUV_shellBranchingParameter_eq_scaled C (h : ℤ)
  have hN : ENNReal.ofReal (μ/(1000*(2 : ℝ)^h))*N ≤ 1 := by
    rw [hlam, mul_assoc]
    exact hsmall
  obtain ⟨hA, hr, hs, hl⟩ := referenceUV_uvReserves_of_small ε hε (h : ℤ) hreserve
  have hμ : 0 ≤ μ := by dsimp [μ]; positivity
  constructor
  · have H := nativeUVC3TopCanonicalIrrelevantShell_summedNorm_le L width hL hw hL₁ top M h hh hM hv
      κ μ A hκ hμ hA (by exact_mod_cast hr) (by exact_mod_cast hs) (by exact_mod_cast hl)
      hEdge γ ζ hN
    rw [hlam] at H
    let Out := referenceUV_uvIrrelevantJointMass γ (ζ/2)
      (nativeUVC3TopSteinerInputMass L width hL hw top M (h-1) κ (A/Real.sqrt 2))
    have hraw : 4*Out ≤ (5/8 : ℝ≥0∞)*NI + 2*(lam*τ)*N^2 := by
      simpa only [Out, NI, N, mass, A, referenceUV_uvIrrelevantJointMass, referenceUV_uvJointMass,
        ENNReal.tsum_mul_left] using H
    have hpred : ((h-1 : ℕ) : ℤ) = (h : ℤ)-1 := by omega
    change referenceUV_uvNormScale ((h-1 : ℕ) : ℤ) * referenceUV_uvIrrelevantJointMass γ
      (referenceUV_sourceFugacity b ((h-1 : ℕ) : ℤ))
      (nativeUVC3TopSteinerInputMass L width hL hw top M (h-1) κ
        (referenceUV_fermionFugacity ε ((h-1 : ℕ) : ℤ))) ≤ _
    rw [hpred, referenceUV_uvNormScale_pred, referenceUV_sourceFugacity_pred, referenceUV_fermionFugacity_pred]
    change (4*τ)*Out ≤ (5/8 : ℝ≥0∞)*(τ*NI) + 2*lam*(τ*N)^2
    calc
      _ = τ*(4*Out) := by ac_rfl
      _ ≤ τ*((5/8 : ℝ≥0∞)*NI + 2*(lam*τ)*N^2) := mul_le_mul' le_rfl hraw
      _ = _ := by rw [mul_add, mul_pow, pow_two τ]; ac_rfl
  · intro m j
    let W (r : ℕ) (χ : Fin m → Bool) (α : Fin 0 → Bool × Bool) :=
      nativeUVC3TopCoefficient L width hL hw top (h-1) M r χ α (.inr j) -
        nativeUVC3TopCoefficient L width hL hw top h M r χ α (.inr j)
    have H := nativeUVC3TopScalarShell_summedVariation_le L width hL hw hL₁ top M h hh hM
      hv κ μ A hκ hμ hA (by exact_mod_cast hr) (by exact_mod_cast hs) (by exact_mod_cast hl)
      hEdge γ ζ m j hN
    rw [hlam] at H
    have hscaled : referenceUV_uvScalarMass L κ γ ζ h W ≤ (1/32 : ℝ≥0∞)*T + lam*T^2/2 := by
      unfold referenceUV_uvScalarMass
      refine (mul_le_mul' (a := τ) (b := τ) le_rfl H).trans_eq ?_
      change τ*((1/32 : ℝ≥0∞)*N + (lam*τ)*N^2/2) =
        (1/32 : ℝ≥0∞)*(τ*N) + lam*(τ*N)^2/2
      rw [mul_add, mul_pow, pow_two τ]
      simp only [div_eq_mul_inv]
      congr 1 <;> ac_rfl
    have hscale := referenceUV_uvScalarSeries_le_of_normalizedMass L κ γ h b hb _ W hscaled
    rw [mul_comm (h : ℤ) (2 - (m : ℤ))]
    simpa only [nativeUVFamilyMass, W] using hscale

end TiltedIsing.Impl.Reference
