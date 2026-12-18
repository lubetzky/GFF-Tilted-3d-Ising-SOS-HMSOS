-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputStatement
public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarIncrementReadout

/-! # The native UV one-step inequalities with an output anchor -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The proof of Lemma 5.49 [`lem:gaussian-uv-input`] for the nonconstant action and for every positive scalar
source order. This specializes the normalized step to the complete
band `(h,M]` using the same Gaussian above and below the step. -/
theorem nativeUVInput_oneStep_of_shellBudget
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hside : 8 ≤ L)
    (w : ℝ) (hw : 0 < w) (M h : ℕ) (hh : 1 ≤ h) (hM : h ≤ M)
    (κ ε b C : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hb : 0 < b) (hC : 0 ≤ C)
    (hv : Continuous (nativeUVTorusPotential L w hL hw))
    (hreserve : Real.sqrt 1000 * ε ≤ 1/64)
    (hEdge : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω κ z ∂volume) ≤
      ENNReal.ofReal (C * (2 : ℝ)^(-(h : ℤ)))) (γ : ℝ≥0∞) :
    let v := nativeUVTorusPotential L w hL hw
    let lam := ENNReal.ofReal (C/1000)
    let mass (k : ℤ) (n : ℕ) := referenceUV_torusSteinerInputMass L hL v M k n κ
      (referenceUV_fermionFugacity ε k)
    let total := referenceUV_uvNormScale h *
      referenceUV_uvJointMass γ (referenceUV_sourceFugacity b h) (mass h (M-h))
    let irr (k : ℤ) (n : ℕ) := referenceUV_uvNormScale k *
      referenceUV_uvIrrelevantJointMass γ (referenceUV_sourceFugacity b k) (mass k n)
    lam * total ≤ 1 →
    irr ((h : ℤ)-1) (M-(h-1)) ≤ (5/8 : ℝ≥0∞) * irr h (M-h) + 2 * lam * total^2 ∧
    ∀ (m : ℕ) (j : Fin m),
      (∑' r, γ^r * nativeUVFamilyMass (f := 0) (referenceUV_torusSteinerWeight L κ)
        (fun χ α =>
          nativeUVCoefficient L hL w hw (h-1) M r χ α (.inr j) -
          nativeUVCoefficient L hL w hw h M r χ α (.inr j))) ≤
        ENNReal.ofReal (b⁻¹^m * (2 : ℝ)^((h : ℤ) * (2 - (m : ℤ)))) *
          ((1/32 : ℝ≥0∞) * total + lam * total^2 / 2) := by
  intro v lam mass total irr hsmall
  have hside' : 1 ≤ L := (by norm_num : (1 : ℝ) ≤ 8).trans hside
  have hcast : (h : ℤ) + ((M-h : ℕ) : ℤ) ≤ (M : ℤ) := by omega
  have hpred : ((h-1 : ℕ) : ℤ) = (h : ℤ)-1 := by omega
  have hn : M-(h-1) = 1+(M-h) := by omega
  constructor
  · rw [hn]
    exact referenceUV_torusNormalizedShell_irrelevant_le L hL hside' M h (by omega)
      (M-h) hcast v hv κ ε b C hκ hε hC hreserve hEdge γ hsmall
  · intro m j
    let W (r : ℕ) (χ : Fin m → Bool) (α : Fin 0 → Bool × Bool) :=
      referenceUV_torusCoefficient (r := r) L hL v χ α M ((h : ℤ)-1) (1+(M-h)) (.inr j) -
        referenceUV_torusCoefficient (r := r) L hL v χ α M h (M-h) (.inr j)
    have hnorm := referenceUV_torusNormalizedShell_scalar_le L hL hside' M h (by omega)
      (M-h) hcast v hv κ ε b C hκ hε hC hreserve hEdge γ m j hsmall
    have hscale := referenceUV_uvScalarSeries_le_of_normalizedMass L κ γ h b hb
      ((1/32 : ℝ≥0∞) * total + lam * total^2/2) W hnorm
    rw [mul_comm (h : ℤ) (2 - (m : ℤ))]
    simpa only [nativeUVFamilyMass, nativeUVCoefficient, hpred, hn, v, W] using hscale

end TiltedIsing.Impl.Reference
