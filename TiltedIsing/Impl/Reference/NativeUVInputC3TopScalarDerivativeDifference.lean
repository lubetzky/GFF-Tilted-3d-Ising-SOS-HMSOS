-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopMarkedCoupling
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopProjectedDifference
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import TiltedIsing.Impl.RG.ReferenceUVTorusScalarDerivativeMass
import Mathlib.Tactic

/-! # Smoothed scalar coupling-derivative cutoff bound on the transported band -/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- At each coupling order the signed difference of the two
scalar equations is bounded by the four-source trace difference
and the two mixed difference convolutions. -/
theorem nativeUVC3TopTwoSource_smoothedDerivativeDifference_le
    (r : ℕ) (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ) (hh : h ≤ M+1) (hh' : h ≤ M'+1)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (hev : ∀ z, nativeUVTorusPotential L width hL hw (-z) = nativeUVTorusPotential L width hL hw z)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖nativeUVTorusPotential L width hL hw z‖ ≤ C)
    (κ : ℝ) (hκ : 0 ≤ κ) (χ : Fin 2 → Bool) (j : Fin 0 ⊕ Fin 2) :
    let v := nativeUVTorusPotential L width hL hw
    let ρ : VectorMeasure (ReferenceUVSquareTorus L) ℂ := volume.withDensityᵥ v
    let w := referenceUV_torusScalarEdgeWeight L κ
    let Y := nativeUVC3TopSmoothedScalarMass L κ v hv
    let U k t n (c : Fin 2 → Bool) := nativeUVC3TopCoefficient L width hL hw t h n k c
      (Fin.elim0 : Fin 0 → Bool × Bool) (.inr 1)
    let F k l := ∑ c : Fin 2 → Bool, ∑ d : Fin 2 → Bool,
      (Y (U k top M c - U k top' M' c) * Y (U l top M d) +
        Y (U k top' M' c) * Y (U l top M d - U l top' M' d))
    let B t n := nativeUVC3TopCoefficient L width hL hw t h n (r+1) χ
      (Fin.elim0 : Fin 0 → Bool × Bool) j
    let qpos := (Finset.univ.filter (fun i => χ i = true)).card
    let qneg := (Finset.univ.filter (fun i => χ i = false)).card
    let a := (2 : ℕ).choose qpos
    let χ' : Fin 4 → Bool := fun i => Fin.addCases χ (fun i : Fin 2 => decide (i = 0)) i
    let Z t n := ((4 : ℕ).choose (Finset.univ.filter fun i => χ' i = true).card : ℂ) •
      nativeUVC3TopCoefficient L width hL hw t h n r χ'
        (Fin.elim0 : Fin 0 → Bool × Bool) (referenceUV_keepSourcePair j)
    (↑(r+1 : ℕ) : ℝ≥0∞) * a * Y (B top M-B top' M') ≤
      (ENNReal.ofReal ((qpos + 1 : ℝ)*(qneg + 1 : ℝ)*C) *
        ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(Z top M-Z top' M').variation) * (∫⁻ z, w z ∂ρ.variation) +
      ((a : ℝ≥0∞)*4) * ∑ k ∈ Finset.range (r+1), F k (r-k) := by
  intro v ρ w Y U F B qpos qneg a χ' Z
  let α : Fin 0 → Bool × Bool := Fin.elim0
  have := referenceUV_torusContinuousDensity_finiteVariation L v hv
  let S := referenceUV_torusScalarSmoothDisplacement L ρ
  let P t n := nativeUVC3TopPinnedSourceSplitProduct (f₁ := 0) (f₂ := 0) (q₁ := 1)
    (q₂ := 1) r L width hL hw t h n χ α j
  let T := referenceUV_torusSourcePairTrace L v χ j
  let b : ℂ := (↑(r+1) : ℂ)*(a : ℂ)
  let c : ℂ := (a : ℂ)*4
  have hZ t n : IsFiniteMeasure (Z t n).variation := by
    unfold Z
    rw [VectorMeasure.variation_smul]
    have : Nonempty (Fin (r+4)) := ⟨⟨0, by omega⟩⟩
    have := topCoefficient_finiteVariation (r := r) L hL width hw hv t h n χ' α
      (referenceUV_keepSourcePair j)
    infer_instance
  have : IsFiniteMeasure (Z top M-Z top' M').variation := by
    have := hZ top M
    have := hZ top' M'
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hidentity t n (hn : h ≤ n+1) : b • B t n = T (Z t n) + c • P t n := by
    rw [show b • B t n = (↑(r+1) : ℂ) • ((a : ℂ) • B t n) from (smul_smul _ _ _).symm]
    exact nativeUVC3TopTwoSource_couplingDerivative r L width hL hw t h n hn hv hev χ α j
  have htrace : T (Z top M-Z top' M') = T (Z top M)-T (Z top' M') := by
    have := hZ top M
    have := hZ top' M'
    exact referenceUV_torusSourcePairTrace_sub L v hv χ j (Z top M) (Z top' M')
  have H : b • S (B top M-B top' M') = S (T (Z top M-Z top' M')) + c • S (P top M-P top' M') := by
    have he := congrArg S (congrArg₂ (· - ·) (hidentity top M hh) (hidentity top' M' hh'))
    simp only [map_sub, map_smul, map_add] at he ⊢
    rw [htrace, map_sub]
    rw [add_sub_add_comm, ← smul_sub, ← smul_sub] at he
    exact he
  have hA := referenceUV_torusScalarTrace_smoothedVariation_le L v hv C hC hbound χ j κ hκ (Z top M-Z top' M')
  have hB := nativeUVC3TopScalarSplitProduct_difference_smoothedMass_le
    r L width hL hw top top' h M M' hv hev κ hκ χ α j
  have ht (u : ℂ) (ν : VectorMeasure (ReferenceUVSquareTorus L) ℂ) :
      (∫⁻ z, w z ∂(u • ν).variation) = (‖u‖₊ : ℝ≥0∞) * ∫⁻ z, w z ∂ν.variation := by
    rw [VectorMeasure.variation_smul, lintegral_smul_measure]
    rfl
  have hnrm (k : ℕ) : (‖(k : ℂ)‖₊ : ℝ≥0∞) = k := by
    rw [Complex.nnnorm_natCast, ENNReal.coe_natCast]
  have hb : (‖b‖₊ : ℝ≥0∞) = (↑(r+1 : ℕ) : ℝ≥0∞)*a := by
    unfold b
    rw [nnnorm_mul, ENNReal.coe_mul, hnrm, hnrm]
  have hc : (‖c‖₊ : ℝ≥0∞) = (a : ℝ≥0∞)*4 := by
    unfold c
    rw [nnnorm_mul, ENNReal.coe_mul, hnrm, show (4 : ℂ) = (↑(4 : ℕ) : ℂ) from rfl, hnrm]
    rfl
  calc
    _ = ∫⁻ z, w z ∂(b • (S (B top M-B top' M'))).variation := by
      rw [ht, hb]
      rfl
    _ = ∫⁻ z, w z ∂(S (T (Z top M-Z top' M')) + c • S (P top M-P top' M')).variation := by rw [H]
    _ ≤ (∫⁻ z, w z ∂(S (T (Z top M-Z top' M'))).variation) + ∫⁻ z, w z ∂(c • S (P top M-P top' M')).variation :=
      (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans_eq (lintegral_add_measure _ _ _)
    _ ≤ _ := by rw [ht, hc]; exact add_le_add hA (mul_le_mul' le_rfl hB)

end TiltedIsing.Impl.Reference
