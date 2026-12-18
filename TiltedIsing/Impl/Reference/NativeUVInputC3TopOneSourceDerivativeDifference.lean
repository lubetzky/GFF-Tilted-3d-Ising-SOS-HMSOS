-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopScalarDerivativeDifference
import TiltedIsing.Impl.Reference.NativeUVInputC3TopAnchorMass
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerTrace
import Mathlib.Tactic

/-! # One-source coupling-derivative cutoff bound on the transported band -/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The signed one-source cutoff difference costs the signed trace
difference and one changed incoming factor per mixed product.
The weighted norm is taken with the source anchor, and the scalar
factor is measured after Gaussian convolution. -/
theorem nativeUVC3TopOneSource_derivativeDifference_le
    (r : ℕ) (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ) (hh : h ≤ M+1) (hh' : h ≤ M'+1)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (hev : ∀ z, nativeUVTorusPotential L width hL hw (-z) = nativeUVTorusPotential L width hL hw z)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖nativeUVTorusPotential L width hL hw z‖ ≤ C)
    (κ : ℝ) (hκ : 0 ≤ κ) (χ : Fin 1 → Bool) (α : Fin 2 → Bool × Bool) :
    let v := nativeUVTorusPotential L width hL hw
    let B := nativeUVC3TopOneSourceMass L κ
    let Y := nativeUVC3TopSmoothedScalarMass L κ v hv
    let U k t n (c : Fin 1 → Bool) (d : Fin 2 → Bool × Bool) :=
      nativeUVC3TopCoefficient L width hL hw t h n k c d (.inr (0 : Fin 1))
    let V l t n (c : Fin 2 → Bool) :=
      nativeUVC3TopCoefficient L width hL hw t h n l c (Fin.elim0 : Fin 0 → Bool × Bool) (.inr 1)
    let F k l := ∑ c : Fin 1 → Bool, ∑ c' : Fin 2 → Bool, ∑ d : Fin 2 → Bool × Bool,
      (B (U k top M c d - U k top' M' c d) * Y (V l top M c') +
        B (U k top' M' c d) * Y (V l top M c' - V l top' M' c'))
    let χ' := Fin.addCases χ (fun i : Fin 2 => decide (i = 0))
    let b := (3 : ℕ).choose (Finset.univ.filter fun i => χ' i = true).card
    let qpos := (Finset.univ.filter fun i => χ i = true).card
    let qneg := (Finset.univ.filter fun i => χ i = false).card
    let j : Fin 2 ⊕ Fin 1 := .inl 0
    let Z t n := (b : ℂ) • nativeUVC3TopCoefficient L width hL hw t h n r χ' α (referenceUV_keepSourcePair j)
    (↑(r+1 : ℕ) : ℝ≥0∞) * B (U (r+1) top M χ α - U (r+1) top' M' χ α) ≤
      ENNReal.ofReal ((qpos + 1 : ℝ)*(qneg + 1 : ℝ)*C) *
        (∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(Z top M-Z top' M').variation) +
      4 * ∑ k ∈ Finset.range (r+1), F k (r-k) := by
  intro v B Y U V F χ' b qpos qneg j Z
  let W t n := nativeUVC3TopCoefficient L width hL hw t h n (r+1) χ α j
  let P t n := nativeUVC3TopPinnedSourceSplitProduct (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1)
    r L width hL hw t h n χ α j
  let Q t n := nativeUVC3TopPinnedSourceSplitProduct (f₁ := 0) (f₂ := 2) (q₁ := 1) (q₂ := 0)
    r L width hL hw t h n χ α j
  let T := referenceUV_torusSourcePairTrace L v χ j
  let E := ∑ k ∈ Finset.range (r+1), F k (r-k)
  have hZ t n : IsFiniteMeasure (Z t n).variation := by
    unfold Z
    rw [VectorMeasure.variation_smul]
    have : Nonempty (Fin (r+3)) := ⟨⟨0, by omega⟩⟩
    have := topCoefficient_finiteVariation (r := r) L hL width hw hv t h n χ' α
      (referenceUV_keepSourcePair j)
    infer_instance
  have := hZ top M
  have := hZ top' M'
  have : IsFiniteMeasure (Z top M-Z top' M').variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hidentity t n (hn : h ≤ n+1) : (↑(r+1) : ℂ) • W t n =
      T (Z t n) + (2 : ℂ) • (P t n+Q t n) :=
    nativeUVC3TopOneSource_couplingDerivative r L width hL hw t h n hn hv hev χ α j
  have htrace : T (Z top M-Z top' M') = T (Z top M)-T (Z top' M') :=
    referenceUV_torusSourcePairTrace_sub L v hv χ j (Z top M) (Z top' M')
  have H : (↑(r+1) : ℂ) • (W top M-W top' M') =
      T (Z top M-Z top' M') + (2 : ℂ) • ((P top M-P top' M')+(Q top M-Q top' M')) := by
    rw [smul_sub, hidentity top M hh, hidentity top' M' hh', htrace,
      add_sub_add_comm, ← smul_sub, add_sub_add_comm]
  have hprod := nativeUVC3TopMixedSplitProduct_difference_mass_le r L width hL hw
    top top' h M M' hv hev κ hκ χ α 0
  change B (P top M-P top' M') ≤ E ∧ B (Q top M-Q top' M') ≤ E at hprod
  have hT := referenceUV_torusSourcePairTrace_steinerVariation_le L v hv C hC hbound
    χ j κ hκ (Z top M-Z top' M')
  have hadd (K₁ K₂ : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ) : B (K₁+K₂) ≤ B K₁+B K₂ :=
    (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans_eq (lintegral_add_measure _ _ _)
  have hmul (k : ℕ) (K : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ) :
      B ((k : ℂ) • K) = (k : ℝ≥0∞)*B K := by
    unfold B nativeUVC3TopOneSourceMass
    rw [VectorMeasure.variation_smul, lintegral_smul_measure, Complex.nnnorm_natCast]
    rfl
  have : Nonempty (Fin ((r+1)+1)) := ⟨⟨0, by omega⟩⟩
  have hanchor : B (U (r+1) top M χ α - U (r+1) top' M' χ α) = B (W top M-W top' M') :=
    nativeUVC3TopCoefficient_difference_steinerMass_reanchor (r := r+1) L width hL hw
      top top' h M M' hv κ (by decide : Even 2) χ α (.inr 0) j
  rw [hanchor, ← hmul, H]
  refine (hadd _ _).trans (add_le_add hT ?_)
  rw [show B ((2 : ℂ) • ((P top M-P top' M')+(Q top M-Q top' M'))) =
      2 * B ((P top M-P top' M')+(Q top M-Q top' M')) from hmul 2 _]
  exact ((mul_le_mul' le_rfl (hadd _ _)).trans
    (mul_le_mul' le_rfl (add_le_add hprod.1 hprod.2))).trans_eq (by change 2*(E+E) = 4*E; ring)

end TiltedIsing.Impl.Reference
