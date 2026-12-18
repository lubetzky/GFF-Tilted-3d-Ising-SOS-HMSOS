-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopDerivativePinning
import TiltedIsing.Impl.Reference.NativeUVInputC3TopDerivativeIdentity
import Mathlib.Tactic

/-! # Signed pinned coupling identities for the marginal source coefficients -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The one-source quadratic derivative on the transported C.3 band
is the pinned trace of the two added sources plus the two ordered
products of the one-source quadratic and two-source scalar kernels
(the proof of Lemma 5.49 [`lem:gaussian-uv-input`]). -/
theorem nativeUVC3TopOneSource_couplingDerivative
    (r : ℕ) (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top : NativeUVC3TopDilation) (h M : ℕ) (hh : h ≤ M+1)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (hev : ∀ z, nativeUVTorusPotential L width hL hw (-z) = nativeUVTorusPotential L width hL hw z)
    (χ : Fin 1 → Bool) (α : Fin 2 → Bool × Bool) (j : Fin 2 ⊕ Fin 1) :
    let v := nativeUVTorusPotential L width hL hw
    let χ' := Fin.addCases χ (fun i : Fin 2 => decide (i = 0))
    let b := (1+2).choose (Finset.univ.filter fun i => χ' i = true).card
    (↑(r+1) : ℂ) • nativeUVC3TopCoefficient L width hL hw top h M (r+1) χ α j =
      referenceUV_torusSourcePairTrace L v χ j
        ((b : ℂ) • nativeUVC3TopCoefficient L width hL hw top h M r χ' α (referenceUV_keepSourcePair j)) +
      (2 : ℂ) • (nativeUVC3TopPinnedSourceSplitProduct (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1)
        r L width hL hw top h M χ α j +
        nativeUVC3TopPinnedSourceSplitProduct (f₁ := 0) (f₂ := 2) (q₁ := 1) (q₂ := 0)
          r L width hL hw top h M χ α j) := by
  intro v χ' b
  let P := nativeUVC3TopFullSourceSplitProduct (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1)
    r L hL top h M v χ α j
  let Q := nativeUVC3TopFullSourceSplitProduct (f₁ := 0) (f₂ := 2) (q₁ := 1) (q₂ := 0)
    r L hL top h M v χ α j
  let P' := nativeUVC3TopPinnedSourceSplitProduct (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1)
    r L width hL hw top h M χ α j
  let Q' := nativeUVC3TopPinnedSourceSplitProduct (f₁ := 0) (f₂ := 2) (q₁ := 1) (q₂ := 0)
    r L width hL hw top h M χ α j
  let wrap := referenceUV_wrappedCoefficientReanchor L j
  have hP : wrap P = (L : ℂ)^2 • P' :=
    nativeUVC3TopFullSourceSplitProduct_wrapped_eq_pinned (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1)
      r L width hL hw top h M hv χ α j (by decide) (by decide)
  have hQ : wrap Q = (L : ℂ)^2 • Q' :=
    nativeUVC3TopFullSourceSplitProduct_wrapped_eq_pinned (f₁ := 0) (f₂ := 2) (q₁ := 1) (q₂ := 0)
      r L width hL hw top h M hv χ α j (by decide) (by decide)
  have hprod : wrap ((2 : ℂ) • (P+Q)) = (L : ℂ)^2 • ((2 : ℂ) • (P'+Q')) := by
    change referenceUV_wrappedCoefficientReanchor L j ((2 : ℂ) • (P+Q)) = _
    rw [referenceUV_wrappedCoefficientReanchor_smul, map_add]
    change (2 : ℂ) • (wrap P + wrap Q) = _
    rw [hP, hQ, ← smul_add, smul_comm]
  have hh' : (h : ℤ) ≤ (M+1 : ℕ) := by exact_mod_cast hh
  have H := nativeUVC3TopCoefficient_couplingDerivative_of_full r L width hL hw top h M
    hv χ α j _ _ hprod
    (nativeUVC3TopFullOneSource_couplingDerivative r L hL top h M hh' v hv hev χ α j)
  have hc : (Finset.univ.filter fun i => χ i = true).card ≤ 1 :=
    (Finset.card_filter_le _ _).trans_eq (by simp)
  have hm : (1 : ℕ).choose (Finset.univ.filter fun i => χ i = true).card = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h₀ | h₁
    · rw [h₀]
      decide
    · rw [h₁]
      decide
  dsimp only at H
  simpa only [hm, Nat.cast_one, one_mul, one_smul] using H

/-- The two-source scalar derivative has the corresponding pinned
trace–product identity before the final Gaussian convolution. Both
the two-source factorial and the chirality multidegree are retained. -/
theorem nativeUVC3TopTwoSource_couplingDerivative
    (r : ℕ) (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top : NativeUVC3TopDilation) (h M : ℕ) (hh : h ≤ M+1)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (hev : ∀ z, nativeUVTorusPotential L width hL hw (-z) = nativeUVTorusPotential L width hL hw z)
    (χ : Fin 2 → Bool) (α : Fin 0 → Bool × Bool) (j : Fin 0 ⊕ Fin 2) :
    let v := nativeUVTorusPotential L width hL hw
    let χ' := Fin.addCases χ (fun i : Fin 2 => decide (i = 0))
    let a := (2 : ℕ).choose (Finset.univ.filter fun i => χ i = true).card
    let b := (2+2).choose (Finset.univ.filter fun i => χ' i = true).card
    (↑(r+1) : ℂ) • ((a : ℂ) • nativeUVC3TopCoefficient L width hL hw top h M (r+1) χ α j) =
      referenceUV_torusSourcePairTrace L v χ j
        ((b : ℂ) • nativeUVC3TopCoefficient L width hL hw top h M r χ' α (referenceUV_keepSourcePair j)) +
      ((a : ℂ) * 4) • nativeUVC3TopPinnedSourceSplitProduct (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1)
        r L width hL hw top h M χ α j := by
  intro v χ' a b
  let P := nativeUVC3TopFullSourceSplitProduct (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1)
    r L hL top h M v χ α j
  let P' := nativeUVC3TopPinnedSourceSplitProduct (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1)
    r L width hL hw top h M χ α j
  let wrap := referenceUV_wrappedCoefficientReanchor L j
  have hP : wrap P = (L : ℂ)^2 • P' :=
    nativeUVC3TopFullSourceSplitProduct_wrapped_eq_pinned (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1)
      r L width hL hw top h M hv χ α j (by decide) (by decide)
  have hprod : wrap ((4 : ℂ) • P) = (L : ℂ)^2 • ((4 : ℂ) • P') := by
    change referenceUV_wrappedCoefficientReanchor L j ((4 : ℂ) • P) = _
    rw [referenceUV_wrappedCoefficientReanchor_smul]
    change (4 : ℂ) • wrap P = _
    rw [hP, smul_comm]
  have hh' : (h : ℤ) ≤ (M+1 : ℕ) := by exact_mod_cast hh
  have H := nativeUVC3TopCoefficient_couplingDerivative_of_full r L width hL hw top h M
    hv χ α j _ _ hprod
    (nativeUVC3TopFullTwoSource_couplingDerivative r L hL top h M hh' v hv hev χ α j)
  dsimp only at H
  simpa only [smul_smul, mul_comm (↑(r+1) : ℂ)] using H

end TiltedIsing.Impl.Reference
