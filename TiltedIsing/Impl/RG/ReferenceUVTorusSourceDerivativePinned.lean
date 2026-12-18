-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusDerivativePinning
public import TiltedIsing.Impl.RG.ReferenceUVTorusSourceSplitPinning
import TiltedIsing.Impl.RG.ReferenceUVTorusOneSourceDerivativeIdentity
import TiltedIsing.Impl.RG.ReferenceUVTorusTwoSourceDerivativeIdentity
import Mathlib.Tactic

/-! # Pinned coupling derivatives in the one- and two-source sectors -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- The order-by-order pinned one-source quadratic identity, with the trace and both marked products and their factors. -/
theorem referenceUV_torusOneSource_couplingDerivative
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (hM : h+(n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin 1 → Bool) (α : Fin 2 → Bool × Bool) (j : Fin 2 ⊕ Fin 1) :
    (↑(r+1) : ℂ) • referenceUV_torusCoefficient (r := r+1) L hL v χ α M h n j =
      referenceUV_torusCoefficientTrace (r := r) L hL v χ α M h n j +
      (2 : ℂ) • (referenceUV_torusPinnedSourceSplitProduct (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1)
        r L hL M h n v χ α j +
        referenceUV_torusPinnedSourceSplitProduct (f₁ := 0) (f₂ := 2) (q₁ := 1) (q₂ := 0)
          r L hL M h n v χ α j) := by
  let A := referenceUV_torusRestoredSourceSplitProduct (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1)
    r L hL M h n v χ α j
  let B := referenceUV_torusRestoredSourceSplitProduct (f₁ := 0) (f₂ := 2) (q₁ := 1) (q₂ := 0)
    r L hL M h n v χ α j
  let A' := referenceUV_torusPinnedSourceSplitProduct (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1)
    r L hL M h n v χ α j
  let B' := referenceUV_torusPinnedSourceSplitProduct (f₁ := 0) (f₂ := 2) (q₁ := 1) (q₂ := 0)
    r L hL M h n v χ α j
  let wrap := referenceUV_wrappedCoefficientReanchor L j
  have hA : wrap A = (L : ℂ)^2 • A' :=
    referenceUV_torusRestoredSourceSplitProduct_wrapped_eq_pinned (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1)
      r L hL M h n v hv χ α j (by decide) (by decide)
  have hB : wrap B = (L : ℂ)^2 • B' :=
    referenceUV_torusRestoredSourceSplitProduct_wrapped_eq_pinned (f₁ := 0) (f₂ := 2) (q₁ := 1) (q₂ := 0)
      r L hL M h n v hv χ α j (by decide) (by decide)
  have hp : wrap ((2 : ℂ) • (A+B)) = (L : ℂ)^2 • ((2 : ℂ) • (A'+B')) := by
    change referenceUV_wrappedCoefficientReanchor L j ((2 : ℂ) • (A+B)) = _
    rw [referenceUV_wrappedCoefficientReanchor_smul, map_add]
    change (2 : ℂ) • (wrap A + wrap B) = _
    rw [hA, hB, ← smul_add, smul_comm]
  have hr := referenceUV_torusRestoredOneSource_couplingDerivative r L hL M h n hM v hv hev χ α j
  have H := referenceUV_torusCoefficient_couplingDerivative_of_restored
    r L hL M h n v hv χ α j _ _ hp hr
  have hc : (Finset.univ.filter fun i => χ i = true).card ≤ 1 :=
    (Finset.card_filter_le _ _).trans_eq (by simp)
  have hm : (1 : ℕ).choose (Finset.univ.filter fun i => χ i = true).card = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h | h <;> rw [h] <;> decide
  dsimp only at H
  simpa only [hm, Nat.cast_one, one_mul, one_smul] using H

set_option backward.isDefEq.respectTransparency false in
/-- The order-by-order pinned two-source scalar identity before
convolution by the potential, with the exact source
multidegree normalization. -/
theorem referenceUV_torusTwoSource_couplingDerivative
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (hM : h+(n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin 2 → Bool) (α : Fin 0 → Bool × Bool) (j : Fin 0 ⊕ Fin 2) :
    (↑(r+1) : ℂ) • referenceUV_torusCoefficientMultidegree (r := r+1) L hL v χ α M h n j =
      referenceUV_torusCoefficientTrace (r := r) L hL v χ α M h n j +
      (((2 : ℕ).choose (Finset.univ.filter fun i => χ i = true).card : ℂ) * 4) •
        referenceUV_torusPinnedSourceSplitProduct (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1)
          r L hL M h n v χ α j := by
  let A := referenceUV_torusRestoredSourceSplitProduct (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1)
    r L hL M h n v χ α j
  let A' := referenceUV_torusPinnedSourceSplitProduct (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1)
    r L hL M h n v χ α j
  let wrap := referenceUV_wrappedCoefficientReanchor L j
  have hA : wrap A = (L : ℂ)^2 • A' :=
    referenceUV_torusRestoredSourceSplitProduct_wrapped_eq_pinned (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1)
      r L hL M h n v hv χ α j (by decide) (by decide)
  have hp : wrap ((4 : ℂ) • A) = (L : ℂ)^2 • ((4 : ℂ) • A') := by
    change referenceUV_wrappedCoefficientReanchor L j ((4 : ℂ) • A) = _
    rw [referenceUV_wrappedCoefficientReanchor_smul]
    change (4 : ℂ) • wrap A = _
    rw [hA, smul_comm]
  have hr := referenceUV_torusRestoredTwoSource_couplingDerivative r L hL M h n hM v hv hev χ α j
  have H := referenceUV_torusCoefficient_couplingDerivative_of_restored
    r L hL M h n v hv χ α j _ _ hp hr
  dsimp only at H
  simpa only [referenceUV_torusCoefficientMultidegree, smul_smul,
    mul_comm (↑(r+1) : ℂ)] using H

end TiltedIsing.Impl.RG
