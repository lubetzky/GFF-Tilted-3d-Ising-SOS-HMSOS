-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusQuarticTraceProductIdentity
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientProductRestore
import TiltedIsing.Impl.RG.ReferenceUVTorusShellAnchoring
import Mathlib.Tactic

/-! # The pinned quartic trace and product -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The actual centered opposite-source quartic product at fixed
coupling order, with the outgoing fermion projection. -/
@[expose] noncomputable def referenceUV_torusQuarticProduct
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (α : Fin 4 → Bool × Bool) (j : Fin 4 ⊕ Fin 0) :
    VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ :=
  referenceUV_symmetrizeCoefficient (fun _ β k =>
    ∑ l ∈ Finset.range (r+1), referenceUV_torusSourceProductPinned L v k
      (referenceUV_torusCoefficient (r := l) L hL v (fun _ : Fin 1 => true)
        (fun i : Fin 2 => β (Fin.castAdd 2 i)) M h n (.inr 0))
      (referenceUV_torusCoefficient (r := r-l) L hL v (fun _ : Fin 1 => false)
        (fun i : Fin 2 => β (Fin.natAdd 2 i)) M h n (.inr 0))) Fin.elim0 α j

set_option backward.isDefEq.respectTransparency false in
/-- Signed centering of the restored quartic product contributes the
area of one common Haar translation. -/
theorem referenceUV_torusRestoredQuarticProduct_wrapped_eq_pinned
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (α : Fin 4 → Bool × Bool) (j : Fin 4 ⊕ Fin 0) :
    referenceUV_wrappedCoefficientReanchor L j (referenceUV_torusRestoredQuarticProduct r L hL M h n v α j) =
      (L : ℂ)^2 • referenceUV_torusQuarticProduct r L hL M h n v α j := by
  let A := fun (β : Fin 4 → Bool × Bool) (k : Fin 4 ⊕ Fin 0) =>
    ∑ l ∈ Finset.range (r+1), referenceUV_torusSourceProductPinned L v k
      (referenceUV_torusCoefficient (r := l) L hL v (fun _ : Fin 1 => true)
        (fun i : Fin 2 => β (Fin.castAdd 2 i)) M h n (.inr 0))
      (referenceUV_torusCoefficient (r := r-l) L hL v (fun _ : Fin 1 => false)
        (fun i : Fin 2 => β (Fin.natAdd 2 i)) M h n (.inr 0))
  have hA (β : Fin 4 → Bool × Bool) (k : Fin 4 ⊕ Fin 0) :
      referenceUV_wrappedCoefficientReanchor L k
        (referenceUV_torusRestoredQuarticOrderedProduct r L hL M h n v β) =
          (L : ℂ)^2 • A β k := by
    unfold A referenceUV_torusRestoredQuarticOrderedProduct
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have H := referenceUV_torusCoefficientProduct_eq_pinnedRestoredProduct (r₁ := l) (r₂ := r-l)
      L hL v hv (fun _ : Fin 1 => true) (fun _ : Fin 1 => false)
      (fun i : Fin 2 => β (Fin.castAdd 2 i)) (fun i : Fin 2 => β (Fin.natAdd 2 i))
      M h n k (by decide) (by decide)
    dsimp only at H
    rw [Fin.eq_zero (Fin.last 0)] at H
    rw [H]
    ext S hS
    simp only [smul_apply, Complex.real_smul, Complex.ofReal_pow, smul_eq_mul]
  unfold referenceUV_torusRestoredQuarticProduct referenceUV_torusQuarticProduct
  change referenceUV_wrappedCoefficientReanchor L j
    (referenceUV_symmetrizeCoefficient
      (fun _ β _ => referenceUV_torusRestoredQuarticOrderedProduct r L hL M h n v β)
      (Fin.elim0 : Fin 0 → Bool) α j) =
    (L : ℂ)^2 • referenceUV_symmetrizeCoefficient (fun _ β k => A β k) (Fin.elim0 : Fin 0 → Bool) α j
  unfold referenceUV_symmetrizeCoefficient
  simp only [referenceUV_wrappedCoefficientReanchor_smul, map_sum]
  rw [smul_comm ((L : ℂ)^2)]
  congr 1
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
  rw [referenceUV_wrappedMeasure_map_permutations, hA, VectorMeasure.map_smul, smul_comm]

/-- The pinned degree-four derivative of the actual reference action
is the centered opposite-source trace plus the quadratic source
product at the same total order. This is the coefficient form of
the quartic identity. -/
theorem referenceUV_torusQuartic_couplingDerivative
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (hM : h + (n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (α : Fin 4 → Bool × Bool) (j : Fin 4 ⊕ Fin 0) :
    (↑(r+1) : ℂ) • referenceUV_torusCoefficient (r := r+1) L hL v (Fin.elim0 : Fin 0 → Bool) α M h n j =
      referenceUV_torusCoefficientTrace (r := r) L hL v (Fin.elim0 : Fin 0 → Bool) α M h n j +
      referenceUV_torusQuarticProduct r L hL M h n v α j := by
  let χ₀ : Fin 0 → Bool := Fin.elim0
  let χ : Fin 2 → Bool := fun i => Fin.addCases (motive := fun _ => Bool)
    χ₀ (fun j : Fin 2 => decide (j = 0)) i
  let W := referenceUV_torusRestoredCoefficient (r := r) L hL v χ α M h n (referenceUV_keepSourcePair j)
  let B := referenceUV_torusRestoredCoefficient (r := r+1) L hL v χ₀ α M h n j
  let prod := referenceUV_torusRestoredQuarticProduct r L hL M h n v α j
  let wrap := referenceUV_wrappedCoefficientReanchor L j
  have : IsFiniteMeasure W.variation :=
    referenceUV_torusRestoredCoefficient_finiteVariation L hL v hv χ α M h n _
  have hr := referenceUV_torusRestoredQuartic_couplingDerivative r L hL M h n hM v hv hev α j
  change (↑(r+1) : ℂ) • B = referenceUV_restoredLabeledSourceTrace L v W + prod at hr
  have he := congrArg wrap hr
  have ht := referenceUV_torusCoefficientTrace_eq_pinnedRestoredTrace
    (r := r) L hL v hv χ₀ α M h n j j
  have hcount : (Finset.univ.filter fun i : Fin 2 => χ i = true).card = 1 := by decide
  change referenceUV_torusCoefficientTrace (r := r) L hL v χ₀ α M h n j =
    ((L : ℂ)^2)⁻¹ • wrap (referenceUV_torusSourcePairTrace L v χ₀ j
      (((2 : ℕ).choose (Finset.univ.filter fun i : Fin 2 => χ i = true).card : ℂ) • W)) at ht
  rw [hcount] at ht
  norm_num at ht
  have hp := referenceUV_restoredLabeledSourceTrace_pinned_zeroSource L v hv j W
  change wrap (referenceUV_restoredLabeledSourceTrace L v W) =
    wrap (referenceUV_torusSourcePairTrace L v χ₀ j ((2 : ℂ) • W)) at hp
  change referenceUV_wrappedCoefficientReanchor L j ((↑(r+1) : ℂ) • B) = _ at he
  rw [referenceUV_wrappedCoefficientReanchor_smul, map_add, hp] at he
  have hb : wrap B = (L : ℂ)^2 • referenceUV_torusCoefficient (r := r+1) L hL v χ₀ α M h n j :=
    referenceUV_torusRestoredCoefficient_wrapped_eq_pinned L hL v hv χ₀ α M h n j j
  have hf : wrap prod = (L : ℂ)^2 • referenceUV_torusQuarticProduct r L hL M h n v α j :=
    referenceUV_torusRestoredQuarticProduct_wrapped_eq_pinned r L hL M h n v hv α j
  have hne : (L : ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hL.ne')
  rw [hb, hf] at he
  have he' := congrArg (((L : ℂ)^2)⁻¹ • ·) he
  have hmul : ((L : ℂ)^2)⁻¹ * ((L : ℂ)^2 * (↑(r+1) : ℂ)) = (↑(r+1) : ℂ) := by
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  simpa only [smul_add, smul_comm ((↑(r+1) : ℂ)), ← smul_assoc, smul_eq_mul, hmul,
    inv_mul_cancel₀ hne, one_smul, ← ht] using he'

end TiltedIsing.Impl.RG
