-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusSourceSplitProduct
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientProductRestore
import TiltedIsing.Impl.RG.ReferenceUVTorusWrapCocycle

/-! # Signed centering of a projected source product -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The pinned source product at a fixed split of the degrees and
coupling orders uses the marked source as each input anchor. -/
@[expose] noncomputable def referenceUV_torusPinnedSourceSplitTerm
    {f₁ f₂ q₁ q₂ : ℕ} (r k : ℕ)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin (q₁+q₂) → Bool) (α : Fin (f₁+f₂) → Bool × Bool)
    (j : Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) :
    VectorMeasure ((Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) → ℝ × ℝ) ℂ :=
  referenceUV_torusSourceProductPinned L v j
    (referenceUV_torusCoefficient (r := k) L hL v
      (referenceUV_appendMarkedColor (χ ∘ Fin.castAdd q₂) true)
      (α ∘ Fin.castAdd f₂) M h n (.inr (Fin.last q₁)))
    (referenceUV_torusCoefficient (r := r-k) L hL v
      (referenceUV_appendMarkedColor (χ ∘ Fin.natAdd q₁) false)
      (α ∘ Fin.natAdd f₁) M h n (.inr (Fin.last q₂)))

/-- The signed projection of the finite sum of pinned source products. -/
@[expose] noncomputable def referenceUV_torusPinnedSourceSplitProduct
    {f₁ f₂ q₁ q₂ : ℕ} (r : ℕ)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin (q₁+q₂) → Bool) (α : Fin (f₁+f₂) → Bool × Bool)
    (j : Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) :
    VectorMeasure ((Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) → ℝ × ℝ) ℂ :=
  referenceUV_symmetrizeCoefficient (fun χ' β a =>
    ∑ k ∈ Finset.range (r+1), referenceUV_torusPinnedSourceSplitTerm
      (f₁ := f₁) (f₂ := f₂) (q₁ := q₁) (q₂ := q₂) r k L hL M h n v χ' β a) χ α j

set_option backward.isDefEq.respectTransparency false in
/-- One common Haar translation gives exactly one area factor when
a projected restored source product is centered on the chart. -/
theorem referenceUV_torusRestoredSourceSplitProduct_wrapped_eq_pinned
    {f₁ f₂ q₁ q₂ : ℕ} (r : ℕ)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin (q₁+q₂) → Bool) (α : Fin (f₁+f₂) → Bool × Bool)
    (j : Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) (he₁ : Even f₁) (he₂ : Even f₂) :
    referenceUV_wrappedCoefficientReanchor L j
      (referenceUV_torusRestoredSourceSplitProduct (f₁ := f₁) (f₂ := f₂) (q₁ := q₁) (q₂ := q₂)
        r L hL M h n v χ α j) =
      (L : ℂ)^2 • referenceUV_torusPinnedSourceSplitProduct (f₁ := f₁) (f₂ := f₂) (q₁ := q₁) (q₂ := q₂)
        r L hL M h n v χ α j := by
  let R := referenceUV_torusRestoredSourceSplitTerm (f₁ := f₁) (f₂ := f₂) (q₁ := q₁) (q₂ := q₂) r
  let P := referenceUV_torusPinnedSourceSplitTerm (f₁ := f₁) (f₂ := f₂) (q₁ := q₁) (q₂ := q₂) r
  have hs χ' β a :
      referenceUV_wrappedCoefficientReanchor L a (∑ k ∈ Finset.range (r+1), R k L hL M h n v χ' β) =
        (L : ℂ)^2 • ∑ k ∈ Finset.range (r+1), P k L hL M h n v χ' β a := by
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have H := referenceUV_torusCoefficientProduct_eq_pinnedRestoredProduct (r₁ := k) (r₂ := r-k)
      L hL v hv (referenceUV_appendMarkedColor (χ' ∘ Fin.castAdd q₂) true)
      (referenceUV_appendMarkedColor (χ' ∘ Fin.natAdd q₁) false)
      (β ∘ Fin.castAdd f₂) (β ∘ Fin.natAdd f₁) M h n a he₁ he₂
    change referenceUV_wrappedCoefficientReanchor L a (R k L hL M h n v χ' β) =
      (L^2 : ℝ) • P k L hL M h n v χ' β a at H
    rw [H]
    ext S hS
    simp only [smul_apply, Complex.real_smul, Complex.ofReal_pow, smul_eq_mul]
  unfold referenceUV_torusRestoredSourceSplitProduct referenceUV_torusPinnedSourceSplitProduct
  change referenceUV_wrappedCoefficientReanchor L j
    (referenceUV_symmetrizeCoefficient (fun χ' β _ => ∑ k ∈ Finset.range (r+1), R k L hL M h n v χ' β) χ α j) =
    (L : ℂ)^2 • referenceUV_symmetrizeCoefficient
      (fun χ' β a => ∑ k ∈ Finset.range (r+1), P k L hL M h n v χ' β a) χ α j
  unfold referenceUV_symmetrizeCoefficient
  simp only [referenceUV_wrappedCoefficientReanchor_smul, map_sum]
  rw [smul_comm ((L : ℂ)^2)]
  congr 1
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
  rw [referenceUV_wrappedMeasure_map_permutations, hs, VectorMeasure.map_smul, smul_comm]

end TiltedIsing.Impl.RG
