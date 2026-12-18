-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopSourceSplitProduct
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopQuarticTracePinned
import TiltedIsing.Impl.RG.ReferenceUVTorusWrapCocycle

/-! # Signed pinning of projected transported source products -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The pinned source product at a fixed split of the degrees and
coupling orders uses the marked source as each input anchor. -/
@[expose] noncomputable def nativeUVC3TopPinnedSourceSplitTerm
    {f₁ f₂ q₁ q₂ : ℕ} (r k : ℕ)
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top : NativeUVC3TopDilation) (h M : ℕ)
    (χ : Fin (q₁+q₂) → Bool) (α : Fin (f₁+f₂) → Bool × Bool)
    (j : Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) :
    VectorMeasure ((Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) → ℝ × ℝ) ℂ :=
  referenceUV_torusSourceProductPinned L (nativeUVTorusPotential L width hL hw) j
    (nativeUVC3TopCoefficient L width hL hw top h M k
      (referenceUV_appendMarkedColor (χ ∘ Fin.castAdd q₂) true)
      (α ∘ Fin.castAdd f₂) (.inr (Fin.last q₁)))
    (nativeUVC3TopCoefficient L width hL hw top h M (r-k)
      (referenceUV_appendMarkedColor (χ ∘ Fin.natAdd q₁) false)
      (α ∘ Fin.natAdd f₁) (.inr (Fin.last q₂)))

/-- The signed projection of the finite sum of pinned source products. -/
@[expose] noncomputable def nativeUVC3TopPinnedSourceSplitProduct
    {f₁ f₂ q₁ q₂ : ℕ} (r : ℕ)
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top : NativeUVC3TopDilation) (h M : ℕ)
    (χ : Fin (q₁+q₂) → Bool) (α : Fin (f₁+f₂) → Bool × Bool)
    (j : Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) :
    VectorMeasure ((Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) → ℝ × ℝ) ℂ :=
  referenceUV_symmetrizeCoefficient (fun χ' β a =>
    ∑ k ∈ Finset.range (r+1), nativeUVC3TopPinnedSourceSplitTerm
      (f₁ := f₁) (f₂ := f₂) (q₁ := q₁) (q₂ := q₂) r k L width hL hw top h M χ' β a) χ α j

/-- One common Haar translation gives exactly one area factor when
a projected restored source product is centered on the chart. -/
theorem nativeUVC3TopFullSourceSplitProduct_wrapped_eq_pinned
    {f₁ f₂ q₁ q₂ : ℕ} (r : ℕ)
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top : NativeUVC3TopDilation) (h M : ℕ) (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (χ : Fin (q₁+q₂) → Bool) (α : Fin (f₁+f₂) → Bool × Bool)
    (j : Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) (he₁ : Even f₁) (he₂ : Even f₂) :
    referenceUV_wrappedCoefficientReanchor L j
      (nativeUVC3TopFullSourceSplitProduct (f₁ := f₁) (f₂ := f₂) (q₁ := q₁) (q₂ := q₂)
        r L hL top h M (nativeUVTorusPotential L width hL hw) χ α j) =
      (L : ℂ)^2 • nativeUVC3TopPinnedSourceSplitProduct (f₁ := f₁) (f₂ := f₂) (q₁ := q₁) (q₂ := q₂)
        r L width hL hw top h M χ α j := by
  let v := nativeUVTorusPotential L width hL hw
  let R := nativeUVC3TopFullSourceSplitTerm (f₁ := f₁) (f₂ := f₂) (q₁ := q₁) (q₂ := q₂) r
  let P := nativeUVC3TopPinnedSourceSplitTerm (f₁ := f₁) (f₂ := f₂) (q₁ := q₁) (q₂ := q₂) r
  have hs χ' β a :
      referenceUV_wrappedCoefficientReanchor L a (∑ k ∈ Finset.range (r+1), R k L hL top h M v χ' β) =
        (L : ℂ)^2 • ∑ k ∈ Finset.range (r+1), P k L width hL hw top h M χ' β a := by
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact nativeUVC3TopFullMarkedProduct_wrapped_eq_pinned (r₁ := k) (r₂ := r-k)
      L width hL hw hv top h M
      (referenceUV_appendMarkedColor (χ' ∘ Fin.castAdd q₂) true)
      (referenceUV_appendMarkedColor (χ' ∘ Fin.natAdd q₁) false)
      (β ∘ Fin.castAdd f₂) (β ∘ Fin.natAdd f₁) a he₁ he₂
  unfold nativeUVC3TopFullSourceSplitProduct nativeUVC3TopPinnedSourceSplitProduct
  change referenceUV_wrappedCoefficientReanchor L j
    (referenceUV_symmetrizeCoefficient (fun χ' β _ => ∑ k ∈ Finset.range (r+1), R k L hL top h M v χ' β) χ α j) =
    (L : ℂ)^2 • referenceUV_symmetrizeCoefficient
      (fun χ' β a => ∑ k ∈ Finset.range (r+1), P k L width hL hw top h M χ' β a) χ α j
  unfold referenceUV_symmetrizeCoefficient
  simp only [referenceUV_wrappedCoefficientReanchor_smul, map_sum]
  rw [smul_comm ((L : ℂ)^2)]
  congr 1
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
  rw [referenceUV_wrappedMeasure_map_permutations, hs, VectorMeasure.map_smul, smul_comm]

end TiltedIsing.Impl.Reference
