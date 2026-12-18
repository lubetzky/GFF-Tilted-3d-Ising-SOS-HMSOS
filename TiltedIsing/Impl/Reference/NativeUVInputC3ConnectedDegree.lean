-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3CompactStatement
import TiltedIsing.Impl.Reference.NativeUVInputC3TopRestoredCoefficient
import TiltedIsing.Impl.Reference.NativeUVInputScaleBounds
import TiltedIsing.Impl.RG.TruncatedExpectationTreeExpansion
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientParity

/-! # Connected exterior degree at a transported ultraviolet cutoff -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem topOrderedCoefficient_eq_zero_of_connectedDegree_lt
    {r q f : ℕ} [Nonempty (Fin (r+q))] (hf : 2*r+2 < f)
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    nativeUVC3TopOrderedCoefficient (r := r) L hL v top h M χ α j = 0 := by
  classical
  rw [nativeUVC3TopOrderedCoefficient_eq_markedTrees L hL v hv top h M χ α j]
  suffices hs : ∀ (s : {s // s ∈ referenceUV_bareSelections r q f})
      (S : Finset (ForestPair (Fin (r+q)))), S ∈ wickSpanningTrees →
      IsEmpty (ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
        S.toList.length) by
    rw [← smul_zero (((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹)]
    congr 1
    apply Finset.sum_eq_zero
    intro s _
    apply Finset.sum_eq_zero
    intro S hS
    exact Finset.sum_eq_zero fun H _ => ((hs s S hS).false H).elim
  intro s S hS
  constructor
  intro H
  have hcount := referenceUV_bareSelectedCoefficient_count L v χ s j
  have htree := wickSpanningTrees_card hS
  have hpairs := contractionHistory_le H
  rw [Fintype.card_fin] at htree
  rw [Finset.length_toList] at hpairs
  omega

/-- A connected term with `r` quartic and `q` density labels has at most
`2*r+2` retained fermion slots. Its spanning tree needs `r+q-1` Wick
pairs, regardless of the upper dilation and the ambient Fourier dimension.
This applies to the actual signed spatial coefficient, including contacts. -/
theorem nativeUVC3TopCoefficient_eq_zero_of_connectedDegree_lt
    {r q f : ℕ} (hlabels : 0 < r+q) (hf : 2*r+2 < f)
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hL₁ : 1 ≤ L)
    (top : NativeUVC3TopDilation) (h M : ℕ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    nativeUVC3TopCoefficient L width hL hw top h M r χ α j = 0 := by
  have occupiedLabels : Nonempty (Fin (r+q)) := ⟨⟨0,hlabels⟩⟩
  obtain ⟨_,_,_,_,_,_,hPot⟩ := nativeUVTorusPotential_uniformBounds width 0 hw le_rfl
  unfold nativeUVC3TopCoefficient
  simp only [referenceUV_symmetrizeCoefficient,
    topOrderedCoefficient_eq_zero_of_connectedDegree_lt hf L hL _ (hPot L hL hL₁).continuous,
    VectorMeasure.map_zero, smul_zero, Finset.sum_const_zero]

end TiltedIsing.Impl.Reference
