-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientMeasures
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientBandSplit
import Mathlib.Tactic

/-! # The alternating, source-symmetric lifted coefficient family

The ordered pushforwards are averaged over the fermion and
source permutations. The incoming pinned site is the slot that becomes
the anchor after permutation. This preserves coefficients supported on
coincident positions.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Classical

/-- Apply the fermion alternating projection and the source symmetric
projection to an ordered family of anchored coefficient measures. -/
@[expose] noncomputable def referenceUV_symmetrizeCoefficient {f q : ℕ}
    (W : (Fin q → Bool) → (Fin f → Bool × Bool) → (Fin f ⊕ Fin q) →
      VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  ((f.factorial : ℂ) * (q.factorial : ℂ))⁻¹ •
    ∑ p : Equiv.Perm (Fin f), ∑ t : Equiv.Perm (Fin q),
      let e := p.sumCongr t
      (p.sign : ℂ) • (W (χ ∘ t.symm) (α ∘ p.symm) (e j)).map (fun x => x ∘ e)

/-- At every coupling order and every field/source degree with an
output anchor, the lifted cutoff action has a coefficient measure.
The ambient Fourier carrier is shared by the cutoffs being compared. -/
@[expose] noncomputable def referenceUV_torusCoefficient
    {r q f : ℕ} (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (M : ℕ) (h : ℤ) (n : ℕ)
    (j : Fin f ⊕ Fin q) : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  referenceUV_symmetrizeCoefficient
    (fun χ' α' j' => referenceUV_torusOrderedCoefficient (r := r) L hL v χ' α' M h n j') χ α j

/-- The ordered coefficient computed with two independent bands, on the
same pinned position measure and with the same output labels. -/
@[expose] noncomputable def referenceUV_torusOrderedSplitCoefficient
    {r q f : ℕ} (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (M : ℕ) (h : ℤ) (n₁ n₂ : ℕ)
    (j : Fin f ⊕ Fin q) : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹ •
    ∑ i ∈ Finset.univ.filter
      (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
        referenceUV_bareRetainedWord χ s = α),
      let a := referenceUV_bareSelectedCoefficient L v χ i j
      (a.measure.withDensity (a.splitDensity L hL M h n₁ n₂)
        (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor j ∘ a.positions)

/-- Splitting the band commutes with the full finite selection sum and
with the signed permutation projection. No spatial support is removed. -/
theorem referenceUV_torusCoefficient_eq_splitBand
    {r q f : ℕ} (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (M : ℕ) (h : ℤ) (n₁ n₂ : ℕ)
    (j : Fin f ⊕ Fin q) :
    referenceUV_torusCoefficient (r := r) L hL v χ α M h (n₁+n₂) j =
      referenceUV_symmetrizeCoefficient
        (fun χ' α' j' => referenceUV_torusOrderedSplitCoefficient (r := r) L hL v χ' α'
          M h n₁ n₂ j') χ α j := by
  unfold referenceUV_torusCoefficient
  congr 1
  funext χ' α' j'
  exact referenceUV_anchoredCoefficient_eq_splitBand _ _ _ L hL M h n₁ n₂ j'

/-- The signed tree sum after projecting each ordered summand and
applying the alternating and symmetric output projections. -/
theorem referenceUV_torusCoefficient_eq_markedTrees
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (M : ℕ) (h : ℤ) (n : ℕ)
    (j : Fin f ⊕ Fin q) :
    referenceUV_torusCoefficient (r := r) L hL v χ α M h n j =
      referenceUV_symmetrizeCoefficient (fun χ' α' j' =>
        let a := fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
          referenceUV_bareSelectedCoefficient L v χ' s j'
        ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹ •
          ∑ i ∈ Finset.univ.filter (fun s => referenceUV_bareRetainedWord χ' s = α'),
            ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
              (a i).occurrences.blackVertex (a i).occurrences.whiteVertex,
              ((a i).measure.withDensity ((a i).markedDensity L hL M h n S H)
                (ContinuousLinearMap.mul ℝ ℂ)).map
                  (referenceUV_reanchor j' ∘ (a i).positions)) χ α j := by
  unfold referenceUV_torusCoefficient
  congr 1
  funext χ' α' j'
  exact referenceUV_torusOrderedCoefficient_eq_markedTrees L hL v hv χ' α' M h n j'

private theorem referenceUV_withDensity_finiteVariation
    {X : Type*} [MeasurableSpace X] (μ : VectorMeasure X ℂ) (D : X → ℂ) :
    IsFiniteMeasure (μ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).variation := by
  by_cases hD : μ.Integrable D
  · rw [VectorMeasure.variation_withDensity hD (by intro a b; simp [nnnorm_mul]),
      VectorMeasure.variation_transpose_eq _ _ (by intro a b; simp [nnnorm_mul])]
    refine ⟨?_⟩
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hD.2
  · simp [VectorMeasure.withDensity, hD]
    infer_instance

private theorem referenceUV_finsetSum_finiteVariation
    {X I : Type*} [MeasurableSpace X] (s : Finset I) (a : I → VectorMeasure X ℂ)
    (ha : ∀ i, IsFiniteMeasure (a i).variation) : IsFiniteMeasure (∑ i ∈ s, a i).variation :=
  isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le s a)

/-- Each ordered coefficient sum has finite total variation. -/
theorem referenceUV_torusOrderedCoefficient_finiteVariation
    {r q f : ℕ} (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (M : ℕ) (h : ℤ) (n : ℕ)
    (j : Fin f ⊕ Fin q) :
    IsFiniteMeasure (referenceUV_torusOrderedCoefficient (r := r) L hL v χ α M h n j).variation := by
  unfold referenceUV_torusOrderedCoefficient referenceUV_anchoredCoefficient
  let s₀ := (Finset.univ : Finset {s // s ∈ referenceUV_bareSelections r q f}).filter
    (fun s => referenceUV_bareRetainedWord χ s = α)
  have := referenceUV_finsetSum_finiteVariation s₀
    (fun s => (referenceUV_bareSelectedCoefficient L v χ s j).anchoredLog L hL M h n j)
    (fun
    (s : {s // s ∈ referenceUV_bareSelections r q f}) => by
      let a := referenceUV_bareSelectedCoefficient L v χ s j
      have := referenceUV_withDensity_finiteVariation a.measure (a.logDensity L hL M h n)
      change IsFiniteMeasure (((a.measure.withDensity (a.logDensity L hL M h n)
        (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor j ∘ a.positions)).variation)
      infer_instance)
  infer_instance

/-- Each lifted coefficient has finite total variation, with the
finite degree sums and scalar normalization included. -/
theorem referenceUV_torusCoefficient_finiteVariation
    {r q f : ℕ} (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (M : ℕ) (h : ℤ) (n : ℕ)
    (j : Fin f ⊕ Fin q) :
    IsFiniteMeasure (referenceUV_torusCoefficient (r := r) L hL v χ α M h n j).variation := by
  unfold referenceUV_torusCoefficient referenceUV_symmetrizeCoefficient
  let A (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) :=
    (p.sign : ℂ) •
      (referenceUV_torusOrderedCoefficient (r := r) L hL v
        (χ ∘ t.symm) (α ∘ p.symm) M h n ((p.sumCongr t) j)).map
          (fun x => x ∘ p.sumCongr t)
  have hA (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) :
      IsFiniteMeasure (A p t).variation := by
    have := referenceUV_torusOrderedCoefficient_finiteVariation (r := r) L hL v
      (χ ∘ t.symm) (α ∘ p.symm) M h n ((p.sumCongr t) j)
    unfold A
    infer_instance
  have := referenceUV_finsetSum_finiteVariation Finset.univ (fun p => ∑ t, A p t) (fun p =>
    referenceUV_finsetSum_finiteVariation Finset.univ (A p) (hA p))
  infer_instance

end TiltedIsing.Impl.RG
