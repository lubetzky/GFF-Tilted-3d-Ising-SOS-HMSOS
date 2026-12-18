-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3MarkedExpansion
public import TiltedIsing.Impl.Reference.NativeUVInputC3RestoredMeasure
public import TiltedIsing.Impl.Reference.NativeUVInputC3SelectedFourier
import TiltedIsing.Impl.RG.ReferenceUVKernelTestPairing
import Mathlib.Tactic

/-! # Restoring the ordered Appendix C.3 coefficients used by the shell -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The full-cell coefficient obtained by summing the signed bare marks
with the same ordering, chirality labels, and factorials as the pinned
coefficient. -/
noncomputable def nativeUVC3FullOrderedCoefficient
    {r q f : ℕ} (L : ℝ) (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (h : ℤ) (M : ℕ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ := by
  classical
  exact (((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹) •
    ∑ s ∈ Finset.univ.filter
      (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
        referenceUV_bareRetainedWord χ s = α),
      let A := referenceUV_bareSelectedCoefficient L v χ s j
      ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
        A.occurrences.blackVertex A.occurrences.whiteVertex,
        nativeUVC3FullMarkedMeasure L hL v χ s j h M S H

private theorem finiteVariation_sum {X I : Type*} [MeasurableSpace X]
    (s : Finset I) (μ : I → VectorMeasure X ℂ)
    (hμ : ∀ i ∈ s, IsFiniteMeasure (μ i).variation) :
    IsFiniteMeasure (∑ i ∈ s, μ i).variation := by
  have : IsFiniteMeasure (∑ i ∈ s, (μ i).variation) := by
    constructor
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr fun i hi => (hμ i hi).measure_univ_lt_top
  exact isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le s μ)

/-- The full-cell expansion is precisely the signed Haar restoration of
the actual ordered coefficient. The equality is of vector measures and
retains terms concentrated on coincidence sets. -/
theorem nativeUVC3FullOrderedCoefficient_eq_restoreCoefficient
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (h : ℤ) (M : ℕ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    nativeUVC3FullOrderedCoefficient (r := r) L hL v h M χ α j =
      referenceUV_restoreCoefficient L (nativeUVC3OrderedCoefficient (r := r) L hL v h M χ α j) := by
  classical
  let U := {s // s ∈ referenceUV_bareSelections r q f}
  let A := Finset.univ.filter (fun s : U => referenceUV_bareRetainedWord χ s = α)
  let a := fun s : U => referenceUV_bareSelectedCoefficient L v χ s j
  let history := fun (s : U) (S : Finset (ForestPair (Fin (r+q)))) =>
    compatibleContractionHistories S.toList (a s).occurrences.blackVertex (a s).occurrences.whiteVertex
  let P := fun (s : U) (S : Finset (ForestPair (Fin (r+q))))
      (H : ContractionHistory (a s).contractedPairs S.toList.length) =>
    ((a s).measure.withDensity (nativeUVC3BareMarkedDensity L hL v χ s j h M S H)
      (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor j ∘ (a s).positions)
  let c := ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹
  have hf (s : U) (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
      (H : ContractionHistory (a s).contractedPairs S.toList.length) :
      IsFiniteMeasure (P s S H).variation := by
    have hi := nativeUVC3SelectedMarkedDensity_integrable L hL v hv χ s j h M S hS H
    have := referenceUV_withComplexDensity_finiteVariation _ _ hi
    unfold P a
    infer_instance
  have hH (s : U) (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees) :
      IsFiniteMeasure (∑ H ∈ history s S, P s S H).variation :=
    finiteVariation_sum (history s S) (P s S) (fun H _ => hf s S hS H)
  have hS (s : U) :
      IsFiniteMeasure (∑ S ∈ wickSpanningTrees, ∑ H ∈ history s S, P s S H).variation :=
    finiteVariation_sum _ _ (fun S hs => hH s S hs)
  have := finiteVariation_sum A _ (fun s _ => hS s)
  rw [nativeUVC3OrderedCoefficient_eq_markedTrees L hL v hv h M χ α j]
  change c • (∑ s ∈ A, ∑ S ∈ wickSpanningTrees, ∑ H ∈ history s S,
    nativeUVC3FullMarkedMeasure L hL v χ s j h M S H) =
      referenceUV_restoreCoefficient L
        (c • (∑ s ∈ A, ∑ S ∈ wickSpanningTrees, ∑ H ∈ history s S, P s S H))
  rw [referenceUV_restoreCoefficient_smul L,
    referenceUV_restoreCoefficient_finsetSum L A _ (fun s _ => hS s)]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [referenceUV_restoreCoefficient_finsetSum L wickSpanningTrees _ (fun S hs => hH s S hs)]
  refine Finset.sum_congr rfl fun S hs => ?_
  rw [referenceUV_restoreCoefficient_finsetSum L (history s S) _ (fun H _ => hf s S hs H)]
  refine Finset.sum_congr rfl fun H _ => ?_
  unfold P a
  rw [nativeUVC3SelectedMarkedPushforward_eq_densityPushforward L hL v hv χ s j h M S hs H]
  exact nativeUVC3FullMarkedMeasure_eq_restoreCoefficient_of_integrable L hL v hv χ s j h M S hs H
    (nativeUVC3BareMarkedDensity_pinned_integrable L hL v hv χ s j h M S hs H)

/-- The ordered signed coefficient is a finite-variation measure on
the pinned positions, with all collision contributions included. -/
theorem nativeUVC3OrderedCoefficient_finiteVariation
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (h : ℤ) (M : ℕ) (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (j : Fin f ⊕ Fin q) :
    IsFiniteMeasure (nativeUVC3OrderedCoefficient (r := r) L hL v h M χ α j).variation := by
  classical
  rw [nativeUVC3OrderedCoefficient_eq_markedTrees L hL v hv h M χ α j]
  have H (s : {s // s ∈ referenceUV_bareSelections r q f}) :
      let A := referenceUV_bareSelectedCoefficient L v χ s j
      IsFiniteMeasure (∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
        A.occurrences.blackVertex A.occurrences.whiteVertex,
        (A.measure.withDensity (nativeUVC3BareMarkedDensity L hL v χ s j h M S H)
          (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor j ∘ A.positions)).variation := by
    dsimp only
    apply finiteVariation_sum
    intro S hS
    apply finiteVariation_sum
    intro H _
    have hi := nativeUVC3SelectedMarkedDensity_integrable L hL v hv χ s j h M S hS H
    have := referenceUV_withComplexDensity_finiteVariation _ _ hi
    infer_instance
  have := finiteVariation_sum (Finset.univ.filter
    (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
      referenceUV_bareRetainedWord χ s = α)) _ (fun s _ => H s)
  infer_instance

/-- Symmetrization of the direct full-cell coefficient uses the
same signed permutations as the pinned position coefficient. -/
noncomputable def nativeUVC3FullCoefficient
    {r q f : ℕ} (L : ℝ) (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (h : ℤ) (M : ℕ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  referenceUV_symmetrizeCoefficient (nativeUVC3FullOrderedCoefficient (r := r) L hL v h M) χ α j

/-- The bare pin has no effect once the full translation measure has
been restored. This also holds after the signed permutations. -/
theorem nativeUVC3FullCoefficient_anchor_eq
    {r q f : ℕ} (L : ℝ) (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (h : ℤ) (M : ℕ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j k : Fin f ⊕ Fin q) :
    nativeUVC3FullCoefficient (r := r) L hL v h M χ α j =
      nativeUVC3FullCoefficient (r := r) L hL v h M χ α k := rfl

/-- The restoration in the C.3 shell contraction is exactly the
symmetrized sum of full-cell signed marks. -/
theorem nativeUVC3FullCoefficient_eq_restoreCoefficient
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (w : ℝ) (hw : 0 < w)
    (hv : Continuous (nativeUVTorusPotential L w hL hw)) (h M : ℕ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    nativeUVC3FullCoefficient (r := r) L hL (nativeUVTorusPotential L w hL hw) h M χ α j =
      referenceUV_restoreCoefficient L (nativeUVC3Coefficient L hL w hw h M r χ α j) := by
  classical
  let v := nativeUVTorusPotential L w hL hw
  let W := fun (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) =>
    nativeUVC3OrderedCoefficient (r := r) L hL v h M (χ ∘ t.symm) (α ∘ p.symm)
      ((p.sumCongr t) j)
  let A := fun (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) =>
    (p.sign : ℂ) • (W p t).map (fun x => x ∘ p.sumCongr t)
  have hf (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) :
      IsFiniteMeasure (W p t).variation :=
    nativeUVC3OrderedCoefficient_finiteVariation L hL v hv h M _ _ _
  have ha (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) : IsFiniteMeasure (A p t).variation := by
    have := hf p t
    unfold A
    infer_instance
  have ht (p : Equiv.Perm (Fin f)) : IsFiniteMeasure (∑ t, A p t).variation :=
    finiteVariation_sum _ _ (fun t _ => ha p t)
  have := finiteVariation_sum Finset.univ _ (fun p _ => ht p)
  unfold nativeUVC3FullCoefficient nativeUVC3Coefficient referenceUV_symmetrizeCoefficient
  rw [referenceUV_restoreCoefficient_smul L, referenceUV_restoreCoefficient_finsetSum L _ _ (fun p _ => ht p)]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [referenceUV_restoreCoefficient_finsetSum L _ _ (fun t _ => ha p t)]
  refine Finset.sum_congr rfl fun t _ => ?_
  have := hf p t
  change _ = referenceUV_restoreCoefficient L (A p t)
  unfold A
  rw [referenceUV_restoreCoefficient_smul L, referenceUV_restoreCoefficient_map_permutations L p t]
  change (p.sign : ℂ) •
    (nativeUVC3FullOrderedCoefficient L hL v h M (χ ∘ t.symm) (α ∘ p.symm)
      ((p.sumCongr t) j)).map (fun x => x ∘ p.sumCongr t) = _
  rw [nativeUVC3FullOrderedCoefficient_eq_restoreCoefficient L hL v hv]

private theorem coord_blackWedge (f : ℕ) :
    (monomialBasis f).coord
        (Finset.univ.image (fun i : Fin f => i.castLE (by omega)))
      (ExteriorAlgebra.ιMulti ℂ f blackVector) = 1 := by
  let e : Fin f ↪o Fin (2*f) := OrderEmbedding.ofStrictMono
    (fun i : Fin f => i.castLE (by omega)) (fun _ _ h => h)
  let u : Finset (Fin (2*f)) := Finset.univ.image e
  have hu : u.card = f := by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
  have he : u.orderEmbOfFin hu = e :=
    (Finset.orderEmbOfFin_unique' hu (fun i => Finset.mem_image_of_mem e (Finset.mem_univ i))).symm
  have hm : monomialBasis f u = ExteriorAlgebra.ιMulti ℂ f blackVector := by
    change (Pi.basisFun ℂ (Fin (2*f))).ExteriorAlgebra u = _
    rw [ExteriorAlgebra.basis_apply_ofCard (b := Pi.basisFun ℂ (Fin (2*f))) hu,
      ExteriorAlgebra.ιMulti_family, Set.powersetCard.ofFinEmbEquiv_symm_apply]
    change ExteriorAlgebra.ιMulti ℂ f (⇑(Pi.basisFun ℂ (Fin (2*f))) ∘ ⇑(u.orderEmbOfFin hu)) = _
    rw [he]
    congr 1
    funext i
    rw [Function.comp_apply, Pi.basisFun_apply]
    rfl
  change (monomialBasis f).coord u (ExteriorAlgebra.ιMulti ℂ f blackVector) = 1
  rw [← hm]
  simp

private theorem coord_castBlackWedge {t f : ℕ} (h : t = f) :
    (monomialBasis f).coord
        (Finset.univ.image (fun i : Fin f => i.castLE (by omega)))
      (ExteriorAlgebra.ιMulti ℂ t (fun i => blackVector (Fin.cast h i))) = 1 := by
  cases h
  exact coord_blackWedge _

private theorem coord_selectedBlackWedge {r q f : ℕ}
    (L : ℝ) (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (x : ReferenceUVBarePositions r q) :
    let A := referenceUV_bareSelectedCoefficient L v χ s j
    (monomialBasis A.probeSize).coord A.monomial
      (ExteriorAlgebra.ιMulti ℂ A.retainedSlots (A.retainedProbes x)) = 1 := by
  exact coord_castBlackWedge (Finset.mem_filter.mp s.property).2.2

/-- A selected C.3 logarithmic integrand reads the same signed tree
densities as the position coefficient, with one surviving exterior
coordinate evaluated on the chosen field probes. -/
theorem nativeUVC3BareSelectedLogDensity_eq_markedSum
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (M : ℕ) (h : ℤ) (u : Finset (Fin (2*d)))
    (E : ReferenceUVBarePositions r q → ReferenceUVBareSlot r q → GeneratorSpace d)
    (s : {s // s ∈ referenceUV_bareSelections r q u.card}) (j : Fin u.card ⊕ Fin q)
    (x : ReferenceUVBarePositions r q) :
    let B := referenceUV_bareSelectedCoefficient_withProbes L v χ u E s j
    nativeUVC3BareSelectedLogDensity L hL v χ M h u E s j x =
      ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
        B.occurrences.blackVertex B.occurrences.whiteVertex,
        nativeUVC3BareMarkedDensity L hL v χ s j h M S H x *
          (monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ B.retainedSlots (B.retainedProbes x)) := by
  intro B
  let A := referenceUV_bareSelectedCoefficient L v χ s j
  let C := nativeUVC3OccurrenceCovariance L hL h M B.blackChirality B.whiteChirality
    (B.blackPosition x) (B.whitePosition x)
  have hA := coord_selectedBlackWedge L v χ s j x
  change (monomialBasis d).coord u (gaussianCovarianceJointCumulant C
    (B.occurrences.insertion (gaussianPhysicalSourceVectors id id (B.retainedProbes x)))) = _
  refine (congrArg ((monomialBasis d).coord u)
    (B.occurrences.physical_tree_expansion id id (B.retainedProbes x) C B.evenWords)).trans ?_
  refine (map_sum ((monomialBasis d).coord u) _ _).trans ?_
  refine Finset.sum_congr rfl fun S _ => ?_
  refine (map_sum ((monomialBasis d).coord u) _ _).trans ?_
  refine Finset.sum_congr rfl fun H _ => ?_
  simp only [nativeUVC3BareMarkedDensity, referenceUV_markedDensity, map_smul, smul_eq_mul]
  rw [show (monomialBasis A.probeSize).coord A.monomial
    (ExteriorAlgebra.ιMulti ℂ A.retainedSlots (A.retainedProbes x)) = 1 from hA, mul_one]
  exact ((monomialBasis d).coord u).map_smul _ _

end TiltedIsing.Impl.Reference
