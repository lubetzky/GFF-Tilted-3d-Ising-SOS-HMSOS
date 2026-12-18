-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopRestoredCoefficient
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopIntegratedLog
public import TiltedIsing.Impl.RG.ReferenceUVTorusRestoredWedgePairing
import all TiltedIsing.Impl.Reference.NativeUVInputC3MarkedExpansion
import all TiltedIsing.Impl.RG.ReferenceUVTorusRestoredWedgePairing
import TiltedIsing.Impl.RG.ReferenceUVDensityPairing
import Mathlib.Tactic

/-! # Pairing the finite transported log with its Haar-restored measures -/

public section

open MeasureTheory MvPowerSeries Filter
open scoped BigOperators TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem topFullMarkedDensity_integrable
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    Integrable (fun x => referenceUV_barePotentialDensity L v x *
      nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H x)
      (Measure.pi fun _ : Fin (2*r+q) => volume.restrict (Metric.closedBall 0 (L/2))) := by
  rw [← Measure.restrict_pi_pi]
  have hcont := (barePotential_continuous (r := r) (q := q) L v hv).mul
    (nativeUVC3TopBareMarkedDensity_continuous L hL v χ s j top h M S hS H)
  exact hcont.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_closedBall _ _)

private theorem topBareSelectedWedge
    {r q d : ℕ} (L : ℝ) (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (u : Finset (Fin (2*d))) (s : {s // s ∈ referenceUV_bareSelections r q u.card})
    (j : Fin u.card ⊕ Fin q) (Q : Bool × Bool → ℝ × ℝ → GeneratorSpace d)
    (x : ReferenceUVBarePositions r q) :
    let E (y : ReferenceUVBarePositions r q) (i : ReferenceUVBareSlot r q) :=
      let z := (jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm i
      Q (referenceUV_bareChirality χ z, decide (z.2.val % 2 = 0)) (y (referenceUV_bareSite z))
    let A := referenceUV_bareSelectedCoefficient_withProbes L v χ u E s j
    ExteriorAlgebra.ιMulti ℂ A.retainedSlots (A.retainedProbes x) =
      ExteriorAlgebra.ιMulti ℂ u.card (fun i =>
        Q (referenceUV_bareRetainedWord χ s i) (x (referenceUV_bareOutputSites s (.inl i)))) := by
  intro E A
  let h : A.retainedSlots = u.card := (Finset.mem_filter.mp s.property).2.2
  let f (i : Fin u.card) :=
    Q (referenceUV_bareRetainedWord χ s i) (x (referenceUV_bareOutputSites s (.inl i)))
  have he : A.retainedProbes x = fun i => f (Fin.cast h i) := by
    funext i
    simp only [A, E, f, referenceUV_bareSelectedCoefficient_withProbes,
      referenceUV_bareRetainedWord, referenceUV_bareOutputSites, referenceUV_bareRetainedSlot,
      Sum.elim_inl, Function.comp_apply]
    rfl
  rw [he]
  exact wedge_cast h f

private theorem topSelectedLog_pair_eq_sum
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (u : Finset (Fin (2*d))) (s : {s // s ∈ referenceUV_bareSelections r q u.card})
    (j : Fin u.card ⊕ Fin q) (Q : Bool × Bool → ℝ × ℝ → GeneratorSpace d)
    (φ : Fin q → ℝ × ℝ → ℂ) (x : ReferenceUVBarePositions r q) :
    let E (y : ReferenceUVBarePositions r q) (i : ReferenceUVBareSlot r q) :=
      let z := (jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm i
      Q (referenceUV_bareChirality χ z, decide (z.2.val % 2 = 0)) (y (referenceUV_bareSite z))
    let a := referenceUV_bareSelectedCoefficient L v χ s j
    let p := referenceUV_barePotentialDensity L v x
    let T := referenceUV_exteriorCoefficientTest u (referenceUV_bareRetainedWord χ s) Q φ
    (p * ∏ i, φ i (x (referenceUV_bareSource i))) *
      nativeUVC3TopBareSelectedLogDensity L hL v χ top M h u E s j x =
      ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
        a.occurrences.blackVertex a.occurrences.whiteVertex,
        T (x ∘ referenceUV_bareOutputSites s) *
          (p * nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H x) := by
  intro E a p T
  rw [nativeUVC3TopBareSelectedLogDensity_eq_markedSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  let A := referenceUV_bareSelectedCoefficient_withProbes L v χ u E s j
  let D := nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H x
  let b := ∏ i, φ i (x (referenceUV_bareSource i))
  let read := (monomialBasis d).coord u
  let z := ExteriorAlgebra.ιMulti ℂ u.card (fun i =>
    Q (referenceUV_bareRetainedWord χ s i) (x (referenceUV_bareOutputSites s (.inl i))))
  have hw : ExteriorAlgebra.ιMulti ℂ A.retainedSlots (A.retainedProbes x) = z :=
    topBareSelectedWedge L v χ u s j Q x
  change (p*b) * (D * read (ExteriorAlgebra.ιMulti ℂ A.retainedSlots (A.retainedProbes x))) =
    T (x ∘ referenceUV_bareOutputSites s) * (p*D)
  calc
    _ = (p*b) * (D * read z) := congrArg (fun w => (p*b) * (D * read w)) hw
    _ = _ := by
      unfold T referenceUV_exteriorCoefficientTest
      simp only [Function.comp_apply, referenceUV_bareOutputSites, Sum.elim_inr]
      change (p*b) * (D * read z) = (b * read z) * (p*D)
      ring

/-- Testing the ordered restored measure keeps one occurrence per source
and one per field. The factors (r!) and (q!) remove the Taylor
normalization in the restored coefficient. -/
theorem nativeUVC3TopFormalLog_coord_eq_restoredOrderedPairings
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (hh : h ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d) :
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+q) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => m
    let B := referenceUV_bareSpatialVertex L hL ambient v χ φ
    let H := referenceUV_bareSpatialVertex_integrable_even (r := r) L hL ambient v hv χ φ hφ
    let X := fun i => (⟨∫ z, B i z ∂μ i, (H i).2⟩ : Algebra.even _)
    let W := referenceUV_formalSourceLog
      (referenceUV_exponentialPartition (nativeUVIntegration (-nativeUVC3TopBandCovarianceOn L hL top h M ambient) P) X)
    let Q := fun (α : Bool × Bool) x => P (referenceUV_positionFieldVector L hL ambient α.1 α.2 x)
    let T := fun (α : Fin u.card → Bool × Bool) => referenceUV_exteriorCoefficientTest u α Q φ
    (∀ α, Measurable (T α)) → (∀ α, ∃ K : ℝ, ∀ y, ‖T α y‖ ≤ K) →
    (((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹) *
      (monomialBasis d).coord u
        (coeff (referenceUV_labelIndex (Finset.univ : Finset (Fin (r+q)))) W : Algebra.even d) =
      ∑ α, ∫ᵛ y, T α y ∂[ContinuousLinearMap.mul ℝ ℂ;
        nativeUVC3TopFullOrderedCoefficient (r := r) L hL v top h M χ α j] := by
  classical
  intro m μ B H X W Q T hT hbound
  let U := {s // s ∈ referenceUV_bareSelections r q u.card}
  let w (s : U) := referenceUV_bareRetainedWord χ s
  let a (s : U) := referenceUV_bareSelectedCoefficient L v χ s j
  let k (s : U) := referenceUV_bareOutputSites s
  let dμ := Measure.pi fun _ : Fin (2*r+q) => m
  let c := ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹
  let F (s : U) (S : Finset (ForestPair (Fin (r+q))))
      (H' : ContractionHistory (a s).contractedPairs S.toList.length) :=
    nativeUVC3TopFullMarkedMeasure L hL v χ s j top h M S H'
  let E (x : ReferenceUVBarePositions r q) (i : ReferenceUVBareSlot r q) :=
    P (referenceUV_bareFourierField L hL ambient χ x i)
  let D (s : U) (S : Finset (ForestPair (Fin (r+q))))
      (H' : ContractionHistory (a s).contractedPairs S.toList.length) (x : ReferenceUVBarePositions r q) :=
    referenceUV_barePotentialDensity L v x * nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H' x
  let G (s : U) (S : Finset (ForestPair (Fin (r+q))))
      (H' : ContractionHistory (a s).contractedPairs S.toList.length) (x : ReferenceUVBarePositions r q) :=
    T (w s) (x ∘ k s) * D s S H' x
  have hD (s : U) (S) (hS : S ∈ wickSpanningTrees) (H') : Integrable (D s S H') dμ :=
    topFullMarkedDensity_integrable L hL v hv χ s j top h M S hS H'
  have hkeep (s : U) : Measurable (fun x : ReferenceUVBarePositions r q => x ∘ k s) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have hG (s : U) (S) (hS : S ∈ wickSpanningTrees) (H') :
      Integrable (G s S H') dμ := by
    obtain ⟨K,hK⟩ := hbound (w s)
    exact (hD s S hS H').bdd_mul ((hT (w s)).comp (hkeep s)).aestronglyMeasurable
      (Eventually.of_forall fun x => hK (x ∘ k s))
  have hGF (s : U) (S) (hS : S ∈ wickSpanningTrees) (H') :
      (∫ᵛ y, T (w s) y ∂[ContinuousLinearMap.mul ℝ ℂ; F s S H']) =
        ∫ x, G s S H' x ∂dμ := by
    obtain ⟨K,hK⟩ := hbound (w s)
    exact referenceUV_pair_projectedDensity dμ (D s S H') (hD s S hS H') _
      (hkeep s) (T (w s)) (hT _) K hK
  have hFi (α) (s : U) (S) (hS : S ∈ wickSpanningTrees) (H') :
      (F s S H').Integrable (T α) := by
    have hfinite : IsFiniteMeasure (dμ.withDensityᵥ (D s S H')).variation := by
      rw [Measure.variation_withDensityᵥ (hD s S hS H')]
      constructor
      rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact (hD s S hS H').2
    have hmapped : IsFiniteMeasure
        ((dμ.withDensityᵥ (D s S H')).variation.map (fun x => x ∘ k s)) :=
      Measure.isFiniteMeasure_map _ _
    have : IsFiniteMeasure (F s S H').variation :=
      isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
    obtain ⟨K,hK⟩ := hbound α
    exact Integrable.of_bound (hT α).aestronglyMeasurable K (Eventually.of_forall hK)
  have hpoint (s : U) x :
      (referenceUV_barePotentialDensity L v x * ∏ i, φ i (x (referenceUV_bareSource i))) *
        nativeUVC3TopBareSelectedLogDensity L hL v χ top M h u E s j x =
      ∑ S ∈ wickSpanningTrees, ∑ H' ∈ compatibleContractionHistories S.toList
        (a s).occurrences.blackVertex (a s).occurrences.whiteVertex,
        G s S H' x := by
    exact topSelectedLog_pair_eq_sum L hL v χ top h M u s j Q φ x
  have hlog := nativeUVC3TopFormalLog_coord_eq_selectedIntegrals (r := r) L hL top M ambient h hh hambient v hv χ φ hφ u j P
  dsimp only at hlog
  change c * (monomialBasis d).coord u
    (coeff (referenceUV_labelIndex Finset.univ) W : Algebra.even d) = _
  rw [hlog]
  have hInt : (fun x => (referenceUV_barePotentialDensity L v x *
      ∏ i, φ i (x (referenceUV_bareSource i))) *
        ∑ s : U, nativeUVC3TopBareSelectedLogDensity L hL v χ top M h u E s j x) =
      fun x => ∑ s : U, ∑ S ∈ wickSpanningTrees,
        ∑ H' ∈ compatibleContractionHistories S.toList
          (a s).occurrences.blackVertex (a s).occurrences.whiteVertex, G s S H' x := by
    funext x
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => hpoint s x
  rw [hInt]
  rw [integral_finsetSum _ (fun s _ =>
    integrable_finsetSum _ fun S hS => integrable_finsetSum _ fun H' _ => hG s S hS H')]
  let J (s : U) := ∑ S ∈ wickSpanningTrees,
    ∑ H' ∈ compatibleContractionHistories S.toList (a s).occurrences.blackVertex (a s).occurrences.whiteVertex,
    ∫ x, G s S H' x ∂dμ
  have hsum (s : U) : (∫ x, ∑ S ∈ wickSpanningTrees,
      ∑ H' ∈ compatibleContractionHistories S.toList (a s).occurrences.blackVertex (a s).occurrences.whiteVertex,
      G s S H' x ∂dμ) = J s := by
    rw [integral_finsetSum _ (fun S hS => integrable_finsetSum _ fun H' _ => hG s S hS H')]
    exact Finset.sum_congr rfl fun S hS => integral_finsetSum _ (fun H' _ => hG s S hS H')
  simp_rw [hsum]
  have hα (α) : (∫ᵛ y, T α y ∂[ContinuousLinearMap.mul ℝ ℂ;
          nativeUVC3TopFullOrderedCoefficient (r := r) L hL v top h M χ α j]) =
        c * ∑ s ∈ Finset.univ.filter (fun s => w s = α), J s := by
    let cR := ((r.factorial : ℝ) * (q.factorial : ℝ))⁻¹
    have hcast : (cR : ℂ) = c := by
      simp only [cR,c,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_natCast]
    have hscale (ν : VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ) :
        c • ν = cR • ν := by
      rw [← hcast]
      exact IsScalarTower.algebraMap_smul ℂ cR ν
    let J' (s : U) := ∑ S ∈ wickSpanningTrees,
      ∑ H' ∈ compatibleContractionHistories S.toList (a s).occurrences.blackVertex (a s).occurrences.whiteVertex,
        F s S H'
    change (∫ᵛ y, T α y ∂[ContinuousLinearMap.mul ℝ ℂ;
      c • (∑ s ∈ Finset.univ.filter (fun s => w s = α), J' s)]) = _
    rw [hscale, VectorMeasure.integral_smul_vectorMeasure, Complex.real_smul, hcast]
    unfold J'
    apply congrArg (c * ·)
    rw [VectorMeasure.integral_finsetSum_vectorMeasure (fun s _ =>
      VectorMeasure.Integrable.finsetSum_vectorMeasure (fun S hS =>
        VectorMeasure.Integrable.finsetSum_vectorMeasure (fun H' _ => hFi α s S hS H')))]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [← (Finset.mem_filter.mp hs).2, VectorMeasure.integral_finsetSum_vectorMeasure (fun S hS =>
      VectorMeasure.Integrable.finsetSum_vectorMeasure (fun H' _ => hFi (w s) s S hS H'))]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [VectorMeasure.integral_finsetSum_vectorMeasure (fun H' _ => hFi (w s) s S hS H')]
    exact Finset.sum_congr rfl fun H' _ => hGF s S hS H'
  simp_rw [hα, ← Finset.mul_sum]
  exact congrArg (c * ·) (Finset.sum_fiberwise_of_maps_to (g := w)
    (fun _ _ => Finset.mem_univ _) J).symm

end TiltedIsing.Impl.Reference
