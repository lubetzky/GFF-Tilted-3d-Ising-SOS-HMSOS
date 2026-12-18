-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialLabelSum
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialPatchChoice

/-! # Grouping the labels of one marked moving ultraviolet tuple -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann Lozenge
open scoped Classical

/-- A physical interaction slot has two labels, and a bare source slot has
one. In particular the bare source has multiplicity one in a label sum. -/
@[expose] def MovingSourceVertexLabels : RGPlanarPattern ⊕ FirstSourceEdge → Type
  | .inl _ => Bool
  | .inr _ => Unit

instance (p : RGPlanarPattern ⊕ FirstSourceEdge) : Fintype (MovingSourceVertexLabels p) := by
  cases p with
  | inl _ => exact inferInstanceAs (Fintype Bool)
  | inr _ => exact inferInstanceAs (Fintype Unit)

@[expose] def movingSourceVertexLabel : (p : RGPlanarPattern ⊕ FirstSourceEdge) →
    MovingSourceVertexLabels p → Bool
  | .inl _, b => b
  | .inr _, _ => false

/-- The factor assigned to one slot when a degree-one source coefficient
is opened at a distinguished vertex. -/
@[expose] noncomputable def movingSourceMarkedSlotCoefficient
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (e : FirstSourceEdge) (marked : Bool)
    (p : RGPlanarPattern ⊕ FirstSourceEdge) (b : MovingSourceVertexLabels p) : ℂ :=
  let V := movingSourceVertexSeries Q w (movingSourceLabelInput p (movingSourceVertexLabel p b))
  if marked then MvPowerSeries.coeff (Finsupp.single e 1) V else MvPowerSeries.constantCoeff V

/-- The marked factors multiply to the distinguished summand of the
degree-one Taylor coefficient (Theorem 5.13 [`thm:bulk-first-step`]). -/
theorem movingSourceMarkedSlotCoefficient_prod
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (e : FirstSourceEdge) {r : ℕ}
    (p : Fin (r + 1) → RGPlanarPattern ⊕ FirstSourceEdge)
    (v : Fin (r + 1)) (b : ∀ j, MovingSourceVertexLabels (p j)) :
    let q j := movingSourceLabelInput (p j) (movingSourceVertexLabel (p j) (b j))
    (∏ j, movingSourceMarkedSlotCoefficient Q w e (decide (j = v)) (p j) (b j)) =
      (∏ j ∈ Finset.univ.erase v, MvPowerSeries.constantCoeff
        (movingSourceVertexSeries Q w (q j))) *
      MvPowerSeries.coeff (Finsupp.single e 1) (movingSourceVertexSeries Q w (q v)) := by
  intro q
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ v)]
  unfold movingSourceMarkedSlotCoefficient
  simp only [decide_true, ite_true]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp [Finset.ne_of_mem_erase hj, q]

/-- On an embedded interaction slot, the label sum keeps the full quotient
coefficient and its exact edge-incidence factor. -/
theorem movingSourceMarkedSlotCoefficient_sum_projected_pattern
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : Ξ} (hξ : ξ ∈ F.parameterRange) (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} (hT : T ∈ F.tori)
    (P : RGPlanarPattern) (e : FirstSourceEdge) (marked : Bool) {S : Set HexVertex}
    (hS : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) S)
    (hPS : (rgPlanarPatternSupportFinset P : Set HexVertex) ⊆ S)
    (heS : (torusFirstStepSourceEdge e).1 ∈ S)
    (hchart : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset P) : Set HexCoord))
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset P : Set HexVertex))
    (hsmall : (rgTorusPatternSize (torusFirstTrees_projectPlanarPattern T P hi) : ℝ) <
      F.cstar * (T.scale : ℝ)) :
    let R := torusFirstTrees_projectPlanarPattern T P hi
    let E := rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e)
    (∑ b : MovingSourceVertexLabels (.inl P),
      movingSourceMarkedSlotCoefficient Q w e marked (.inl P) b) =
      if marked = true ∧ E ∉ R.1 then 0 else
        rgTorusLabelledCoefficient F β ξ hT w (fun _ => 1) R := by
  intro R E
  obtain ⟨ho, hm⟩ := movingSourceVertexSeries_projected_labelSum_of_joint_chart
    hβ hξ Q w hT P e hS hPS heS hchart hi hsmall
  change (∑ b : Bool, MvPowerSeries.coeff (Finsupp.single e 1)
    (movingSourceVertexSeries Q w (.inl (P, b)))) =
    if E ∈ R.1 then rgTorusLabelledCoefficient F β ξ hT w (fun _ => 1) R else 0 at hm
  cases marked
  · change (∑ b : Bool, MvPowerSeries.constantCoeff
      (movingSourceVertexSeries Q w (.inl (P, b)))) = _
    simpa only [Bool.false_eq_true, false_and, ite_false] using ho
  · change (∑ b : Bool, MvPowerSeries.coeff (Finsupp.single e 1)
      (movingSourceVertexSeries Q w (.inl (P, b)))) = _
    by_cases h : E ∈ R.1 <;> simpa only [h, not_true_eq_false, not_false_eq_true,
      and_true, and_false, true_and, ite_true, ite_false] using hm

/-- A projected bare slot gives one copy of the edge weight if it is the
chosen mark. A bare slot contributes zero at ordinary order. -/
theorem movingSourceMarkedSlotCoefficient_sum_projected_bare
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (T : RGTorusShape) (e f : FirstSourceEdge) (marked : Bool)
    {S : Set HexVertex} (hS : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) S)
    (heS : (torusFirstStepSourceEdge e).1 ∈ S)
    (hfS : (torusFirstStepSourceEdge f).1 ∈ S) :
    let E := rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e)
    let G := rgPlanarEdgeOrbit T (torusFirstStepSourceEdge f)
    (∑ b : MovingSourceVertexLabels (.inr f),
      movingSourceMarkedSlotCoefficient Q w e marked (.inr f) b) =
      if marked = true ∧ E = G then rgBerezinEdgeCoefficient T w (fun _ => 1) G else 0 := by
  intro E G
  have heq : E = G ↔ e = f := torusFirstStep_projectedSourceOrbit_eq_iff T hS e f heS hfS
  have hweight : rgPlanarBerezinEdgeCoefficient w (fun _ => 1) (torusFirstStepSourceEdge f) =
      rgBerezinEdgeCoefficient T w (fun _ => 1) G := rfl
  cases marked
  · simp [movingSourceMarkedSlotCoefficient, movingSourceLabelInput, movingSourceVertexLabel,
      movingSourceVertexSeries_constant]
  · change (∑ _ : Unit, MvPowerSeries.coeff (Finsupp.single e 1)
      (movingSourceVertexSeries Q w (.inr f))) = _
    simp [movingSourceVertexSeries_singleEdge, heq, hweight]

/-- Sum the signed marked term over the physical slot labels. The moving
cumulant, tested in any fixed output coordinate, can be taken outside the
label sum with its original logarithmic factorial (the proof of Theorem 5.13 [`thm:bulk-first-step`]; Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem movingFirstSourceMarkedTuple_sum_labels
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {ι : Type*} {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData ι C) (y : ι) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (e : FirstSourceEdge) {d r : ℕ} (site : Fin d → HexCoord)
    (p : Fin (r + 1) → RGPlanarPattern ⊕ FirstSourceEdge)
    (v : Fin (r + 1)) (probe : Algebra d → ℂ) :
    let B (j : Fin (r + 1)) := MovingSourceVertexLabels (p j)
    let q (b : ∀ j, B j) j := movingSourceLabelInput (p j) (movingSourceVertexLabel (p j) (b j))
    let unlabelled := fun j => movingSourceLabelInput (p j) false
    (∑ b : ∀ j, B j,
      (∏ j, movingSourceMarkedSlotCoefficient Q K.weights e (decide (j = v)) (p j) (b j)) *
        probe (movingFirstSourceUnitTerm L M K y site ⟨r, q b⟩)) =
      (∏ j, ∑ b : B j, movingSourceMarkedSlotCoefficient Q K.weights e (decide (j = v)) (p j) b) *
        probe (movingFirstSourceUnitTerm L M K y site ⟨r, unlabelled⟩) := by
  intro B q unlabelled
  have hunit (b : ∀ j, B j) : movingFirstSourceUnitTerm L M K y site ⟨r, q b⟩ =
      movingFirstSourceUnitTerm L M K y site ⟨r, unlabelled⟩ := by
    unfold movingFirstSourceUnitTerm
    exact congrArg _
      (movingFirstSourceCombinedCumulant_label_independent L M K y 1 site p
        (fun _ => false) (fun j => movingSourceVertexLabel (p j) (b j)) 1)
  simp_rw [hunit]
  rw [← Finset.sum_mul, Fintype.prod_sum]

end TiltedIsing.Impl.RG
