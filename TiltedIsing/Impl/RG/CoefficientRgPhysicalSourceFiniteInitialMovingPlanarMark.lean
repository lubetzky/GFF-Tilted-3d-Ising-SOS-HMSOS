-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingRootedMark

/-! # Planar marked factors after thin and fat labels are summed

On the common rooted index, each active slot carries the original planar
activity and all original edge weights (Theorem 5.13 [`thm:bulk-first-step`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]).
-/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann
open scoped Classical

/-- The edge of the rooted index agrees with the physical source edge
obtained from its black coordinate and orientation. -/
theorem TorusFirstTreesPlanarSourceEdge.toFirstSourceEdge_projects
    (e : TorusFirstTreesPlanarSourceEdge) :
    torusFirstStepSourceEdge e.toFirstSourceEdge = e.val := by
  have hB : blackVertex e.val.1.1 = e.val.1 := Prod.ext rfl e.property.2.symm
  have hW := lozengeNeighbor_edgeOrientation e.property.1
  rw [← hB] at hW
  exact Prod.ext hB (by simpa [torusFirstStepSourceEdge,
    TorusFirstTreesPlanarSourceEdge.toFirstSourceEdge, lozengeNeighbor, hB, e.property.2] using hW)

/-- Recombining both interaction labels, or the unique pure-source
label, gives the complete planar amplitude precisely on active slots. -/
theorem movingSourceMarkedSlotCoefficient_sum_planar
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ A.parameterRange} (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (e : TorusFirstTreesPlanarSourceEdge)
    (marked : Bool) (p : TorusFirstTreesPlanarInput) :
    let v := (p.combined false).map Prod.fst id
    let a := p.bareCoefficient A β ξ *
      ∏ f ∈ p.edges, rgPlanarBerezinEdgeCoefficient w (fun _ => 1) f
    (∑ b : MovingSourceVertexLabels v,
      movingSourceMarkedSlotCoefficient Q w e.toFirstSourceEdge marked v b) =
      if (if marked then e.val ∈ p.edges else p.isLeft = true) then a else 0 := by
  intro v a
  cases p with
  | inl P =>
    have hbase : (∑ b : Bool, firstTreeCanonicalInputCoefficient Q w (fun _ => 1) (P,b)) = a := by
      rw [Fintype.sum_bool, add_comm]
      exact firstTreeCanonicalInputCoefficient_add Q w (fun _ => 1) P
    have hmem : e.toFirstSourceEdge ∈ movingSourcePatternEdges P ↔
        e.val ∈ rgPlanarPatternEdges P := by
      rw [movingSourcePatternEdges, Finset.mem_preimage, e.toFirstSourceEdge_projects]
    cases marked
    · change (∑ b : Bool, MvPowerSeries.constantCoeff
        (movingSourceVertexSeries Q w (.inl (P,b)))) = a
      simpa only [movingSourceVertexSeries_constant] using hbase
    · change (∑ b : Bool, MvPowerSeries.coeff (Finsupp.single e.toFirstSourceEdge 1)
        (movingSourceVertexSeries Q w (.inl (P,b)))) =
          if e.val ∈ rgPlanarPatternEdges P then a else 0
      simp only [movingSourceVertexSeries_singleEdge, hmem]
      by_cases hp : e.val ∈ rgPlanarPatternEdges P
      · simpa only [hp, ite_true] using hbase
      · simp [hp]
  | inr f =>
    let f' : TorusFirstTreesPlanarSourceEdge := f
    have heq : e.toFirstSourceEdge = f'.toFirstSourceEdge ↔ e.val = f.val := by
      constructor
      · intro h
        rw [← e.toFirstSourceEdge_projects, ← f'.toFirstSourceEdge_projects, h]
      · intro h
        apply torusFirstStepSourceEdge_injective
        rw [e.toFirstSourceEdge_projects, f'.toFirstSourceEdge_projects, h]
    cases marked
    · change (∑ _ : Unit, MvPowerSeries.constantCoeff
        (movingSourceVertexSeries Q w (.inr f'.toFirstSourceEdge))) = 0
      simp [movingSourceVertexSeries_constant]
    · change (∑ _ : Unit, MvPowerSeries.coeff (Finsupp.single e.toFirstSourceEdge 1)
        (movingSourceVertexSeries Q w (.inr f'.toFirstSourceEdge))) =
          if e.val ∈ ({f.val} : Finset (HexVertex × HexVertex)) then a else 0
      simp [movingSourceVertexSeries_singleEdge, heq, f'.toFirstSourceEdge_projects,
        a, TorusFirstTreesPlanarInput.edges, TorusFirstTreesPlanarInput.bareCoefficient]
      rfl

/-- On each active slot, the signed planar term of the rooted limit is
exactly the sum over the actual labels with the original factorial. -/
theorem movingFirstSourceMarkedTuple_sum_planar_of_active
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ A.parameterRange} (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {r d : ℕ} (site : Fin d → HexCoord) (U : Finset (Fin (2*d)))
    (p : Fin (r+1) → TorusFirstTreesPlanarInput) (e : TorusFirstTreesPlanarSourceEdge)
    (v : Fin (r+1)) (he : e.val ∈ (p v).edges) (hv : ∀ j ≠ v, (p j).isLeft) :
    let x j := ((p j).combined false).map Prod.fst id
    let B j := MovingSourceVertexLabels (x j)
    let input (b : ∀ j, B j) j := movingSourceLabelInput (x j) (movingSourceVertexLabel (x j) (b j))
    let a j := (p j).bareCoefficient A β ξ *
      ∏ f ∈ (p j).edges, rgPlanarBerezinEdgeCoefficient K.weights (fun _ => 1) f
    (∑ b : ∀ j, B j,
      (∏ j, movingSourceMarkedSlotCoefficient Q K.weights e.toFirstSourceEdge
        (decide (j = v)) (x j) (b j)) *
        (monomialBasis d).coord U (movingFirstSourceUnitTerm L M K q site ⟨r, input b⟩)) =
      (monomialBasis d).coord U (movingFirstSourceCombinedCumulant L M K q 1 site
        (fun j => (p j).combined false) a) / ((r+1).factorial : ℂ) := by
  intro x B input a
  have hslot (j : Fin (r+1)) :
      (∑ b : B j, movingSourceMarkedSlotCoefficient Q K.weights e.toFirstSourceEdge
        (decide (j = v)) (x j) b) = a j := by
    have h := movingSourceMarkedSlotCoefficient_sum_planar Q K.weights e (decide (j = v)) (p j)
    by_cases hj : j = v
    · subst j
      simpa only [decide_true, ite_true, he, x, B, a] using h
    · simpa only [hj, decide_false, Bool.false_eq_true, ite_false, hv j hj, ite_true, x, B, a] using h
  have hinput (j : Fin (r+1)) : movingSourceLabelInput (x j) false = (p j).combined false := by
    dsimp only [x]
    cases p j <;> rfl
  dsimp only [input]
  rw [movingFirstSourceMarkedTuple_sum_labels Q K q L M e.toFirstSourceEdge site x v
    ((monomialBasis d).coord U)]
  have hproduct : (∏ j, ∑ b : MovingSourceVertexLabels (x j),
      movingSourceMarkedSlotCoefficient Q K.weights e.toFirstSourceEdge
        (decide (j = v)) (x j) b) = ∏ j, a j :=
    Finset.prod_congr rfl fun j _ => hslot j
  rw [hproduct, funext hinput]
  rw [movingFirstSourceCombinedCumulant_coefficient L M K q 1 site _ a]
  simp only [movingFirstSourceUnitTerm, map_smul, smul_eq_mul, div_eq_mul_inv]
  ring

end TiltedIsing.Impl.RG
