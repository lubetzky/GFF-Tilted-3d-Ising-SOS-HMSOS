-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterOrder
public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceWindowLimit
import TiltedIsing.Impl.RG.CoefficientRgMovingSourceTaylor
import TiltedIsing.Impl.RG.TorusFirstTreesPlanarIndexComparison
import Mathlib.Tactic

/-! # Combine the labelled window source slots in the moving source field -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Weak51

private theorem vacuumPlanarSpatial_scatterSource
    (e : Fin 2 → CoefficientRgEdge) (t : Fin 2 → ℂ) (edge : HexVertex × HexVertex) :
    let E := Finset.univ.image e
    let A (j : E) := ∑ i, if e i = j.val then t i else 0
    (∑ j : E, if torusFirstStepSourceEdge j.val = edge then A j else 0) =
      ∑ i, if torusFirstStepSourceEdge (e i) = edge then t i else 0 := by
  classical
  intro E A
  calc
    _ = ∑ j : E, ∑ i, if torusFirstStepSourceEdge j.val = edge then
          (if e i = j.val then t i else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : torusFirstStepSourceEdge j.val = edge <;> simp [A,h]
    _ = ∑ i, ∑ j : E, if torusFirstStepSourceEdge j.val = edge then
          (if e i = j.val then t i else 0) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      let j : E := ⟨e i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
      rw [Finset.sum_eq_single j]
      · simp [j]
      · intro k _ hk
        have hne : e i ≠ k.val := fun h => hk (Subtype.ext h.symm)
        simp [hne]
      · simp

/-- On the same original endpoint, the split coefficient in the
window polynomial is the vertex coefficient after adding
the two labelled amplitudes on coincident edges. The zero copy of
a free endpoint is discarded before the tuple sum. -/
theorem vacuumPlanarSpatial_splitSourceAmplitude_eq_moving
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (e : Fin 2 → CoefficientRgEdge) (t : Fin 2 → ℂ)
    (P : TorusFirstTreesPlanarInput) (fat : Bool) :
    let E := Finset.univ.image e
    let A (j : E) := ∑ i, if e i = j.val then t i else 0
    vacuumPlanarSpatialSplitSourceAmplitude Q w e t P fat =
      if P.isRight && fat then 0 else movingFirstSourceCoefficient Q w E A (P.combined fat) := by
  classical
  intro E A
  let B (edge : HexVertex × HexVertex) :=
    ∑ j : E, if torusFirstStepSourceEdge j.val = edge then A j else 0
  have hB (edge : HexVertex × HexVertex) :
      B edge = ∑ i, if torusFirstStepSourceEdge (e i) = edge then t i else 0 :=
    vacuumPlanarSpatial_scatterSource e t edge
  cases P with
  | inl p =>
    let x := ∑ i, if torusFirstStepSourceEdge (e i) ∈ rgPlanarPatternEdges p then t i else 0
    change firstTreeCanonicalInputCoefficient Q w (fun _ => 1) (p,fat) * Complex.exp x =
      rgPlanarPatternSourceMultiplier p B * firstTreeCanonicalInputCoefficient Q w (fun _ => 1) (p,fat)
    rw [mul_comm, rgPlanarPatternSourceMultiplier, ← Complex.exp_sum]
    have hs : (∑ edge ∈ rgPlanarPatternEdges p, B edge) = x := by
      simp_rw [hB]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : torusFirstStepSourceEdge (e i) ∈ rgPlanarPatternEdges p
      · rw [ite_eq_left hi, Finset.sum_eq_single (torusFirstStepSourceEdge (e i))]
        · simp
        · intro b _ hb
          exact ite_eq_right hb.symm
        · exact fun h => (h hi).elim
      · rw [ite_eq_right hi]
        apply Finset.sum_eq_zero
        intro b hb
        apply ite_eq_right
        intro he
        exact hi (he.symm ▸ hb)
    rw [hs]
  | inr p =>
    cases fat
    · let j := TorusFirstTreesPlanarSourceEdge.toFirstSourceEdge p
      have hj : torusFirstStepSourceEdge j = p.val := by
        have hb : blackVertex p.val.1.1 = p.val.1 := Prod.ext rfl p.property.2.symm
        have hw := lozengeNeighbor_edgeOrientation p.property.1
        rw [← hb] at hw
        exact Prod.ext hb (by
          simpa [j, TorusFirstTreesPlanarSourceEdge.toFirstSourceEdge, torusFirstStepSourceEdge,
            lozengeNeighbor, hb, p.property.2] using hw)
      have hx : (∑ i, if torusFirstStepSourceEdge (e i) ∈
          TorusFirstTreesPlanarInput.edges (Sum.inr p) then t i else 0) = movingSourceExtend E A j := by
        rw [← movingSource_edgeSource_apply E A j]
        change _ = B (torusFirstStepSourceEdge j)
        rw [hj,hB]
        simp only [TorusFirstTreesPlanarInput.edges, Finset.mem_singleton]
      simp only [vacuumPlanarSpatialSplitSourceAmplitude, Bool.false_eq_true, ite_false,
        Sum.isRight_inr, Bool.true_and, hx]
      change _ = if j ∈ E then firstSourceFreeCoefficient w (fun _ => 1)
          (movingSourceExtend E A) j else 0
      rw [firstSourceFreeCoefficient]
      rw [show (blackVertex j.1, whiteVertex (honeycombNeighborCoord j.1 j.2)) = p.val from hj]
      by_cases hm : j ∈ E
      · rw [ite_eq_left hm]
      · simp [movingSourceExtend, hm]
    · rfl

/-- The multi-index expansion on the reflected finite input
window sums to the change of the moving outer polynomial in the
specified support coordinate. The same window predicate is imposed on
each complete tuple before the sum over source multiplicities. -/
theorem vacuumPlanarSpatial_markedWindow_sourcePart_hasSum
    [LinearOrder FieldOccurrence] {I : Type*} {C : FirstStepFamilyConstants}
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (K : FirstStepFamilyData I C) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ HexCoord) (y : I) (J : Finset FirstSourceEdge) (A : J → ℂ)
    (S : Finset FieldOccurrence) (hS : FirstTreePhysicalSupport S) (W : Finset HexVertex)
    (hsum : Summable (movingSourceDoubleTerm Q K L M sites y J A S)) :
    let d := firstTreeSupportWindowSize sites S
    let U := firstTreeWindowLabels sites d S
    let fits (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) :=
      ∀ v, firstTreePatchSupport (firstSourceCombinedData L M (i.2 v)).2.2 ⊆ W
    let c (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) :=
      (monomialBasis d).coord U
        (movingFirstSourceSeriesTerm Q L M K y J A (firstTreeWindowSite sites d) i -
         movingFirstSourceSeriesTerm Q L M K y J 0 (firstTreeWindowSite sites d) i)
    HasSum (fun m : CoefficientRgFirstStepPlanarMultiIndex =>
      movingFirstStepMarkedWindowCoefficient Q K L M sites y S m W *
        mvMonomialValue (movingSourceExtend J A) m)
      (initialEndpoint_supportSign sites S * ∑' i, if fits i then c i else 0) := by
  classical
  intro d U fits c
  let T := FirstTreeInputTupleIndex FirstSourceCombinedInput
  let X (i : T) := (monomialBasis d).coord U
    (movingFirstSourceUnitTerm L M K y (firstTreeWindowSite sites d) i)
  let row (z : T × CoefficientRgFirstStepPlanarMultiIndex) :=
    if fits z.1 then movingSourceDoubleTerm Q K L M sites y J A S z else 0
  have hrow : Summable row := Summable.of_norm_bounded hsum.norm (fun z => by
    unfold row
    split <;> simp)
  have hi (i : T) : HasSum (fun m => row (i,m)) (if fits i then c i else 0) := by
    by_cases hf : fits i
    · simp only [row, hf, ite_true]
      have hh := (movingSourceTupleTaylor_hasSum_sourcePart Q K.weights J A i).mul_right (X i)
      simp only [c, movingFirstSourceSeriesTerm_eq_smul]
      rw [← sub_smul, map_smul, smul_eq_mul]
      refine hh.congr_fun (fun m => ?_)
      by_cases hm : m = 0 <;> simp [movingSourceDoubleTerm, X, hm, d, U]
    · simpa only [row, hf, ite_false] using
        (hasSum_zero : HasSum (fun _ : CoefficientRgFirstStepPlanarMultiIndex => (0 : ℂ)) 0)
  have hr := hrow.hasSum.prod_fiberwise hi
  have hm := hrow.prod_symm.hasSum.prod_fiberwise
    (fun m : CoefficientRgFirstStepPlanarMultiIndex => (hrow.prod_symm.prod_factor m).hasSum)
  have hsw : (∑' z : CoefficientRgFirstStepPlanarMultiIndex × T, row z.swap) = ∑' z, row z :=
    (Equiv.prodComm _ _).tsum_eq row
  rw [hsw, ← hr.tsum_eq] at hm
  refine (hm.mul_left (initialEndpoint_supportSign sites S)).congr_fun (fun m => ?_)
  by_cases hz : m = 0
  · simp [row, movingSourceDoubleTerm, movingFirstStepMarkedWindowCoefficient, hz]
  · have hguard : ¬ (m = 0 ∨ ¬ FirstTreePhysicalSupport S) := fun h => h.elim hz (fun h => h hS)
    rw [movingFirstStepMarkedWindowCoefficient, ite_eq_right hguard, mul_assoc]
    congr 1
    rw [← tsum_mul_right]
    apply tsum_congr
    intro i
    change (if fits i then movingSourceTupleTaylor Q K.weights m i * X i else 0) *
      mvMonomialValue (movingSourceExtend J A) m = row (i,m)
    by_cases hf : fits i
    · simp only [row, Prod.fst, Prod.snd, hf, ite_true, movingSourceDoubleTerm, hz, ite_false, X, d, U]
      ring
    · simp only [row, Prod.fst, hf, ite_false, zero_mul]

end TiltedIsing.Impl.RG.Packet3

