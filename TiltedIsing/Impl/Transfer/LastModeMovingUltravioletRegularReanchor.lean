-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularTuples
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletTranslation
import TiltedIsing.Impl.RG.TorusFirstStepImageMI2Fibre
import TiltedIsing.Impl.RG.BulkFirstStepTranslatedSlots

/-! # Reanchoring the regular moving bulk fibres -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers
open scoped Classical

/-- Projecting a translated planar lift shifts every quotient edge orbit
without changing its orientation (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingProjectTranslatePattern
    (T : RGTorusShape) (z : HexCoord) (P : RGPlanarPattern)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset P : Set HexVertex)) :
    torusFirstTrees_projectPlanarPattern T (firstBulkTranslatePattern z P)
      (lastMode_bulkTranslatePattern_quotient_inj z P hi) =
    lastModeUltravioletPatternShift T (z : HexCoord ⧸ rgPeriodLattice T.basis)
      (torusFirstTrees_projectPlanarPattern T P hi) := by
  apply Subtype.ext
  rw [torusFirstStep_projectPlanarPattern_edges, lastModeUltravioletPatternShift_val,
    torusFirstStep_projectPlanarPattern_edges]
  change Finset.image (rgPlanarEdgeOrbit T) (hmsosRgPlanarEdges (firstBulkTranslatePattern z P)) = _
  rw [firstBulkTranslatePattern_edges, Finset.image_image, Finset.map_eq_image, Finset.image_image]
  apply Finset.image_congr
  intro e _
  apply Prod.ext
  · apply Subtype.ext
    by_cases h : e.1.2
    · simp [rgTranslatePlanarEdge, translateHex, h, rgPlanarEdgeOrbit, quotientHex, lastModeUltravioletEdgeShift,
        lastModeUltravioletVertexShift, Equiv.addRight, QuotientAddGroup.mk_add]
    · simp [rgTranslatePlanarEdge, translateHex, h, rgPlanarEdgeOrbit, quotientHex, lastModeUltravioletEdgeShift,
        lastModeUltravioletVertexShift, Equiv.addRight, QuotientAddGroup.mk_add, blackVertex]
  · exact edgeOrientation_translateSurfaceEdge z e.1 e.2

/-- Reanchoring the canonical lifts permutes the regular tuple carrier
at each cumulant order. In particular the translated planar fibres
visit every regular quotient tuple once (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingRegularTupleShift
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (T : RGTorusShape)
    (hT : T ∈ A.tori) (z : HexCoord) (m : ℕ) :
    let Regular := {P : Fin (m + 1) → TorusFirstTreesSmallPattern A T //
      ∀ j, (rgTorusPatternSize (P j).val : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)}
    ∃ e : Equiv.Perm Regular, ∀ (P : Regular) j,
      let p := A.planarLift T hT (P.val j).val (P.val j).property
      let hi := torusFirstTrees_canonicalLift_injective A T hT (P.val j)
      ((e P).val j).val = torusFirstTrees_projectPlanarPattern T (firstBulkTranslatePattern z p)
        (lastMode_bulkTranslatePattern_quotient_inj z p hi) := by
  intro Regular
  let shift := lastModeUltravioletPatternShift T (z : HexCoord ⧸ rgPeriodLattice T.basis)
  have hsize (P : RGTorusPattern T) : rgTorusPatternSize (shift P) = rgTorusPatternSize P := by
    unfold rgTorusPatternSize
    rw [lastModeUltravioletPatternShift_val, Finset.card_map]
  let eSmall : Equiv.Perm (TorusFirstTreesSmallPattern A T) :=
    shift.subtypeEquiv (fun P => by rw [hsize])
  let eTuple := Equiv.piCongrRight (fun _ : Fin (m + 1) => eSmall)
  let e : Equiv.Perm Regular := eTuple.subtypeEquiv (fun P => by
    change (∀ j, (rgTorusPatternSize (P j).val : ℝ) < _) ↔
      ∀ j, (rgTorusPatternSize (shift (P j).val) : ℝ) < _
    simp only [hsize])
  refine ⟨e, fun P j => ?_⟩
  change shift (P.val j).val = _
  rw [lastMode_movingProjectTranslatePattern T z _ (torusFirstTrees_canonicalLift_injective A T hT (P.val j)),
    torusFirstTrees_project_canonicalLift]

set_option backward.isDefEq.respectTransparency false in
/-- Summing the signed regular planar support coordinates gives exactly
one regular physical bulk row, reanchored at the first output site.
The ordered input factorial cancels before reindexing the translated
tuple fibres (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingRegularBulkSupport_eq_reanchoredRow_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ A.tori) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (y : Fin 3 → ℂ) {ι : Type*} {C₁ : FirstStepFamilyConstants}
    (D : FirstStepFamilyData ι C₁) (member : ι) (r : ℝ) (sites : ℕ ≃ HexCoord)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (U : Finset (Fin (2 * d))) (hU₂ : 2 ≤ U.card) :
    let n := U.card - 2
    let hU : U.card = n + 2 := by omega
    let Γ := rgPeriodLattice T.basis
    let pin : Fin U.card := ⟨0, by omega⟩
    let en : Fin U.card ≃ U :=
      (finCongr (Fintype.card_coe U).symm).trans (Fintype.equivFin U).symm
    let gT (j : Fin U.card) := (en j).val
    let colour (j : Fin U.card) := (out (gT j)).2
    let pos (j : Fin U.card) := (out (gT j)).1
    let root := pos pin
    let tail (j : Fin (n + 1)) := pos (finCongr hU.symm j.succ)
    let col := colour ∘ finCongr hU.symm
    let E := lastModeUltravioletRelativeOutputLifts Γ root tail
    let row : TorusFirstStepImageRow Γ n := (col, fun j => tail j - root)
    let offset := ∏ j, torusFirstStepImageTwist T y n col j (E ⟨0, rfl⟩ j)
    let phase := ∏ j, torusFirstStepImageVertexPhase y (infraredTorusImageEquiv Γ (pos j, 0), colour j)
    let sign := (monomialBasis d).coord U
      (ExteriorAlgebra.ιMulti ℂ U.card (fun j => Pi.single (gT j) 1))
    let a := min A.cstar (18 * A.shapeConstant)⁻¹
    let f := lastMode_movingBulkRowTerm Q L M D member r sites T y n row
    let I := FirstTreeInputTupleIndex FirstTreeCanonicalInput
    let J := FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)))
    let fibre (p : J) := ∑' x : (Fin (n + 1) → Γ) ×
        {i : I // ∃ hi, torusFirstStepCanonicalTupleProject T i hi = p},
      f (x.1, x.2.val)
    let Regular (m : ℕ) := {P : Fin (m + 1) → TorusFirstTreesSmallPattern A T //
      ∀ j, (rgTorusPatternSize (P j).val : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)}
    let p {m : ℕ} (P : Regular m) (j : Fin (m + 1)) :=
      A.planarLift T hT (P.val j).val (P.val j).property
    let hi {m : ℕ} (P : Regular m) (j : Fin (m + 1)) :=
      torusFirstTrees_canonicalLift_injective A T hT (P.val j)
    Summable f →
    (∑' m : ℕ, ∑' P : Regular m, lastMode_regularBulkFibreCoordinate Q L M (p P)
      (hi P) y D member r out sites U / ((m + 1).factorial : ℂ)) =
      (offset⁻¹ * (phase⁻¹ * sign)) *
        ∑' j : J, if torusFirstStepImageTorusLarge T a j then 0 else fibre j := by
  intro n hU Γ pin en gT colour pos root tail col E row offset phase sign a f I J fibre Regular p hi hf
  let z := -infraredTorusImageEquiv Γ (root, 0)
  let C := offset⁻¹ * (phase⁻¹ * sign)
  let large := torusFirstStepImageTorusLarge T a
  let term (j : J) := if large j then 0 else fibre j
  have hs : Summable term :=
    (lastMode_movingPhysicalBulkRegular_eq_tsum_torusTuples_of_summable
      Q L M sites D member r T hT y n row a (min_le_right _ _) hf).1
  have hind : (∑' j : J, term j) = ∑' j : J, if large j then 0 else term j :=
    tsum_congr fun j => by by_cases hj : large j <;> simp [term, hj]
  change _ = C * ∑' j : J, term j
  rw [hind, lastMode_movingRegularTuple_tsum A T term hs, ← tsum_mul_left]
  apply tsum_congr
  intro m
  obtain ⟨e, he⟩ := lastMode_movingRegularTupleShift A T hT z m
  let torusTuple (P : Regular m) : J := ⟨m, fun j => Sum.inl (P.val j).val⟩
  let physical (P : Regular m) : J := ⟨m, fun j => Sum.inl
    (torusFirstTrees_projectPlanarPattern T (firstBulkTranslatePattern z (p P j))
      (lastMode_bulkTranslatePattern_quotient_inj z (p P j) (hi P j)))⟩
  have hproj (P : Regular m) : physical P = torusTuple (e P) := by
    apply congrArg (Sigma.mk m)
    funext j
    exact congrArg Sum.inl (he P j).symm
  have hreg (P : Regular m) : ¬ large (torusTuple P) :=
    (lastMode_movingRegularTupleEquiv A T ⟨m, P⟩).property
  change _ = C * ∑' P : Regular m, term (torusTuple P)
  rw [← e.tsum_eq (fun P => term (torusTuple P)), ← tsum_mul_left]
  apply tsum_congr
  intro P
  rw [show term (torusTuple (e P)) = fibre (physical P) by
    change (if large (torusTuple (e P)) then 0 else fibre (torusTuple (e P))) = _
    rw [ite_eq_right (hreg (e P)), hproj]]
  unfold lastMode_regularBulkFibreCoordinate
  rw [dite_eq_left hU₂]
  change (offset⁻¹ * ((phase⁻¹ * sign * ((m + 1).factorial : ℂ)) * fibre (physical P))) /
    ((m + 1).factorial : ℂ) = C * fibre (physical P)
  have hfac : ((m + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  dsimp only [C]
  rw [div_eq_iff hfac]
  ring

end TiltedIsing.Impl.Transfer
