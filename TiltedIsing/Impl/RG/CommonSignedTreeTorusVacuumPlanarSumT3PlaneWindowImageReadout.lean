-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneImageFibre
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneWindowReadout
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldBareWindow
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWindowAllocation
import Mathlib.Tactic

/-! # Primitive plane logarithm on the original fixed-image rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

private theorem allocatedProduct_eq_zero_of_incompatible
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {k m : ℕ} (P : Fin k → TorusFirstTreesPlanarInput)
    (owner : Fin m → Fin k) (e : Fin m → CoefficientRgEdge)
    (h : ¬ ((∀ i, torusFirstStepSourceEdge (e i) ∈ (P (owner i)).edges) ∧
      ∀ v, (P v).isRight → ∃ i, owner i = v)) :
    (∏ v, vacuumPlanarAllocatedAmplitude D β ξ w (P v) (sourceAllocatedDirections owner e v)) = 0 := by
  classical
  by_cases hInc : ∀ i, torusFirstStepSourceEdge (e i) ∈ (P (owner i)).edges
  · have hFree : ¬ (∀ v, (P v).isRight → ∃ i, owner i = v) := fun hb => h ⟨hInc, hb⟩
    push_neg at hFree
    obtain ⟨v, hv, hNone⟩ := hFree
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    rw [vacuumPlanar_allocatedDirections_nil_of_no_owner owner e v hNone]
    simp [vacuumPlanarAllocatedAmplitude, hv]
  · push_neg at hInc
    obtain ⟨i, hi⟩ := hInc
    apply Finset.prod_eq_zero (Finset.mem_univ (owner i))
    unfold vacuumPlanarAllocatedAmplitude
    split
    · rfl
    · have hmem := vacuumPlanar_allocatedDirections_mem_of_owner owner e i
      have hzero : (0 : ℂ) ∈ (sourceAllocatedDirections owner e (owner i)).map
          (fun j => if torusFirstStepSourceEdge j ∈ (P (owner i)).edges then 1 else 0) :=
        List.mem_map.mpr ⟨e i, hmem, if_neg hi⟩
      rw [List.prod_eq_zero hzero, mul_zero]

/-- At either absorbed cutoff and a fixed relative image, the finite
primitive logarithm equals the signed sum of the original physical plane
rows at that image. The primitive window may contain omitted tuples.
The hypotheses identify the window coordinates and wave on each original
slot with the physical section at the same cutoff. -/
theorem physicalT3PlaneWindowFieldAtImage_eq_bareRows_of_siteReadout
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (e : Fin (m + 1) → CoefficientRgEdge) (γ : Fin m → rgPeriodLattice T.basis)
    (A : Finset TorusFirstTreesPlanarInput) {n : ℕ} (site : Fin n → HexCoord)
    (loc : HexVertex → Fin n) (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace G.modes)
    (j : Fin 2)
    (hsite : ∀ P ∈ A, ∀ x ∈ P.support, site (loc x) = torusFirstStepModeCoordinates x.1)
    (hwave : ∀ P ∈ A, ∀ x ∈ P.support, emit (if x.2 then whiteVector (loc x) else blackVector (loc x)) =
      physicalFieldBarePlanarRetainedWave G S O j x)
    (k : ℕ) (I : Finset (Fin (2 * G.modes))) :
    let C : Matrix (Fin n) (Fin n) ℂ := fun a b =>
      physicalVacuumNativeLatticeRow S.family S.member O j (site a - site b)
    let marks := vacuumLiftedSourceEdge T e γ
    let amp := physicalT3PlanarLabelledWindowAmplitude D β ξ w marks
    let Y t := ∑ P ∈ A, vacuumPlanarWindowInput loc (amp t) P
    let J := ExteriorAlgebra.map (LinearMap.id.prod emit)
    let order t := (monomialBasis G.modes).coord I (firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (externalCovarianceFunctional C) (J (Y t))) (k + 1))
    let v (i : Fin (m + 1)) : Fin (m + 1) → ℂ := Pi.single i 1
    let Owner := Fin (m + 1) → Fin (k + 1)
    let B (o : Owner) := {h : (Σ p : VacuumPlanarTuple T e o,
      PhysicalFieldBarePlanarHistory p.val.1 G.modes) //
        h.1.val.2 = γ ∧ ∀ v, h.1.val.1 v ∈ A}
    letI fieldAtImageFintype (o : Owner) : Fintype (B o) := by
      classical
      exact Fintype.ofEquiv _ (physicalT3PlaneWindowFieldHistoryEquiv T e o γ A)
    (((m + 1).factorial : ℂ)⁻¹) * iteratedFDeriv ℂ (m + 1) order 0 v =
      ∑ i : Σ o : Owner, B o,
        physicalFieldBarePlanarCutoffRow D β ξ w G S O e i.1 i.2.val.1 i.2.val.2 j I := by
  classical
  intro C marks amp Y J order v Owner B
  letI fieldAtImageRows (o : Owner) : Fintype (B o) :=
    Fintype.ofEquiv _ (physicalT3PlaneWindowFieldHistoryEquiv T e o γ A)
  let PType := Fin (k + 1) → ↥A
  let tuple (P : PType) := Subtype.val ∘ P
  let fits (o : Owner) (P : PType) :=
    (∀ i, torusFirstStepSourceEdge (marks i) ∈ (P (o i)).val.edges) ∧
      ∀ v, (P v).val.isRight → ∃ i, o i = v
  let word (P : PType) := vacuumBarePlanarWords (tuple P)
  let label (P : PType) := firstTreeInputSlotLabel (word P)
  let Hist (P : PType) := PhysicalFieldBarePlanarHistory (tuple P) G.modes
  let wave (x : HexVertex) := emit (if x.2 then whiteVector (loc x) else blackVector (loc x))
  let entry (o : Owner) (P : PType) (h : Hist P) :=
    (((m + 1).factorial : ℂ)⁻¹ * ((k + 1).factorial : ℂ)⁻¹ *
      ∏ i, vacuumPlanarAllocatedAmplitude D β ξ w (P i).val (sourceAllocatedDirections o marks i)) *
      torusFirstStepBBFCoordinateEntry (C.submatrix (loc ∘ label P) (loc ∘ label P))
        (firstTreeInputWordFamily (word P)) (fun l => !(label P l).2) id id (wave ∘ label P) I h
  let E : (Σ o : Owner, Σ P : PType, {_h : Hist P // fits o P}) ≃ (Σ o : Owner, B o) :=
    Equiv.sigmaCongrRight (fun o => physicalT3PlaneWindowFieldHistoryEquiv T e o γ A)
  let row (i : Σ o : Owner, B o) :=
    physicalFieldBarePlanarCutoffRow D β ξ w G S O e i.1 i.2.val.1 i.2.val.2 j I
  have hrow (o : Owner) (P : PType) (h : Hist P) (hp : fits o P) :
      row (E ⟨o, P, h, hp⟩) = entry o P h := by
    let owner (i) := (firstTreeInputSlotEnum (word P) i).1
    have hmem i : label P i ∈ (P (owner i)).val.support :=
      (vacuumPlanar_bareWords_mem_iff_support (tuple P) (owner i) (label P i)).mp (List.get_mem _ _)
    have hc : C.submatrix (loc ∘ label P) (loc ∘ label P) = fun a b =>
        physicalVacuumNativeLatticeRow S.family S.member O j
          (torusFirstStepModeCoordinates (label P a).1 - torusFirstStepModeCoordinates (label P b).1) := by
      funext a b
      exact congrArg (physicalVacuumNativeLatticeRow S.family S.member O j)
        (congrArg₂ Sub.sub
          (hsite _ (P (owner a)).property _ (hmem a))
          (hsite _ (P (owner b)).property _ (hmem b)))
    have hw : wave ∘ label P = physicalFieldBarePlanarRetainedWave G S O j ∘ label P :=
      funext fun i => hwave _ (P (owner i)).property _ (hmem i)
    unfold entry
    rw [hc, hw]
    rfl
  have hzero (o : Owner) (P : PType) (hp : ¬ fits o P) (h : Hist P) : entry o P h = 0 := by
    have hz := allocatedProduct_eq_zero_of_incompatible D β ξ w (tuple P) o marks hp
    change (∏ i, vacuumPlanarAllocatedAmplitude D β ξ w (P i).val
      (sourceAllocatedDirections o marks i)) = 0 at hz
    unfold entry
    rw [hz, mul_zero, zero_mul]
  haveI finiteHistory (P : PType) : Finite (Hist P) :=
    inferInstanceAs (Finite (PhysicalFieldBarePlanarHistory (tuple P) G.modes))
  have hsum := fieldWindow_sum_allocated_histories fits entry (row ∘ E)
    (fun o P h => hrow o P h.val h.property) hzero
  have hOrder := physicalT3PlanarWindow_fieldLogOrder_eq_allocatedSum D β ξ w marks
    (k := k) C loc emit A I
  have hFiniteRow : (∑' i, row i) = ∑ i, row i := tsum_fintype row
  change (((m + 1).factorial : ℂ)⁻¹) * iteratedFDeriv ℂ (m + 1) order 0 v = ∑ i, row i
  rw [← hFiniteRow, ← E.tsum_eq row]
  change _ = ∑' i, (row ∘ E) i
  rw [hsum]
  simpa only [tsum_fintype, entry, word, label, tuple, wave, order, J, Y, amp, v] using hOrder

end TiltedIsing.Impl.RG.Packet3

