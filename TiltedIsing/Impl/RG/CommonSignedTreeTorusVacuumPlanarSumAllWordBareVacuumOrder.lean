-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneWindowImageReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordWindowDisc
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneWindowImageReadout
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldNativeActivity
import Mathlib.Tactic

/-! # The signed bare vacuum order at an arbitrary image tuple -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

/-- At either absorbed cutoff and a fixed relative image, the finite
primitive logarithm equals the signed sum of the original physical plane
rows at that image. The primitive window may contain omitted tuples.
The hypotheses identify the window coordinates and wave on each original
slot with the physical section at the same cutoff. -/
theorem allWord_bareVacuumWindowOrder_eq_rows_of_site
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (e : Fin (m + 1) → CoefficientRgEdge) (γ : Fin m → rgPeriodLattice T.basis)
    (A : Finset TorusFirstTreesPlanarInput) {n : ℕ} (site : Fin n → HexCoord)
    (loc : HexVertex → Fin n)
    (j : Fin 2)
    (hsite : ∀ P ∈ A, ∀ x ∈ P.support, site (loc x) = torusFirstStepModeCoordinates x.1)
    (k : ℕ) :
    let C : Matrix (Fin n) (Fin n) ℂ := fun a b =>
      physicalVacuumNativeLatticeRow S.family S.member O j (site a - site b)
    let marks := vacuumLiftedSourceEdge T e γ
    let amp := physicalT3PlanarLabelledWindowAmplitude D β ξ w marks
    let Y t := ∑ P ∈ A, vacuumPlanarWindowInput loc (amp t) P
    let order t := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (gaussianCovarianceFunctional C) (Y t)) (k+1)
    let v (i : Fin (m + 1)) : Fin (m + 1) → ℂ := Pi.single i 1
    let Owner := Fin (m + 1) → Fin (k + 1)
    let B (o : Owner) := {h : (Σ p : VacuumPlanarTuple T e o,
      VacuumBarePlanarHistory p.val.1) //
        h.1.val.2 = γ ∧ ∀ v, h.1.val.1 v ∈ A}
    (((m + 1).factorial : ℂ)⁻¹) * iteratedFDeriv ℂ (m + 1) order 0 v =
      ∑' i : Σ o : Owner, B o,
        physicalVacuumBarePlanarCutoffRow D β ξ w S O e i.1 i.2.val.1 i.2.val.2 j := by
  classical
  intro C marks amp Y order v Owner B
  let PType := Fin (k + 1) → ↥A
  let tuple (P : PType) := Subtype.val ∘ P
  let fits (o : Owner) (P : PType) :=
    (∀ i, torusFirstStepSourceEdge (marks i) ∈ (P (o i)).val.edges) ∧
      ∀ v, (P v).val.isRight → ∃ i, o i = v
  let word (P : PType) := vacuumBarePlanarWords (tuple P)
  let label (P : PType) := firstTreeInputSlotLabel (word P)
  let Hist (P : PType) := VacuumBarePlanarHistory (tuple P)
  let entry (o : Owner) (P : PType) (h : Hist P) :=
    (((m + 1).factorial : ℂ)⁻¹ * ((k + 1).factorial : ℂ)⁻¹ *
      ∏ i, vacuumPlanarAllocatedAmplitude D β ξ w (P i).val (sourceAllocatedDirections o marks i)) *
      torusFirstStepBBFCoordinateEntry (C.submatrix (loc ∘ label P) (loc ∘ label P))
        (firstTreeInputWordFamily (word P)) (fun l => !(label P l).2) id id (fun _ => 0) ∅ h
  let E : (Σ o : Owner, Σ P : PType, {_h : Hist P // fits o P}) ≃ (Σ o : Owner, B o) :=
    Equiv.sigmaCongrRight (fun o => physicalT3PlaneWindowFieldHistoryEquiv T e o γ A)
  let row (i : Σ o : Owner, B o) :=
    physicalVacuumBarePlanarCutoffRow D β ξ w S O e i.1 i.2.val.1 i.2.val.2 j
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
    unfold entry
    rw [hc]
    rfl
  have hzero (o : Owner) (P : PType) (hp : ¬ fits o P) (h : Hist P) : entry o P h = 0 := by
    have hz := allocatedProduct_eq_zero_of_incompatible D β ξ w (tuple P) o marks hp
    change (∏ i, vacuumPlanarAllocatedAmplitude D β ξ w (P i).val
      (sourceAllocatedDirections o marks i)) = 0 at hz
    unfold entry
    rw [hz, mul_zero, zero_mul]
  haveI finiteHistory (P : PType) : Finite (Hist P) :=
    inferInstanceAs (Finite (VacuumBarePlanarHistory (tuple P)))
  have hsum := fieldWindow_sum_allocated_histories fits entry (row ∘ E)
    (fun o P h => hrow o P h.val h.property) hzero
  let emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace 0 := 0
  let shell := vacuumPlanarSpatial_shellMomentLinear C LinearMap.id emit
  have hEq (t : Fin (m+1) → ℂ) : order t =
      (monomialBasis 0).coord ∅ (firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries shell.toLinearMap (Y t)) (k+1)) :=
    (fieldNativeActivity_scalarLogCoeff C emit (Y t) (k+1)).symm
  have hOrder := physicalT3PlanarWindow_fieldLogOrder_eq_allocatedSum D β ξ w marks
    (k := k) C loc emit A ∅
  have hSource :
      (fun t => (monomialBasis 0).coord ∅ (firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries (externalCovarianceFunctional C)
          (ExteriorAlgebra.map (LinearMap.id.prod emit) (Y t))) (k+1))) = order := by
    funext t
    rw [hEq t]
    apply congrArg (fun a => (monomialBasis 0).coord ∅ a)
    apply congrArg (fun f => firstSourceOrdinaryLogCoefficient f (k+1))
    apply PowerSeries.ext
    intro l
    simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk]
    rw [← map_pow]
    rfl
  change (((m + 1).factorial : ℂ)⁻¹) * iteratedFDeriv ℂ (m + 1) order 0 v = ∑' i, row i
  rw [← E.tsum_eq row]
  change _ = ∑' i, (row ∘ E) i
  rw [hsum]
  dsimp only at hOrder
  rw [hSource] at hOrder
  simp only [tsum_fintype,entry,word,label,tuple,emit,LinearMap.zero_apply,Function.comp_def,
    order,Y,amp,v] at hOrder ⊢
  exact hOrder

end TiltedIsing.Impl.RG.Packet3

