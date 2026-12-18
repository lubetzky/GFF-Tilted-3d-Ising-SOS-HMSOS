-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldBareWindow
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWindowSourced
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialLabelledJet
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordFieldBareActivity
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledPolynomial
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldHistoryLimit
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldMomentJet
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionActivity
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialLabelledMap
import Mathlib.Tactic

/-! # Cancellation of the reciprocal emitted units in the bare field readout -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable local instance fieldBareScaleRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance fieldBareScaleSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

/-- Reciprocal units on the two emitted colours cancel for each labelled
history and hence in the positive labelled field readout at activity one. -/
theorem allWord_fieldBareWindow_rescale_of_scalarDisc
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {m : ℕ} (e : Fin (m+1) → CoefficientRgEdge)
    (W : Finset HexVertex) {n d : ℕ} (loc : HexVertex → Fin n)
    (C : Matrix (Fin n) (Fin n) ℂ) (emit emit₀ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (r : ℂ) (hr : r ≠ 0)
    (hEmit : ∀ x ∈ W, let v := if x.2 then whiteVector (loc x) else blackVector (loc x)
      emit v = (if x.2 then r⁻¹ else r) • emit₀ v)
    (I : Finset (Fin (2*d))) (hI : I.Nonempty)
    (R : ℝ) (hR : 0 < R) (B : ℕ → ℝ) (hB : Summable B) :
    let Y (t : Fin (m+1) → ℂ) := ∑ P ∈ vacuumPlanarWindowInputs W,
      vacuumPlanarWindowInput loc (physicalT3PlanarLabelledWindowAmplitude D β ξ w e t) P
    let v := allWordCoordinateDirection (m+1)
    let scalar (k : ℕ) t := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (gaussianCovarianceFunctional C) (Y t)) (k+1)
    let Z (E : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) t :=
      finiteVolumeShellMoment C LinearMap.id E (NormedSpace.exp (Y t))
    let read E t := (monomialBasis d).coord I
      (finiteVolumeConnectedInteraction ((grassmannScalarPart d (Z E t))⁻¹ • Z E t))
    (∀ k t, ‖t‖ < R → ‖scalar k t‖ ≤ B k) →
    gaussianCovarianceFunctional C (NormedSpace.exp (Y 0)) ≠ 0 →
    iteratedFDeriv ℂ (m+1) (read emit) 0 v =
      iteratedFDeriv ℂ (m+1) (read emit₀) 0 v := by
  classical
  intro Y v scalar Z read hMajor hBase
  let order (E : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) (k : ℕ) t :=
    (monomialBasis d).coord I (firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (externalCovarianceFunctional C)
        (ExteriorAlgebra.map (LinearMap.id.prod E) (Y t))) (k+1))
  let row (E : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) (k : ℕ) :=
    iteratedFDeriv ℂ (m+1) (order E k) 0 v
  have hSum (E : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) :
      HasSum (row E) (iteratedFDeriv ℂ (m+1) (read E) 0 v) :=
    allWord_fieldBareWindow_hasSum_orders_of_scalarDisc D β ξ w e W loc C E I hI R hR B hB hMajor hBase
  refine (hSum emit).unique ((hSum emit₀).congr_fun fun k => ?_)
  have he (E : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) :=
    physicalT3PlanarWindow_fieldLogOrder_eq_allocatedSum
      D β ξ w e (k := k) C loc E (vacuumPlanarWindowInputs W) I
  change row emit k = row emit₀ k
  have hn : ((m+1).factorial : ℂ)⁻¹ ≠ 0 := inv_ne_zero
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  apply mul_left_cancel₀ hn
  simp only [row,order,Y,v,allWordCoordinateDirection]
  refine (he emit).trans (Eq.trans ?_ (he emit₀).symm)
  apply Finset.sum_congr rfl
  intro P _
  apply Finset.sum_congr rfl
  intro owner _
  apply Finset.sum_congr rfl
  intro h _
  let c := ((m+1).factorial : ℂ)⁻¹ * ((k+1).factorial : ℂ)⁻¹ *
    ∏ i, vacuumPlanarAllocatedAmplitude D β ξ w (P i).val (sourceAllocatedDirections owner e i)
  apply congrArg (fun y : ℂ => c * y)
  let q := vacuumBarePlanarWords (Subtype.val ∘ P)
  let label := firstTreeInputSlotLabel q
  let a := firstTreeInputWordFamily q
  let colour i := !(label i).2
  let wave (E : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) (x : HexVertex) :=
    E (if x.2 then whiteVector (loc x) else blackVector (loc x))
  let u (x : HexVertex) := (if x.2 then r⁻¹ else r) • wave emit₀ x
  have hmem i : label i ∈ W := by
    let slot := firstTreeInputSlotEnum q i
    apply ((mem_vacuumPlanarWindowInputs W (P slot.1).val).mp (P slot.1).property)
    apply (vacuumPlanar_bareWords_mem_iff_support (Subtype.val ∘ P) slot.1 (label i)).mp
    exact List.get_mem _ _
  have hup : wave emit ∘ label = u ∘ label := funext (fun i => hEmit _ (hmem i))
  change torusFirstStepBBFCoordinateEntry C a colour (loc ∘ label) (loc ∘ label)
      (wave emit ∘ label) I h =
    torusFirstStepBBFCoordinateEntry C a colour (loc ∘ label) (loc ∘ label)
      (wave emit₀ ∘ label) I h
  rw [hup]
  exact vacuumPlanarWindow_fieldEntry_rescale (Subtype.val ∘ P) L M r hr C loc (wave emit₀) I h

end TiltedIsing.Impl.RG.Packet3

