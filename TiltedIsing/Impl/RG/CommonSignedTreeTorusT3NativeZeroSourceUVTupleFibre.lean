-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVRootPin
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarOrders
public import TiltedIsing.Impl.RG.TorusFirstStepImagePeriodLift
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularLift
import Mathlib.Tactic

/-! # The full ordinary tuple fibre for the native ultraviolet vacuum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped Classical

noncomputable section

/-- An ordered source-free torus tuple below the common coefficient and
injective-chart thresholds at every endpoint. -/
@[expose] def PhysicalT3NativeUVRegularTorusTuple
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (k : ℕ) :=
  {p : Fin (k+1) → RGTorusPattern T // ∀ v, (rgTorusPatternSize (p v) : ℝ) <
    min F.cstar (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ)}

/-- The ordinary planar tuples satisfying the same endpoint-size test,
before any global-footprint or selected-line restriction. -/
@[expose] def PhysicalT3NativeUVRegularPlanarTuple
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (k : ℕ) :=
  {p : Fin (k+1) → RGPlanarPattern // ∀ v, (rgPlanarPatternSize (p v) : ℝ) <
    min F.cstar (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ)}

/-- Choose one regular representative of each ordinary tuple, keeping the
original projected patterns and their individual sizes. -/
theorem physicalT3_nativeUVRegularTuple_reference
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) {k : ℕ}
    (p : PhysicalT3NativeUVRegularTorusTuple F T k) :
    ∃ (ref : Fin (k+1) → RGPlanarPattern)
      (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset (ref v) : Set HexVertex)),
      (∀ v, torusFirstTrees_projectPlanarPattern T (ref v) (hi v) = p.val v) ∧
      (∀ v, rgPlanarPatternSize (ref v) = rgTorusPatternSize (p.val v)) ∧
      ∀ v, Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset (ref v)) : Set HexCoord) := by
  have hlift (v : Fin (k+1)) := lastMode_movingVacuum_regularLift_of_small F hT (p.val v)
    (p.property v)
  choose ref hi hproj hsize _ hchart using hlift
  exact ⟨ref, hi, hproj, hsize, hchart⟩

/-- Independently translate the reference endpoints by periods. Across
all regular torus tuples, these translated patterns visit each regular
ordinary planar tuple exactly once, with the projected endpoints in the
original order. -/
theorem physicalT3_nativeUVRegularTupleEquiv_of_references
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (k : ℕ)
    (ref : PhysicalT3NativeUVRegularTorusTuple F T k → Fin (k+1) → RGPlanarPattern)
    (hproj : ∀ p v, torusFirstStepPlanarPatternProjection T (ref p v) = some (p.val v)) :
    ∃ e : PhysicalT3NativeUVRegularTorusTuple F T k × (Fin (k+1) → rgPeriodLattice T.basis) ≃
        PhysicalT3NativeUVRegularPlanarTuple F T k,
      ∀ a v, (e a).val v = firstBulkTranslatePattern (a.2 v).val (ref a.1 v) := by
  have hsize (p : PhysicalT3NativeUVRegularTorusTuple F T k) (v : Fin (k+1)) :
      rgPlanarPatternSize (ref p v) = rgTorusPatternSize (p.val v) := by
    obtain ⟨hi, hp⟩ := (torusFirstStepPlanarPatternProjection_eq_some_iff T _ _).mp (hproj p v)
    rw [← hp, torusFirstStep_projectPlanarPattern_size]
  have hsmall (p : PhysicalT3NativeUVRegularTorusTuple F T k) (v : Fin (k+1)) :
      (rgPlanarPatternSize (ref p v) : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ) := by
    rw [hsize p v]
    exact (p.property v).trans_le
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  let lift p v := torusFirstStepPeriodLiftEquiv F T hT (ref p v) (hsmall p v) (p.val v) (hproj p v)
  let f (a : PhysicalT3NativeUVRegularTorusTuple F T k ×
      (Fin (k+1) → rgPeriodLattice T.basis)) : PhysicalT3NativeUVRegularPlanarTuple F T k :=
    ⟨fun v => (lift a.1 v (a.2 v)).val, fun v => by
      change (rgPlanarPatternSize (firstBulkTranslatePattern (a.2 v).val (ref a.1 v)) : ℝ) < _
      rw [torusFirstStep_translatePattern_size, hsize]
      exact a.1.property v⟩
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, fun _ _ => rfl⟩
  · rintro ⟨p, u⟩ ⟨q, v⟩ h
    have hLift j : (lift p j (u j)).val = (lift q j (v j)).val :=
      congrFun (congrArg Subtype.val h) j
    have hpq : p = q := by
      apply Subtype.ext
      funext j
      have hp := (lift p j (u j)).property
      rw [hLift j, (lift q j (v j)).property] at hp
      exact (Option.some.inj hp).symm
    subst q
    exact Prod.ext rfl (funext fun j => (lift p j).injective (Subtype.ext (hLift j)))
  · intro b
    have hinj (v : Fin (k+1)) : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset (b.val v) : Set HexVertex) :=
      (torusFirstStep_regularPlanar_supportInjective F T hT _ ((b.property v).trans_le
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)))).2
    let p : PhysicalT3NativeUVRegularTorusTuple F T k :=
      ⟨fun v => torusFirstTrees_projectPlanarPattern T (b.val v) (hinj v), fun v => by
        rw [torusFirstStep_projectPlanarPattern_size]
        exact b.property v⟩
    let fibre (v : Fin (k+1)) :
        {q : RGPlanarPattern // torusFirstStepPlanarPatternProjection T q = some (p.val v)} :=
      ⟨b.val v, (torusFirstStepPlanarPatternProjection_eq_some_iff T _ _).mpr ⟨hinj v, rfl⟩⟩
    refine ⟨(p, fun v => (lift p v).symm (fibre v)), Subtype.ext (funext fun v => ?_)⟩
    exact congrArg Subtype.val ((lift p v).apply_symm_apply (fibre v))

end

end TiltedIsing.Impl.RG.Packet3
