-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordNativeRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusRepeatedRoots
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordNativeRows
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOrderedTranslation

/-! # Exact transport of the connected field roots through the source labels -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The synthetic coordinates of the finite Taylor polynomial reindex the
original field roots for each subword. Allocating a subword preserves its
order and factorial at every vertex. -/
theorem allWord_nativeFieldRoot_eq_of_labelMap
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (V : Finset Pt)
    {m : ℕ} (U : SourceWord → Raw) (w labels : Fin m → CoefficientRgEdge)
    (h : Function.Injective labels) (f : CoefficientRgEdge → CoefficientRgEdge)
    (hf : f ∘ labels = w) (e : SourceWord) (he : e.Sublist (List.ofFn labels))
    (i : OrderedFieldRoot) :
    let T := vacuumPlanarSpatialTaylorInput (allWordRawGerm U w) (allWordRawGermDirection labels) 0
    orderedFieldRoot g (vacuumPlanarSpatialRestrict V T) e i =
      orderedFieldRoot g (vacuumPlanarSpatialRestrict V U) (e.map f) i := by
  intro T
  let K := vacuumPlanarSpatialRestrict V T
  let L := vacuumPlanarSpatialRestrict V U
  have hT (u : SourceWord) (hu : u.Sublist (List.ofFn labels)) : K u = L (u.map f) := by
    have hEq : T u = U (u.map f) := by
      obtain ⟨mask,hm⟩ := allWordSubword_exists_of_sublist m labels u hu
      rw [← hm,List.map_ofFn,← allWordSubword_comp,hf]
      exact allWordRawGerm_taylor_subword U w labels h mask
    funext n a x
    unfold K L vacuumPlanarSpatialRestrict
    rw [hEq]
  change orderedFieldRoot g K e i = orderedFieldRoot g L (e.map f) i
  rcases i with _ | d | ⟨k,d⟩
  · exact hT e he
  · simp only [orderedFieldRoot,hT e he]
  · funext n a x
    let row (J : Fin (k+2) → Raw) := sourceRGRawColorContraction g (k+2) d J n a x
    have hAlloc : allocate e K row = allocate e (L ∘ List.map f) row := by
      unfold allocate
      apply congrArg ((e.length.factorial : ℂ)⁻¹ * ·)
      apply Finset.sum_congr rfl
      intro owner _
      apply congrArg ((∏ j, ((subword e owner j).length.factorial : ℂ)) * ·)
      exact congrArg row (funext fun j => hT _ ((allWord_subword_sublist e owner j).trans he))
    exact congrArg (((k+2).factorial : ℂ)⁻¹ * ·)
      (hAlloc.trans (allocate_map f e L row).symm)

end TiltedIsing.Impl.RG.Packet3

