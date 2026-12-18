-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBLocalMassProjection

/-! # The first change of prepared inputs under the local mass projection -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem Item5PrescribedExpansion.withoutLocalMass_sourcePrefix_one {D : KernelChart}
    (Y : Item5PrescribedExpansion D) :
    Y.withoutLocalMass.toPrimitive.sourcePrefix 1 = Y.toPrimitive.sourcePrefix 1 := rfl

/-- Both shell-one preparations have the same inherited remainder for every
source word. The local table at shell one is the only change. -/
theorem Item5PrescribedExpansion.withoutLocalMass_sourcePrepared_one {D : KernelChart}
    (Y : Item5PrescribedExpansion D) :
    Y.withoutLocalMass.toPrimitive.sourcePrepared 1 =
      D.sourceInput (Y.toPrimitive.state 1) (Y.toPrimitive.sourcePrefix 1)
        (fun e v u => if v = u then Y.source 1 e v u else 0) := by
  unfold Item5PrimitivePrefix.sourcePrepared
  rw [Y.withoutLocalMass_sourcePrefix_one]
  rfl

/-- For a singleton at the first positive shell, the first term on each
side is the same normalized, trimmed carry. The second term is the
off-diagonal local source removed by the projection. -/
theorem Item5PrescribedExpansion.sourcePrepared_one_sub_withoutLocalMass_singleton
    {D : KernelChart} (Y : Item5PrescribedExpansion D) (e : CoefficientRgEdge) :
    sourceRGRawSub (Y.toPrimitive.sourcePrepared 1 [e])
      (Y.withoutLocalMass.toPrimitive.sourcePrepared 1 [e]) =
        sourceRGRawSub (sourceLocal e (Y.source 1 e))
          (sourceLocal e (fun v u => if v = u then Y.source 1 e v u else 0)) := by
  rw [Y.withoutLocalMass_sourcePrepared_one]
  funext n a x
  simp only [Item5PrimitivePrefix.sourcePrepared, KernelChart.sourceInput,
    ne_eq, one_ne_zero, not_false_eq_true, and_self, ite_true, sourceRGRawSub, sourceRGRawAdd]
  have h : Y.toPrimitive.source 1 e = Y.source 1 e := rfl
  rw [h]
  abel

/-- In the ordered black–white zero-jet row, only mixed entries at the
source anchor change in the first positive shell. -/
theorem Item5PrescribedExpansion.sourcePrepared_one_sub_withoutLocalMass_coefficient
    {D : KernelChart} (Y : Item5PrescribedExpansion D) (e : CoefficientRgEdge)
    (v u : Fin 2) (x : Fin 2 → Pt) :
    sourceRGRawSub (Y.toPrimitive.sourcePrepared 1 [e])
      (Y.withoutLocalMass.toPrimitive.sourcePrepared 1 [e]) 2
      (fun i => ((![jetBlackLabel v, jetWhiteLabel u] : Fin 2 → Fin 4) i, JetMultiIndex.zero))
      (fun i => x i + anchor e) =
      if v ≠ u ∧ x = 0 then Y.source 1 e v u else 0 := by
  rw [Y.sourcePrepared_one_sub_withoutLocalMass_singleton]
  simp only [sourceRGRawSub, item5_sourceLocal_coefficient]
  by_cases h : v = u <;> by_cases hx : x = 0 <;> simp [h, hx]

end TiltedIsing.Impl.RG.Packet3
