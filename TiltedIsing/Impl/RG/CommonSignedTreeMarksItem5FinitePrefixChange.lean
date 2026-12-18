-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FinitePrefix

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FinitePrefix
import Mathlib.Tactic

/-! # The finite Wick telescope commutes with the source projection -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private theorem item5_liftBilinear_sub (e : CoefficientRgEdge) (K L : SourceBilinearKernel) :
    liftBilinear e (fun a m x => L a m x - K a m x) =
      sourceRGRawSub (liftBilinear e L) (liftBilinear e K) := by
  classical
  funext n a x
  by_cases hn : n = 2
  · subst n
    simp [liftBilinear, sourceRGRawSector, sourceRGRawSub]
  · simp [liftBilinear, sourceRGRawSector, sourceRGRawSub, hn]

/-- Finite projection commutes with the coefficientwise difference
in every field sector. The sampler, its output fibre and the exterior
projection are the same on both sides. -/
theorem KernelChart.item5_finiteSourceTrim_sub (D : KernelChart) (k : ℕ)
    (Z : Item5SamplingWindow) (e : CoefficientRgEdge) (K L : Raw) :
    D.item5FiniteSourceTrim k Z e (sourceRGRawSub L K) =
      sourceRGRawSub (D.item5FiniteSourceTrim k Z e L) (D.item5FiniteSourceTrim k Z e K) := by
  let T (V : Raw) := sourceBilinearAlternating (fun a =>
    @item5FiniteBilinearTrim D.sampler D.shell k Z (bilinear e V a))
  have he : bilinear e (sourceRGRawSub L K) =
      fun a m x => bilinear e L a m x - bilinear e K a m x := rfl
  have hT : T (sourceRGRawSub L K) = fun a m x => T L a m x - T K a m x := by
    funext a m x
    simp only [T, he, sourceBilinearAlternating, jetKernelOneStepAlternating,
      item5_finiteBilinearTrim_sub, mul_sub, Finset.sum_sub_distrib]
  change sourceRGRawAdd (sourceRGRawSub L K)
      (sourceRGRawSub (liftBilinear e (T (sourceRGRawSub L K)))
        (liftBilinear e (bilinear e (sourceRGRawSub L K)))) =
    sourceRGRawSub (sourceRGRawAdd L (sourceRGRawSub (liftBilinear e (T L)) (liftBilinear e (bilinear e L))))
      (sourceRGRawAdd K (sourceRGRawSub (liftBilinear e (T K)) (liftBilinear e (bilinear e K))))
  rw [hT, he, item5_liftBilinear_sub, item5_liftBilinear_sub]
  funext n a x
  simp only [sourceRGRawAdd, sourceRGRawSub]
  abel

/-- The source recursion sends the signed field difference through its
fixed finite projection at a singleton word. Longer words propagate
the difference of the entire field-bearing coefficient. -/
theorem Item5PrimitivePrefix.finiteSourcePrefix_succ_sub {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (F : ℕ → LatticeWindow) (Z : ℕ → Item5SamplingWindow)
    (j : ℕ) (p : PosWord) :
    let fields (B : Item5PrimitivePrefix D) :=
      item5FiniteOrderedField (F j) (B.paired j).value
        (D.sourceInput (B.state j) (B.finiteSourcePrefix F Z j) (B.source j)) (p.1 :: p.2)
    let changeRow := sourceRGRawSub (fields Y) (fields X)
    sourceRGRawSub (Y.finiteSourcePrefix F Z (j + 1) p) (X.finiteSourcePrefix F Z (j + 1) p) =
      if p.2 = [] then D.item5FiniteSourceTrim (j + 1) (Z j) p.1 changeRow else changeRow := by
  intro fields changeRow
  by_cases hp : p.2 = []
  · simp only [Item5PrimitivePrefix.finiteSourcePrefix, hp, ite_true, changeRow, fields,
      D.item5_finiteSourceTrim_sub]
  · simp only [Item5PrimitivePrefix.finiteSourcePrefix, hp, ite_false, changeRow, fields]

end TiltedIsing.Impl.RG.Packet3
