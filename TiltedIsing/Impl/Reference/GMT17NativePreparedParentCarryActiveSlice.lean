-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarrySymbol
public import TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarrySlice
public import TiltedIsing.Impl.RG.JetKernelLowTranslation
public import TiltedIsing.Impl.RG.JetKernelLocalWords
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarrySymbol
import Mathlib.Tactic

/-! # Exact testing of the two displaced legs of the carry kernel -/

public section

namespace TiltedIsing.Impl.Reference.GMT17NativeShell

open GMT17Native TiltedIsing.Impl.RG

/-- At a fixed parent anchor, testing the sampled carry kernel on
the two active white occurrences gives the signed difference of the
two shifted evaluations. The other factors of the parent can remain
at their original sites. Taking `w` negative uses the same identity
for a subtracted inherited quartic. -/
theorem preparedParentCarryKernel_hasSum_activePair
    (D : InfraredShellData) (l : ℕ) {R : ℝ} (hR : R ≤ chartCellSamplingRadius D l)
    (w : ℂ) (t : ℤ × ℤ) (φ : JetLowFunction R 1) (ψ : JetLowFunction R 3) :
    let d := chartCellSamplingRadius D l
    let K := preparedParentCarryKernel d w
    let v := preparedParentCarryWhiteOffset
    HasSum (fun xy : (ℤ × ℤ) × (ℤ × ℤ) =>
      K.value 4 jetQuarticWord (preparedParentCarryTuple xy).val *
        (φ.value (jetShellSite (t - xy.1)) * ψ.value (jetShellSite (t - xy.2))))
      ((w / 2) * (φ.value (jetShellSite t + v) * ψ.value (jetShellSite t + v) -
        φ.value (jetShellSite t) * ψ.value (jetShellSite t))) := by
  intro d K v
  have hd : 0 < d := chartCellSamplingRadius_pos D l
  have hπ : 2 * d < Real.pi := by dsimp [d]; linarith [chartCellSamplingRadius_lt D l]
  have h := preparedParentCarryPairRow_hasSum_lowTest hd hR hπ w
    (φ.translate (jetShellSite t)) (ψ.translate (jetShellSite t))
  simp only [JetLowFunction.translate_value, add_zero] at h
  refine h.congr_fun ?_
  intro xy
  have hv : K.value 4 jetQuarticWord (preparedParentCarryTuple xy).val =
      preparedParentCarryPairRow d w xy := by
    have hh := carryPosValue d w (fun _ => JetMultiIndex.zero) (preparedParentCarryTuple xy)
    change (preparedParentCarryKernel d w).value 4 (fun i => (i, JetMultiIndex.zero))
      (preparedParentCarryTuple xy).val = _
    simpa [preparedParentCarryTuple] using hh
  have hsite (x : ℤ × ℤ) : jetShellSite (t - x) = jetShellSite t + jetShellSite (-x) := by
    apply Complex.ext <;> simp [jetShellSite, sub_eq_add_neg]
  rw [hv, hsite xy.1, hsite xy.2]

end TiltedIsing.Impl.Reference.GMT17NativeShell
