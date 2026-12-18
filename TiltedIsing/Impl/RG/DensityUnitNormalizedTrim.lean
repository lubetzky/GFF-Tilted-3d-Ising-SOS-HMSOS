-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityUnitTrim
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceRemainder
import TiltedIsing.Impl.RG.DensityInitialContractions

/-! # Outgoing field units of the trimmed Item 5 birth -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The source trim preserves field degree, so the outgoing field
normalization can be applied directly to the signed input of the trim. -/
theorem KernelChart.sourceR_normalize (D : KernelChart) (j : ℕ) (e : CoefficientRgEdge)
    (ζ : ℂ) (K : Raw) :
    D.sourceR j e (sourceRGRawNormalize ζ K) = sourceRGRawNormalize ζ (D.sourceR j e K) := by
  let _ : JetSamplingKernel := D.sampler
  let c := ζ⁻¹ ^ (2 / 2 : ℕ)
  have hCoeff (a : Fin 2 → Fin 4) (r : RemainderRow) :
      remainderCoefficient D.shell j (bilinear e (sourceRGRawNormalize ζ K) a) r =
        c * remainderCoefficient D.shell j (bilinear e K a) r := by
    cases r with
    | inl r =>
      by_cases h : r.1 = zeroWord <;>
        simp [remainderCoefficient, carried, h, c, bilinear, sourceRGRawNormalize]
    | inr r =>
      simp only [remainderCoefficient, Sum.elim_inr, taylorCoefficient, bilinear,
        sourceRGRawNormalize, ← mul_assoc, c]
  have hR (a : Fin 2 → Fin 4) (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Pt) :
      sourceBilinearSpatialRemainder D.shell j (bilinear e (sourceRGRawNormalize ζ K) a) m x =
        c * sourceBilinearSpatialRemainder D.shell j (bilinear e K a) m x := by
    unfold sourceBilinearSpatialRemainder
    simp only [hCoeff, tsum_mul_left]
  have hAlt (a : Fin 2 → Fin 4) (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Pt) :
      sourceBilinearAlternating (fun b => sourceBilinearSpatialRemainder D.shell j
        (bilinear e (sourceRGRawNormalize ζ K) b)) a m x =
        c * sourceBilinearAlternating (fun b => sourceBilinearSpatialRemainder D.shell j
          (bilinear e K b)) a m x := by
    simp only [sourceBilinearAlternating, jetKernelOneStepAlternating, hR]
    conv_rhs => rw [← mul_assoc, mul_comm c _, mul_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro π _
    ring
  funext n α x
  by_cases hn : n = 2
  · subst n
    simp only [KernelChart.sourceR, sourceRGRawAdd, sourceRGRawSub, liftBilinear,
      sourceRGRawSector, dite_true, hAlt, bilinear, sourceRGRawNormalize, c]
    ring
  · simp [KernelChart.sourceR, sourceRGRawAdd, sourceRGRawSub, liftBilinear,
      sourceRGRawSector, hn, sourceRGRawNormalize]

/-- At the first shell after birth the prepared singleton is the trim
of the signed contraction normalized with the receiving field ratio. -/
theorem Item5PrimitivePrefix.withUnitSource_sourcePrepared_succ_birth_eq_normalizedTrim
    {D : KernelChart} (B : Item5PrimitivePrefix D) (hz : (B.history 0).2 = 0)
    (k : ℕ) (e : CoefficientRgEdge) (a b : Fin 2)
    (hζ : (B.history (k + 1)).2 = B.outgoing k) :
    let P := B.withUnitSource k e a b
    P.sourcePrepared (k + 1) [e] =
      D.sourceR (k + 1) e (sourceRGRawNormalize (1 + B.outgoing k)
        (sourceRGRawMarkedContraction (B.paired k) (B.sourcePrepared k []) (P.sourcePrepared k [e]))) := by
  intro P
  rw [B.withUnitSource_sourcePrepared_succ_after_birth le_rfl e a b,
    B.withUnitSource_sourcePrefix_succ_birth hz k e a b, hζ, D.sourceR_normalize]

end TiltedIsing.Impl.RG.Packet3
