-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityUnitPrepared
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5LocalSource
import TiltedIsing.Impl.RG.DensityInitialContractions
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceRemainder
import all TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceZeroCentered

/-! # The Item 5 trim removes the direct unit carry at birth -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Adding a prescribed local bilinear leaves the full raw remainder
unchanged. The carried row excludes the zero jet and the Taylor monomial
vanishes at the relative origin. -/
theorem KernelChart.sourceR_add_sourceLocal (D : KernelChart) (j : ℕ)
    (e : CoefficientRgEdge) (V : Raw) (γ : Fin 2 → Fin 2 → ℂ) :
    D.sourceR j e (sourceRGRawAdd V (sourceLocal e γ)) = D.sourceR j e V := by
  classical
  letI : JetSamplingKernel := D.sampler
  have hUnitOrder (a : Fin 2) : 0 < (JetMultiIndex.unit a).order := by
    fin_cases a <;> decide
  let L := sourceLocal e γ
  have hAdd (a : Fin 2 → Fin 4) (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Pt) :
      bilinear e (sourceRGRawAdd V L) a m x = bilinear e V a m x + bilinear e L a m x := rfl
  have hLocal (a : Fin 2 → Fin 4) (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Pt)
      (h : m ≠ (fun _ => JetMultiIndex.zero) ∨ x ≠ 0) : bilinear e L a m x = 0 := by
    apply item5_sourceLocal_eq_zero_of_unsupported
    intro hSupport
    rcases h with hm | hx
    · exact hm hSupport.1
    · apply hx
      funext i
      apply add_right_cancel (b := anchor e)
      simpa only [Pi.zero_apply, zero_add] using congrFun hSupport.2 i
  have hTrim :
      (fun a => sourceBilinearSpatialRemainder D.shell j (bilinear e (sourceRGRawAdd V L) a)) =
        fun a => sourceBilinearSpatialRemainder D.shell j (bilinear e V a) := by
    funext a m x
    unfold sourceBilinearSpatialRemainder
    apply tsum_congr
    rintro ⟨r | r, hr⟩
    · simp only [remainderCoefficient, Sum.elim_inl, carried]
      split_ifs with hm
      · rfl
      · simp only [hAdd, hLocal a r.1 r.2 (Or.inl hm), add_zero]
    · simp only [remainderCoefficient, Sum.elim_inr, taylorCoefficient]
      by_cases hx : r.1 = 0
      · have hRow : sourceBilinearRow D.shell j r.1 r.2.1 r.2.2.1 r.2.2.2 = 0 := by
          rw [hx, sourceBilinearRow, Pi.zero_apply, jetTaylorMonomial_zero]
          · exact zero_mul _
          · exact hUnitOrder _
        rw [hRow, mul_zero, mul_zero]
      · simp only [hAdd, hLocal a zeroWord r.1 (Or.inr hx), add_zero]
  funext n α x
  change D.sourceR j e (sourceRGRawAdd V L) n α x = _
  by_cases hn : n = 2
  · subst n
    unfold KernelChart.sourceR
    rw [hTrim]
    simp only [sourceRGRawAdd, sourceRGRawSub, liftBilinear, sourceRGRawSector, dite_true, bilinear]
    have he : (fun i => (x i - anchor e) + anchor e) = x := by
      funext i
      exact sub_add_cancel _ _
    simp only [he, Prod.eta]
    ring
  · have hL : L n α x = 0 := dite_eq_right hn
    simp only [KernelChart.sourceR, sourceRGRawAdd, sourceRGRawSub, liftBilinear,
      sourceRGRawSector, hn, dite_false, hL, add_zero, sub_zero]

/-- The transported source remainder immediately after birth is the
trimmed signed contraction of the local unit, with its carry removed. -/
theorem Item5PrimitivePrefix.withUnitSource_sourcePrefix_succ_birth
    {D : KernelChart} (B : Item5PrimitivePrefix D) (hz : (B.history 0).2 = 0)
    (k : ℕ) (e : CoefficientRgEdge) (a b : Fin 2) :
    let U := (B.withUnitSource k e a b).sourcePrepared k
    (B.withUnitSource k e a b).sourcePrefix (k + 1) (e, []) =
      D.sourceR (k + 1) e (sourceRGRawMarkedContraction (B.paired k) (B.sourcePrepared k [])
        (U [e])) := by
  intro U
  change D.sourceR (k + 1) e (orderedField (B.paired k) U [e]) = _
  have hLocal := B.withUnitSource_sourcePrepared_birth hz k e a b
  rw [orderedField_singleton_eq_carry_add_marked, show U [e] = _ from hLocal]
  rw [show U [] = B.sourcePrepared k [] from B.withUnitSource_sourcePrepared_nil k k e a b]
  have hComm (X Y : Raw) : sourceRGRawAdd X Y = sourceRGRawAdd Y X := by
    funext n α x
    exact add_comm _ _
  rw [hComm, D.sourceR_add_sourceLocal]

/-- After the birth shell the prepared singleton carries only the
prescribed normalized remainder. The local source schedule has no
second insertion. -/
theorem Item5PrimitivePrefix.withUnitSource_sourcePrepared_succ_after_birth
    {D : KernelChart} (B : Item5PrimitivePrefix D) {k j : ℕ} (hk : k ≤ j)
    (e : CoefficientRgEdge) (a b : Fin 2) :
    let P := B.withUnitSource k e a b
    P.sourcePrepared (j + 1) [e] =
      sourceRGRawNormalize (1 + (B.history (j + 1)).2) (P.sourcePrefix (j + 1) (e, [])) := by
  intro P
  have hSource : P.source (j + 1) e = 0 := by
    funext u v
    simp [P, withUnitSource, show j + 1 ≠ k by omega]
  have hZ : KernelChart.z (P.state (j + 1)).1 = (B.history (j + 1)).2 := rfl
  funext n α x
  simp [sourcePrepared, KernelChart.sourceInput, hSource, hZ, sourceLocal_zero, sourceRGRawAdd]

end TiltedIsing.Impl.RG.Packet3
