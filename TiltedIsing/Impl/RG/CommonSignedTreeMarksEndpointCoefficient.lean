-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSourceWordSeries
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksEndpointMonomials
import TiltedIsing.Impl.RG.CoefficientRgSourceUltravioletMarkedTaylor
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialAnalytic

/-! # The ordered physical input with its exact repeated-mark factorial -/

public section

namespace TiltedIsing.Impl.RG.P188

open Packet3
open scoped ENNReal NNReal

private theorem monomialWindow_summable
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : Pos) (R : ℝ≥0) (hW : firstBulkSourceMarkedNorm w a c R < ⊤)
    (S : Finset FieldOccurrence) (F : Finset CoefficientRgEdge) (k : ℂ) :
    Summable fun μ : FirstBulkSourceMultiIndex =>
      if μ.support ⊆ F then ‖(if μ = 0 then 0 else k * w S μ)‖ *
        (R : ℝ) ^ μ.sum (fun _ n => n) else 0 := by
  classical
  have hs : Summable fun μ : FirstBulkSourceMultiIndex =>
      if μ = 0 ∨ ¬ μ.support ⊆ F then 0 else ‖w S μ‖ * (R : ℝ) ^ μ.toMultiset.toList.length := by
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact coefficientRgUltraviolet_summable_of_markedNorm w a c R hW F
    · exact coefficientRgFirstStepSourcePart_summable_of_markedNorm w a c R hW S hS F
  apply (hs.mul_left ‖k‖).congr
  intro μ
  have hlen : μ.toMultiset.toList.length = μ.sum (fun _ n => n) := by
    rw [Multiset.length_toList, Finsupp.card_toMultiset]
    rfl
  by_cases hμ : μ = 0 <;> by_cases hF : μ.support ⊆ F <;> simp [hμ, hF, norm_mul, hlen, mul_assoc]

/-- A positive word in the actual outer endpoint carries the fixed ordering
sign and Fermi phase, and exactly one multinomial share of its coefficient. -/
theorem firstStepOrderedSourceEndpoint_eq_monomialShare_of_markedNorm
    [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : Pos) (R : ℝ≥0) (hR : 0 < R) (hW : firstBulkSourceMarkedNorm w a c R < ⊤)
    (p : Fin 2 → ℝ × ℝ) (e : PosWord) (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    let v := initialEndpoint_originalTuple (fun i => (α i).1) (fun i => -x i)
    let k := if 2 ≤ n ∧ ∀ i, (α i).2 = JetMultiIndex.zero then
      initialEndpoint_orderingSign v * infraredFermiPhase p (fun i => (α i).1) x else 0
    let t := (e.1 :: e.2).get
    firstStepOrderedSourceEndpoint w p e n α x =
      k * w (Finset.univ.image v) (counts t) * sourceWordFactor t := by
  classical
  intro v k t
  rw [firstStepOrderedSourceEndpoint_eq_basedTupleReadout]
  let F := coefficientRgSourceTupleSupport t
  let q (μ : FirstBulkSourceMultiIndex) := if μ = 0 then 0 else k * w (Finset.univ.image v) μ
  have hq :
      coefficientRgFirstStepUltravioletSource (fun _ μ => k * w (Finset.univ.image v) μ) F =
        coefficientRgFirstStepUltravioletSource (fun _ => q) F := by
    funext A
    unfold coefficientRgFirstStepUltravioletSource coefficientRgFirstStepSourcePart
    apply tsum_congr
    intro μ
    by_cases h : μ = 0 <;> simp [q, h]
  change coefficientRgSourceTaylorReadout
      (coefficientRgFirstStepUltravioletSource (fun _ μ => k * w (Finset.univ.image v) μ) F)
      (fun i => ⟨t i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) = _
  rw [hq]
  have hp := sourceWords_hasFPowerSeriesOnBall_of_weightedCoefficients F q (by simp [q])
    (by exact_mod_cast hR) (monomialWindow_summable w a c R hW _ F k)
  rw [sourceTaylorReadout_eq_wordFactor_of_powerSeries _ q hp]
  change q (counts t) * sourceWordFactor t = _
  have hn : counts t ≠ 0 := by
    intro h
    have hd := counts_degree t
    rw [h, Finsupp.sum_zero_index] at hd
    simp [t] at hd
  rw [show q (counts t) = _ from if_neg hn]

end TiltedIsing.Impl.RG.P188
