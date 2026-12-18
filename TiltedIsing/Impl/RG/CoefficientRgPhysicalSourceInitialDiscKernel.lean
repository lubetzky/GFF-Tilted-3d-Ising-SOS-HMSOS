-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialAreaWeight
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # Common domination of both initial source slots -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal

/-- Each physical first-step field coefficient is differentiable on
the one-edge disc. The phase and orientation sign are independent of
the source value (Theorem 5.13 [`thm:bulk-first-step`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem coefficientRgFirstStepSourceField_singleEdgeDifferentiable_of_markedNorm
    [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : NNReal) (hρ : 0 < ρ)
    (h : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    (p : Fin 2 → ℝ × ℝ) (e : CoefficientRgEdge)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) {t : ℂ}
    (ht : t ∈ Metric.ball (0 : ℂ) ((ρ : ℝ) / 2)) :
    DifferentiableAt ℂ (fun z : ℂ =>
      coefficientRgFirstStepSourceField (F := {e}) w p (fun _ => z) n α x) t := by
  by_cases hn : 2 ≤ n ∧ ∀ i, (α i).2 = JetMultiIndex.zero
  · let v := initialEndpoint_originalTuple (fun i => (α i).1) (fun i => -x i)
    let S := @Finset.image (Fin n) FieldOccurrence LinearOrder.toDecidableEq v Finset.univ
    have hS : S.Nonempty := by
      refine ⟨v ⟨0, by omega⟩, ?_⟩
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨0, by omega⟩, rfl⟩
    have hd := ((coefficientRgFirstStepSourcePart_singleEdgeDerivative_of_markedNorm
      w a c ρ hρ h S hS e).2 t ht).1
    simpa only [coefficientRgFirstStepSourceField, coefficientRgZeroJetRaw, ite_eq_left hn,
      coefficientRgTorusFirstStepOrderedBulkKernel,
      initialEndpoint_orderedSupport, v, S] using
      (hd.const_mul (initialEndpoint_orderingSign v)).mul_const
        (infraredFermiPhase p (fun i => (α i).1) x)
  · simp only [coefficientRgFirstStepSourceField, coefficientRgZeroJetRaw, ite_eq_right hn]
    exact differentiableAt_const 0

/-- The same anchored majorant controls the differentiated slot and the
source-dependent increment in an ordinary slot. The latter pays one
power of the source parameter, since the actual increment vanishes
at zero (Theorem 5.13 [`thm:bulk-first-step`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem coefficientRgFirstStepSourceField_singleEdgeDiscSlots_of_markedNorm
    [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a b c : {x : ℝ // 0 < x}) (ρ : NNReal) (hρ : 0 < ρ)
    (h : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    {η κ s : ℝ} (hη : 0 < η) (hmargin : b.val + η ≤ a.val)
    (hκ : 0 ≤ κ) (hs : 0 < s) (hb : κ * Real.sqrt s ≤ b.val)
    (p : Fin 2 → ℝ × ℝ) (e : CoefficientRgEdge) (n : ℕ) :
    let u := firstTreePlanarOccurrence (blackVertex e.1)
    ∃ P : (Fin n → Fin 4) → (Fin n → ℤ × ℤ) → ℝ,
      (∀ α x, 0 ≤ P α x) ∧
      (∀ α x t, t ∈ Metric.ball (0 : ℂ) ((ρ : ℝ) / 2) →
        let f (z : ℂ) := coefficientRgFirstStepSourceField (F := {e}) w p
          (fun _ => z) n (fun i => (α i, JetMultiIndex.zero)) x
        let W := sourceAnchoredAreaWeight κ s (-u.2) x
        W * ‖deriv f t‖ ≤ P α x ∧ W * ‖f t‖ ≤ P α x * ‖t‖) ∧
      (∑' α : Fin n → Fin 4, ∑' x : Fin n → ℤ × ℤ, ENNReal.ofReal (P α x)) ≤
        ENNReal.ofReal ((s ^ 2)⁻¹ / c.val ^ n) *
          (((2 : ℝ≥0∞) ^ n * (n.factorial : ℝ≥0∞)) *
            (ENNReal.ofReal (2 / (ρ : ℝ)) * firstBulkSourceMarkedNorm w a c ρ)) := by
  intro u
  obtain ⟨P, hP₀, hP, hmass⟩ :=
    coefficientRgFirstStepSourceField_singleEdgeAnchoredMass_of_markedNorm w a b c ρ hρ h
      hη hmargin hκ hs hb p e n
  refine ⟨P, hP₀, ?_, hmass⟩
  intro α x t ht f W
  refine ⟨hP _ _ _ ht, ?_⟩
  have hW : 0 ≤ W := by unfold W sourceAnchoredAreaWeight jetPositionWeight; positivity
  let g (z : ℂ) := (W : ℂ) * f z
  have hdiff (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) ((ρ : ℝ) / 2)) :
      HasDerivAt g ((W : ℂ) * deriv f z) z :=
    ((coefficientRgFirstStepSourceField_singleEdgeDifferentiable_of_markedNorm w a c ρ hρ h
      p e n (fun i => (α i, JetMultiIndex.zero)) x hz).hasDerivAt).const_mul _
  have hbound (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) ((ρ : ℝ) / 2)) :
      ‖deriv g z‖ ≤ P α x := by
    rw [(hdiff z hz).deriv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hW]
    exact hP _ _ _ hz
  have hρ' : 0 < (ρ : ℝ) := hρ
  have h0 : (0 : ℂ) ∈ Metric.ball 0 ((ρ : ℝ) / 2) := Metric.mem_ball_self (by positivity)
  have hf₀ : f 0 = 0 := by
    have hz : (fun _ => (0 : ℂ)) = (0 : CoefficientRgFiniteSource {e}) := by
      funext i
      rfl
    simp only [f, hz, coefficientRgFirstStepSourceField_zero, Pi.zero_apply]
  have hg₀ : g 0 = 0 := by simp only [g, hf₀, mul_zero]
  have hm := (convex_ball (0 : ℂ) ((ρ : ℝ) / 2)).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hdiff z hz).differentiableAt) hbound h0 ht
  simpa only [hg₀, sub_zero, g, norm_mul, Complex.norm_real, Real.norm_of_nonneg hW] using hm

end TiltedIsing.Impl.RG
