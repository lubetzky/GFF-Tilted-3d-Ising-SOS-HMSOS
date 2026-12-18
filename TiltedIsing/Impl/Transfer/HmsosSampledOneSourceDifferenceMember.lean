-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDifferenceRun
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceInitialEnvelope
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDifferenceQuotient
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceExactRows
import Mathlib.Tactic

/-! # Exact signed derivative and row convergence on a sampled member -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false in
/-- On the matched member, the initial marked norm and the ordinary
endpoint budget imply the signed contracted derivative, summability
of every physical running row, and the centered derivative disc mass
for each singleton source. The separate
assumptions on the source exponent and degree weight express the
initial reserve and the shell degree reserve. They are chosen before
the source edge (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceDifferentiableRowsAndDiscMass_of_markedNorm_and_shellBounds
    [LinearOrder FieldOccurrence]
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow K : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (hflow : O.FlowIsCausal) (hnorm : O.HasCausalNormalization K)
    (hnormSmall : K * O.dBeta ^ 2 ≤ 1 / 32)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a b c : {x : ℝ // 0 < x}) (R : NNReal) (hR : 0 < R)
    (hmarked : firstBulkSourceMarkedNorm w a c R < ⊤)
    {κ ρ c₁ cΓ B η : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hB : 0 ≤ B)
    (hη : 0 < η) (hmargin : b.val + η ≤ a.val)
    (hscale : infraredScale D.shell 0 ≤ 1)
    (hspace : κ * Real.sqrt (infraredScale D.shell 0) ≤ b.val)
    (hinitial : 2 * ρ * Real.sqrt (infraredScale D.shell 0) < c.val)
    (hdegree : 20 * Real.sqrt cΓ ≤ ρ)
    (hsmall : (c₁ / cΓ) * (B * O.dBeta) < 1 / 2)
    (G : ∀ j, JetKernelTreeShellControl (sourceRGPairing D O.normalizedShells j) κ
      (infraredScale D.shell j) c₁ cΓ)
    (hV : ∀ j, (sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory
      O.initialInteraction j).normAt κ ρ (infraredScale D.shell j) ≤ ENNReal.ofReal (B * O.dBeta))
    (e : CoefficientRgEdge) :
    let δ₀ := coefficientRgFirstStepSourceField (F := {e}) w D.shell.p
    let v : CoefficientRgFiniteSource {e} := fun _ => 1
    (∀ j n α x, DifferentiableAt ℂ (fun t : ℂ => sourceRGSourceFieldDifference D
      O.normalizedShells O.prescribedHistory O.initialInteraction δ₀ j (t • v) n α x) 0) ∧
    (∀ j, CoefficientRgPhysicalSourceContractedDerivative D O.normalizedShells
      O.prescribedHistory O.initialInteraction δ₀ v j) ∧
    (∀ j n α, Summable (sourceRGRawOneSource (sourceRGSourceFieldDifference D O.normalizedShells
      O.prescribedHistory O.initialInteraction δ₀ j) v n α)) ∧
    ∀ j,
      let u := -(firstTreePlanarOccurrence (blackVertex e.1)).2
      let U := sourceRGRawOneSource (sourceRGSourceFieldDifference D O.normalizedShells
        O.prescribedHistory O.initialInteraction δ₀ j) v
      Summable (fun i : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell j) 0 i *
          ‖U i.1 i.2.1 (fun l => i.2.2 l + u)‖) := by
  intro δ₀ v
  have hd : 0 ≤ O.dBeta := by rw [O.dBeta_eq]; positivity [O.movingConstant_pos]
  have hτ : Real.sqrt cΓ / ρ ≤ 1 / 20 := by
    rw [div_le_iff₀ hρ]
    linarith
  have hsmall' : K * O.dBeta ^ 2 ≤ 1 / 2 := hnormSmall.trans (by norm_num)
  have hζ (j : ℕ) : O.prescribedHistory.normalization j ≠ 0 ∧
      ‖(O.prescribedHistory.normalization j)⁻¹‖ ≤ 2 := by
    have h := O.sourceNormalization_inv_norm_le_of_causal hflow hnorm hsmall' j
    exact ⟨O.prescribedNormalization_ne_zero_of_causal hflow hnorm hsmall' j, by linarith⟩
  have ha (j : ℕ) : Real.sqrt (‖(O.prescribedHistory.normalization j)⁻¹‖ / 2) ≤ 3 / 4 := by
    have h := O.sourceNormalization_inv_norm_le_of_causal hflow hnorm hsmall' j
    rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    linarith
  have hbase : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
    have h : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow,
        inv_eq_one_div, div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
      linarith [Real.le_sqrt_of_sq_le (show (4 / 3 : ℝ) ^ 2 ≤ 2 by norm_num)]
    simp only [norm_one, mul_one]
    linarith
  let u := -(firstTreePlanarOccurrence (blackVertex e.1)).2
  have hE := hmsosSampledSourcePhysicalInitialEnvelope_of_markedNorm w a b c R hR hmarked
    hη hmargin hκ (G 0).scale_pos hscale hspace hρ.le hinitial D.shell.p e
  have hinit n α x := coefficientRgPhysicalSource_differentiable_zeroScale_of_markedNorm D
    O.normalizedShells O.prescribedHistory O.initialInteraction w a c R hR hmarked v n α x
  let δ (j : ℕ) (t : ℂ) := sourceRGSourceFieldDifference D O.normalizedShells
    O.prescribedHistory O.initialInteraction δ₀ j (t • v)
  have hE₀ : ∃ r > 0, HmsosSampledSourceValueEnvelope (δ 0) r
      (hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell 0) u) := by
    refine ⟨(R : ℝ) / 2, half_pos (show 0 < (R : ℝ) from hR), ?_⟩
    have hv (t : ℂ) : t • v = fun _ => t := by
      funext i
      simp [v]
    simpa only [δ, sourceRGSourceFieldDifference, hv] using hE
  have hzero : δ₀ 0 = fun _ _ _ => 0 := coefficientRgFirstStepSourceField_zero w D.shell.p {e}
  obtain ⟨hErun, hder, hrows⟩ :=
    hmsosSampledSourceRecursion_of_shellControls D O.normalizedShells O.prescribedHistory
      O.initialInteraction δ₀ v hzero hκ hρ u hζ G
      (fun _ => B * O.dBeta) (fun _ => mul_nonneg hB hd) hV (fun _ => hsmall)
      hbase (fun j => by linarith [ha j]) (fun j => by linarith [ha j]) hinit hE₀
  refine ⟨fun j => (hErun j).1, hder, hrows, fun j => ?_⟩
  obtain ⟨r, hr, hE'⟩ := (hErun j).2
  let δc (t : ℂ) := sourceRGRawRecenter u (δ j t)
  let m := hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell j) 0
  have hm (i : HmsosSampledSourceCoefficient) : 0 ≤ m i := by
    unfold m hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity [(G j).scale_pos]
  have hc : δc 0 = fun _ _ _ => 0 := by
    funext n α x
    simp only [δc, sourceRGRawRecenter, δ, zero_smul,
      sourceRGSourceFieldDifference_zero D O.normalizedShells O.prescribedHistory
        O.initialInteraction δ₀ hzero j]
  exact hmsosSampledSource_derivative_summable_of_valueEnvelope δc hr m hm hc
    (HmsosSampledSourceValueEnvelope.recenter hE')

set_option backward.isDefEq.respectTransparency false in
/-- On the matched member, the initial marked norm and the ordinary
endpoint budget imply the signed contracted derivative, summability
of every physical running row, and the centered derivative disc mass
for each singleton source. The separate
assumptions on the source exponent and degree weight express the
initial reserve and the shell degree reserve. They are chosen before
the source edge (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceDerivedRowsAndDiscMass_of_markedNorm_and_shellBounds
    [LinearOrder FieldOccurrence]
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow K : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (hflow : O.FlowIsCausal) (hnorm : O.HasCausalNormalization K)
    (hnormSmall : K * O.dBeta ^ 2 ≤ 1 / 32)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a b c : {x : ℝ // 0 < x}) (R : NNReal) (hR : 0 < R)
    (hmarked : firstBulkSourceMarkedNorm w a c R < ⊤)
    {κ ρ c₁ cΓ B η : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hB : 0 ≤ B)
    (hη : 0 < η) (hmargin : b.val + η ≤ a.val)
    (hscale : infraredScale D.shell 0 ≤ 1)
    (hspace : κ * Real.sqrt (infraredScale D.shell 0) ≤ b.val)
    (hinitial : 2 * ρ * Real.sqrt (infraredScale D.shell 0) < c.val)
    (hdegree : 20 * Real.sqrt cΓ ≤ ρ)
    (hsmall : (c₁ / cΓ) * (B * O.dBeta) < 1 / 2)
    (G : ∀ j, JetKernelTreeShellControl (sourceRGPairing D O.normalizedShells j) κ
      (infraredScale D.shell j) c₁ cΓ)
    (hV : ∀ j, (sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory
      O.initialInteraction j).normAt κ ρ (infraredScale D.shell j) ≤ ENNReal.ofReal (B * O.dBeta))
    (e : CoefficientRgEdge) :
    let δ₀ := coefficientRgFirstStepSourceField (F := {e}) w D.shell.p
    let v : CoefficientRgFiniteSource {e} := fun _ => 1
    (∀ j, CoefficientRgPhysicalSourceContractedDerivative D O.normalizedShells
      O.prescribedHistory O.initialInteraction δ₀ v j) ∧
    (∀ j n α, Summable (sourceRGRawOneSource (sourceRGSourceFieldDifference D O.normalizedShells
      O.prescribedHistory O.initialInteraction δ₀ j) v n α)) ∧
    ∀ j,
      let u := -(firstTreePlanarOccurrence (blackVertex e.1)).2
      let U := sourceRGRawOneSource (sourceRGSourceFieldDifference D O.normalizedShells
        O.prescribedHistory O.initialInteraction δ₀ j) v
      Summable (fun i : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell j) 0 i *
          ‖U i.1 i.2.1 (fun l => i.2.2 l + u)‖) := by
  intro δ₀ v
  exact (hmsosSampledOneSourceDifferentiableRowsAndDiscMass_of_markedNorm_and_shellBounds
    O hflow hnorm hnormSmall w a b c R hR hmarked hκ hρ hB hη hmargin hscale hspace hinitial
    hdegree hsmall G hV e).2

set_option backward.isDefEq.respectTransparency false in
/-- The derivative and row projection of the same-member disc result. -/
theorem hmsosSampledOneSourceDerivedRows_of_markedNorm_and_shellBounds
    [LinearOrder FieldOccurrence]
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow K : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (hflow : O.FlowIsCausal) (hnorm : O.HasCausalNormalization K)
    (hnormSmall : K * O.dBeta ^ 2 ≤ 1 / 32)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a b c : {x : ℝ // 0 < x}) (R : NNReal) (hR : 0 < R)
    (hmarked : firstBulkSourceMarkedNorm w a c R < ⊤)
    {κ ρ c₁ cΓ B η : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hB : 0 ≤ B)
    (hη : 0 < η) (hmargin : b.val + η ≤ a.val)
    (hscale : infraredScale D.shell 0 ≤ 1)
    (hspace : κ * Real.sqrt (infraredScale D.shell 0) ≤ b.val)
    (hinitial : 2 * ρ * Real.sqrt (infraredScale D.shell 0) < c.val)
    (hdegree : 20 * Real.sqrt cΓ ≤ ρ)
    (hsmall : (c₁ / cΓ) * (B * O.dBeta) < 1 / 2)
    (G : ∀ j, JetKernelTreeShellControl (sourceRGPairing D O.normalizedShells j) κ
      (infraredScale D.shell j) c₁ cΓ)
    (hV : ∀ j, (sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory
      O.initialInteraction j).normAt κ ρ (infraredScale D.shell j) ≤ ENNReal.ofReal (B * O.dBeta))
    (e : CoefficientRgEdge) :
    let δ₀ := coefficientRgFirstStepSourceField (F := {e}) w D.shell.p
    let v : CoefficientRgFiniteSource {e} := fun _ => 1
    (∀ j, CoefficientRgPhysicalSourceContractedDerivative D O.normalizedShells
      O.prescribedHistory O.initialInteraction δ₀ v j) ∧
    ∀ j n α, Summable (sourceRGRawOneSource (sourceRGSourceFieldDifference D O.normalizedShells
      O.prescribedHistory O.initialInteraction δ₀ j) v n α) := by
  intro δ₀ v
  have h := hmsosSampledOneSourceDerivedRowsAndDiscMass_of_markedNorm_and_shellBounds
    O hflow hnorm hnormSmall w a b c R hR hmarked hκ hρ hB hη hmargin hscale hspace
    hinitial hdegree hsmall G hV e
  exact ⟨h.1, h.2.1⟩

end TiltedIsing.Impl.RG
