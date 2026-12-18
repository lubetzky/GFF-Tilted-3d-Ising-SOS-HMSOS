-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryTreeMass
public import TiltedIsing.Impl.RG.CriticalFlowF54ClassStep
import TiltedIsing.Impl.RG.JetKernelPairingEquivalence
import TiltedIsing.Impl.RG.JetKernelSeries
import TiltedIsing.Impl.RG.JetKernelOneStepLowFunctions
import TiltedIsing.Impl.RG.ReferenceLatticeFlavorExchange
import Mathlib.Tactic

/-! # Identify sampled ordinary tree sums on the adapted physical carrier -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

/-- Exact Taylor subtraction preserves finiteness of the raw weighted
norm. Its subtracted polynomial is a finite-degree on-site kernel
(§5.4.1 [`sec:infrared-scales`]). -/
theorem sourceRGRemainder_finiteAt_of_finiteAt
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s : ℝ}
    (hs : 0 < s) (hK : K.FiniteAt κ ρ s) :
    (sourceRGRemainder s K).FiniteAt κ ρ s := by
  unfold sourceRGRemainder
  exact hK.add ((JetKernel.localize_finiteAt p κ ρ s _).smul (-1)) hs.le

/-- If the raw and sampled integrated kernels agree on the enclosing 
ball, the sampled trim represents the exact remainder of the raw kernel
on every adapted physical momentum array. In particular, the comparison
includes all boundary points of that region (§5.4.1 [`sec:infrared-scales`]). -/
theorem sourceRGAction_sampledTrim_eq_of_lowEquivalent
    (D : AdaptedInfraredCutoffData) (j : ℕ) {U V : JetKernel D.shell.p}
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hU : U.FiniteAt κ ρ (infraredScale D.shell j))
    (hV : V.FiniteAt κ ρ (infraredScale D.shell j))
    (he : U.LowEquivalent (jetEnlargedSamplingRadius D j) V)
    (htrim : let _ : JetSamplingKernel := jetF54SamplingKernel D
      (V.trim D.shell j).FiniteAt κ ρ (infraredScale D.shell j)) :
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    Quotient.mk (sourceRGActionSetoid D j) (V.trim D.shell j) =
      Quotient.mk (sourceRGActionSetoid D j) (sourceRGRemainder (infraredScale D.shell j) U) := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  let s := infraredScale D.shell j
  let R := jetEnlargedSamplingRadius D j
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  obtain ⟨hR, hchart⟩ := jetEnlargedSamplingRadius_valid_of_adaptedCutoff D j
  let W : RenormalizedQuasiparticleInteraction :=
    { lattice := ⟨fun _ _ _ => 0, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => by simp,
        fun _ _ _ => by simp⟩
      balanced := fun _ _ _ _ => rfl
      fermiPoint := D.shell.p
      radius := R
      radius_pos := hR
      separated := by
        intro a b hab
        fin_cases a <;> fin_cases b
        · exact (hab rfl).elim
        · exact jetEnlargedSamplingRadius_separated D j
        · rw [momentumTorusDistance_comm]
          exact jetEnlargedSamplingRadius_separated D j
        · exact (hab rfl).elim }
  have hlow : (V.trim D.shell j).LowEquivalent W.radius (sourceRGRemainder s U) :=
    criticalF54_sampled_trim_represents_raw_remainder D j W hκ hρ hs le_rfl he hU hV
  have hsym := hlow.symbolEquivalent_of_finiteAt W (by change R < Real.pi / 2; linarith)
    htrim (sourceRGRemainder_finiteAt_of_finiteAt hs hU) hκ.le hρ hs
  apply sourceRGAction_eq_of_symbolEquivalent D j R hsym
  intro q hq
  let z : ℂ := ⟨q.1, q.2⟩
  have hz : z ∈ jetAdaptedLowRegion D j := hq
  have hb := jetAdaptedLowRegion_subset_enlargedBall D j hz
  rwa [Metric.mem_closedBall, dist_zero_right, ← jetKernelOneStep_momentumNorm] at hb

/-- The signed sum of the actual trim gives the ordinary marked-step
inputs on the sampled matched history. Its finite norm also controls the
absolute rows of that same trim (Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem coefficientRgOrdinaryTreeMassInputs_of_sampledTrees
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    {κ ρ mass : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (j : ℕ)
    (J : JetKernelTreePositiveIndex (sourceRGIntegration D O.normalizedShells) Unit j →
      JetKernel D.shell.p) :
    let s := infraredScale D.shell j
    let R := @JetKernel.trim (jetF54SamplingKernel D) _
      (coefficientRgSampledIntegratedKernel D O.normalizedShells O.prescribedHistory
        O.initialInteraction j) D.shell j
    JetKernel.tsum J = R → (∑' t, (J t).normAt κ ρ s) ≤ ENNReal.ofReal mass →
    CoefficientRgOrdinaryTreeMassInputsAt O κ ρ j mass := by
  intro s R hsum hmass
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hR : R.FiniteAt κ ρ s := by
    rw [← hsum]
    exact ((JetKernel.tsum_normAt_le J κ ρ s).trans hmass).trans_lt ENNReal.ofReal_lt_top
  refine ⟨?_, J, congrArg (Quotient.mk (sourceRGActionSetoid D j)) hsum, hmass⟩
  change ∀ n a, Summable (fun x : RGAnchoredPositionTuple n => ‖R.value (n + 1) a x.val‖)
  intro n a
  cases n with
  | zero =>
    have hz (x : RGAnchoredPositionTuple 0) : R.value 1 a x.val = 0 :=
      R.support 1 a (by norm_num) x.val
    simp [hz]
  | succ n =>
    exact hR.pinned_summable hκ.le hρ hs n a

/-! ## Statement

The signed tree sum represents the trim of the actual sampled action
at the physical scale. Its norm bound gives the class mass and the
absolute rows required by the marked endpoint estimate. The earlier 
comparison transfers between sampled and literal representatives on the
adapted carrier.
-/

end TiltedIsing.Impl.RG
