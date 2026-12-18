-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedCurvaturePreselection
public import TiltedIsing.Impl.RG.RouteBProjectedBandReadUnitAdmission
import TiltedIsing.Impl.RG.RouteBPhysicalHistoryPricesOn
import TiltedIsing.Impl.RG.RouteBReferenceShortLagDensity
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CovarianceLinear
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import TiltedIsing.Impl.RG.CriticalFlowComplexHistory
import TiltedIsing.Impl.RG.JetKernelOneStepWickRunningIntegration
import TiltedIsing.Impl.Reference.W4OrdinarySeedCap
import all TiltedIsing.Impl.RG.HeightCovarianceStoppedOn

/-! # Physical and linear shell controls at the finite-unit prices -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Packet3 FiniteWindow.TwoRun Filter
open TiltedIsing.Impl.Reference.Packet7R1

/-- The named preselection prices pay the physical old-unit shell and the
linear replacement on the same stopped chart. The factor of two in the
linear prices is reserved for the incoming field divisor. -/
theorem packet8RouteBProjected_unitShellsOn_of_curvatureCap
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (C : JetFlowConstants) (hCaps : Packet8SelectedCausalFlowCapsAlong P.hRun.selection)
    {B M K cPlanar Cp : ℝ}
    (hFlow : P188.Along P.hRun.selection (fun _ T =>
      T.IsMatched ∧ Packet8SelectedCausalFlowCaps T C B M K cPlanar Cp))
    (hCurvature : P.hRun.selection.s.val ≤ (packet8RouteBCurvatureScaleCap P.hRun.support).val) :
    let sp := P.hRun.support
    let p := packet8RouteBItem5PricesAt sp (packet8RouteBEndpointRate sp)
      ⟨C.κ, C.κ_pos⟩ ⟨C.c₁, C.c₁_pos⟩ ⟨C.cΓ, C.cΓ_pos⟩
    Packet8AtomicEventuallyOn P fun A _ =>
      let T := A.trajectory
      let X := packet8NativeRunYPhysical T
      T.IsMatched ∧ ∀ j,
        (physicalKernelChart (movingNativeChart T.outer) false).item5ShellControl
          j (X.oldPair j) p.2.2.val p.1.val p.2.1.val 1 ∧
        SourceRGShellBounds T.native j p.2.2.val (p.1.val / 2) (p.2.1.val / 2)
          (criticalComplexShells T.native (fun t => (T.normalization.z t : ℂ)) true j) := by
  intro sp p
  let H := routeB_curvatureShells_on_compactNativeCharts sp.val sp.property
  let a := H.choose
  let scale := H.choose_spec.choose
  let rate := H.choose_spec.choose_spec.choose
  let line := H.choose_spec.choose_spec.choose_spec.choose
  let gram := H.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let curvature := H.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  obtain ⟨ha, _, _, _, _, _, hCharts⟩ :=
    H.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hScale : P.hRun.selection.s.val ≤ scale := hCurvature
  have hRate : p.2.2.val ≤ rate := (min_le_right _ _).trans (min_le_left _ _)
  have hCausalRate : p.2.2.val ≤ C.κ := by
    have hh : p.2.2.val ≤ C.κ / 96 := min_le_left _ _
    linarith only [hh, C.κ_pos]
  have hLineHalf : line ≤ p.1.val / 2 := by
    change line ≤ 2 * max C.c₁ line / 2
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact le_max_right _ _
  have hGramHalf : gram ≤ p.2.1.val / 2 := by
    change gram ≤ 2 * max C.cΓ (max gram curvature) / 2
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hLine : 2 * C.c₁ ≤ p.1.val :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two
  have hGram : 2 * C.cΓ ≤ p.2.1.val :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two
  obtain ⟨βf, hf⟩ := along_stopped P.hRun hFlow
  have hCold := packet8RouteBPhysical_historyPricesOn_of_causalCaps P hCaps
    (Real.sqrt_pos.mpr ha) one_pos
  filter_upwards [hCold, routeBSelected_outer_mem_compact_on_stoppedTrace P, eventually_ge_atTop βf]
    with β₀ hHist hChart hβf
  intro hbase β hβ hb x y hx T X
  obtain ⟨hT, hFlowAt⟩ := hf β₀ hβf β hβ hb x y hx
  obtain ⟨i, hi⟩ := hChart hbase β hβ hb x y hx
  have hD : T.native = physicalNativeShellChart (movingNativeChart (P.hRun.selection.P.O i.1 i.2)) :=
    congrArg physicalNativeShellChart hi
  refine ⟨hT, fun j => ⟨?_, ?_⟩⟩
  · let D := physicalKernelChart (movingNativeChart T.outer) false
    let z := (X.history j).2
    have hz : (X.history j).2 = (T.normalization.z j : ℂ) := T.nativeState_ratio_eq hT j
    have hTri := norm_sub_norm_le (1 : ℂ) (-(T.normalization.z j : ℂ))
    rw [norm_one, norm_neg, Complex.norm_real, Real.norm_eq_abs, sub_neg_eq_add] at hTri
    have hLower : (1 / 2 : ℝ) ≤ ‖1 + (T.normalization.z j : ℂ)‖ := by
      linarith only [hTri, hFlowAt.2.2.1 j]
    have hInv : ‖(1 + z)⁻¹‖ ≤ 2 := by
      rw [show z = _ from hz, norm_inv, inv_eq_one_div,
        div_le_iff₀ (lt_of_lt_of_le (by norm_num) hLower)]
      linarith only [hLower]
    have hDiv : 1 + z ≠ 0 := packet8NativeRunYPhysical_nonzeroIncomingDivisors_of_isMatched T hT j
    obtain ⟨G⟩ := (sourceRGShellBounds_kappa_mono (hFlowAt.2.2.2.1 j).2.2
      p.2.2.property.le hCausalRate).1.2
    have hPair : X.toPrimitive.paired j = sourceRGShellPairing T.native (T.shells j) :=
      (p8YPhysical_state_of_isMatched T hT j).2
    have hNew : Nonempty (JetKernelTreeShellControl (X.toPrimitive.paired j)
        p.2.2.val (infraredScale D.shell j) C.c₁ C.cΓ) := by
      rw [hPair]
      exact ⟨G⟩
    obtain ⟨G'⟩ := hNew
    have hOld : rescalePairing (X.toPrimitive.paired j) (1 + z)⁻¹ = X.oldPair j :=
      item4_rescalePairing_cancel (X.oldPair j) (1 + z) hDiv
    have hh := (rescalePairing_shellControl G' (1 + z)⁻¹ 2 (by norm_num) hInv).monoConst hLine hGram
    rw [hOld] at hh
    exact ⟨hh⟩
  · let z := fun k => (T.normalization.z k : ℂ)
    have hNorm : ‖z j‖ ≤ a := by
      have hHistory : ‖(X.history j).2‖ ≤ 1 * (Real.sqrt a)^2 :=
        (hHist hbase β hβ hb x y hx j).2.1
      rw [show (X.history j).2 = z j from T.nativeState_ratio_eq hT j,
        one_mul, Real.sq_sqrt ha.le] at hHistory
      exact hHistory
    have hBase := (hCharts P.hRun.selection.P hScale i.1 i.2).1 j (z j) hNorm
    rw [← hD] at hBase
    obtain ⟨⟨hSupport, ⟨G⟩⟩, hSmooth⟩ := sourceRGShellBounds_kappa_mono
      hBase p.2.2.property.le hRate
    have hRef : criticalComplexShells T.native z true j =
        criticalComplexShells T.native (fun _ => z j) true j := by
      funext w q
      simp only [criticalComplexShells, jetWickAdaptedRunningMultiplier, ite_true]
    change SourceRGShellBounds T.native j p.2.2.val (p.1.val / 2) (p.2.1.val / 2)
      (criticalComplexShells T.native z true j)
    rw [hRef]
    exact ⟨⟨hSupport, ⟨G.monoConst hLineHalf hGramHalf⟩⟩, hSmooth⟩

end TiltedIsing.Impl.RG.Weak51
