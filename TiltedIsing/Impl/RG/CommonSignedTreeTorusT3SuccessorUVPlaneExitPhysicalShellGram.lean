-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorRunningShells
import Mathlib.Tactic

/-! # The merger row bounds `G'` of the plane exit, uniformly in the temperature and the parameter

At depth `0` the history of the native recursion has all ratios equal to `0`, so the running shell
controls apply without any smallness hypothesis. The constants `Ci`, `Cg`, `Cp` and the caps on the
scale and on the spatial exponent depend on the geometric support only; the bound holds for every
temperature, every dressed parameter `y`, every initial interaction `V` and every member
of that support at a scale below the cap.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Weak51

/-- The first infrared scale of the native chart is half the outer scale. -/
theorem uvPlaneExit_infraredScale_zero (O : AdaptedInfraredCutoffData) :
    infraredScale (physicalNativeShellChart (movingNativeChart O)).shell 0 =
      O.shell.dStar.val / 2 := by
  simp [infraredScale, physicalNativeShellChart, movingNativeChart, movingNativeScale]

/-- On a member, the first infrared scale of the native chart is half the member scale. -/
theorem uvPlaneExit_infraredScale_zero_member
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights) (y : DressedSourceParameter s.val b) :
    infraredScale (physicalNativeShellChart (movingNativeChart (P.O i y))).shell 0 = s.val / 2 := by
  rw [uvPlaneExit_infraredScale_zero]
  have h := (P.chart i y).1
  rw [h]
  rfl

/-- **`G'` of the plane exit, from the running shell controls at the same constants.** If
`cap, η, κCap, c₁, cΓ, cP` satisfy the conclusion of `runningShellControls_of_history_on_member`
(for the support of the member), then for every member at a scale `s ≤ cap`, every weight, every
dressed parameter, every initial interaction `V` and every `κ ∈ [0, κCap]` the rescaled pairing of
the initial shell has merger row bounds at `(κ, s/2, c₁, cΓ, cP)`. The history has all ratios `0`
at depth `0`, so the smallness `η` is not needed (only `0 ≤ η`). -/
theorem uvPlaneExit_sourceMergerRowBounds_of_controls {support cap η κCap c₁ cΓ cP : ℝ}
    (hη : 0 ≤ η)
    (hCtrl : ∀ {W : CoefficientRgCompactLiquidWeightSet} {s : {x : ℝ // 0 < x}} {b : ℝ}
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
    ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
      let A := movingNativeChart (P.O i y)
      let D := physicalNativeShellChart A
      let C := physicalKernelChart A false
      ∀ (V : JetKernel A.shell.p) (j : ℕ) (κ : ℝ), 0 ≤ κ → κ ≤ κCap →
      let u := (PhysicalT2BulkHistory.state A V j).1
      let t := infraredScale D.shell j
      (∀ a, ‖(u a).2‖ ≤ η) →
      SourceRGShellBounds D j κ c₁ cΓ (PhysicalT2BulkHistory.shells A V j) ∧
        Nonempty (SourceMergerRowBounds (sourceRGRescaledPairing (C.pair u) t) κ t c₁ cΓ cP))
    {W : CoefficientRgCompactLiquidWeightSet} {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (hs : s.val ≤ cap)
    (i : W.weights) (y : DressedSourceParameter s.val b)
    (V : JetKernel (movingNativeChart (P.O i y)).shell.p) (κ : ℝ) (hκ : 0 ≤ κ) (hκle : κ ≤ κCap) :
    let A := movingNativeChart (P.O i y)
    let D := physicalNativeShellChart A
    let C := physicalKernelChart A false
    let u := (PhysicalT2BulkHistory.state A V 0).1
    Nonempty (SourceMergerRowBounds (sourceRGRescaledPairing (C.pair u)
      (infraredScale D.shell 0)) κ (infraredScale D.shell 0) c₁ cΓ cP) := by
  intro A D C u
  have h := hCtrl P hs i y V 0 κ hκ hκle (fun a => by
    simp [PhysicalT2BulkHistory.state, KernelChart.referenceGenerated, hη])
  exact h.2

/-- **`G'` of the plane exit.** There exist `cap, κCap, Ci, Cg, Cp > 0`, depending only on
`support`, such that for every member of this support at a scale `s ≤ cap`, every member
weight `i`, every dressed parameter `y`, every initial interaction `V` and every `κ ∈ [0, κCap]`,
the rescaled pairing of the initial shell has merger row bounds at `(κ, s/2, Ci, Cg, Cp)`. -/
theorem uvPlaneExit_sourceMergerRowBounds_of_support (support : ℝ) (hsupport : 0 < support) :
    ∃ cap κCap Ci Cg Cp : ℝ, 0 < cap ∧ 0 < κCap ∧ 0 < Ci ∧ 0 < Cg ∧ 0 < Cp ∧
    ∀ {W : CoefficientRgCompactLiquidWeightSet} {s : {x : ℝ // 0 < x}} {b : ℝ}
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
    ∀ (i : W.weights) (y : DressedSourceParameter s.val b)
      (V : JetKernel (movingNativeChart (P.O i y)).shell.p) (κ : ℝ), 0 ≤ κ → κ ≤ κCap →
      let A := movingNativeChart (P.O i y)
      let D := physicalNativeShellChart A
      let C := physicalKernelChart A false
      let u := (PhysicalT2BulkHistory.state A V 0).1
      Nonempty (SourceMergerRowBounds (sourceRGRescaledPairing (C.pair u)
        (infraredScale D.shell 0)) κ (infraredScale D.shell 0) Ci Cg Cp) := by
  obtain ⟨cap, η, κCap, c₁, cΓ, cP, hcap, hη, hκCap, hc₁, hcΓ, hcP, hCtrl⟩ :=
    PhysicalT3Successor.runningShellControls_of_history_on_member support hsupport
  refine ⟨cap, κCap, c₁, cΓ, cP, hcap, hκCap, hc₁, hcΓ, hcP, ?_⟩
  intro W s b P hs i y V κ hκ hκle
  exact uvPlaneExit_sourceMergerRowBounds_of_controls hη.le hCtrl P hs i y V κ hκ hκle

end TiltedIsing.Impl.RG.Packet3
