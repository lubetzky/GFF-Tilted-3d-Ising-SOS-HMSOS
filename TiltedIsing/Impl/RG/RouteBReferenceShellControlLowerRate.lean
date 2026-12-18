-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceAdmissibleTable
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchTuple

/-! # Reference shell controls at a smaller rate -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51.FiniteWindow.TwoRun

/-- A reference shell depends on its ratio history only at the current index. -/
theorem routeB_referenceShell_eq_of_ratio_at
    (A : AdaptedInfraredCutoffData) (f g : ℕ → ℂ) (j : ℕ) (h : f j = g j) :
    criticalComplexShells A f true j = criticalComplexShells A g true j := by
  funext w q
  rw [criticalComplexShells_reference_eq, criticalComplexShells_reference_eq, h]

/-- Transport a reference shell bound to any smaller nonnegative rate. -/
theorem routeB_referencePairControl_of_nativeShellBounds_lowerRate
    (A : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    {κ η c₁ cΓ : ℝ} (hκ : 0 ≤ κ) (hκη : κ ≤ η) :
    let G := physicalNativeShellChart A
    SourceRGShellBounds G j η c₁ cΓ
      (criticalComplexShells G (nativeStepRatio G g) true j) →
    Nonempty (JetKernelTreeShellControl
      ((physicalKernelChart A true).pair (routeBReferenceCovarianceHistory G g j))
      κ (infraredScale G.shell j) c₁ cΓ) := by
  intro G h
  obtain ⟨S⟩ := routeB_referencePairControl_of_nativeShellBounds A g j h
  exact ⟨S.lowerRate hκ hκη⟩

end TiltedIsing.Impl.RG.Packet3
