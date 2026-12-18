-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalShell
public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceKernel
public import TiltedIsing.Impl.RG.CoefficientRgMatchedCompensation
public import TiltedIsing.Impl.RG.CoefficientRgSourceFirstStepTie
public import TiltedIsing.Impl.RG.MovingFirstIntegrationPhysical
import Mathlib.Tactic

/-! # The initial physical source kernel on the observed chart

The interaction uses the actual signed first-step coefficients,
including the reflected ordered lift and the moving compensating jet.
The compensating constant is measured in the original outer units.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51

/-- The physical initial kernel at a finite source evaluation. Both
the ordinary part and the source part use the identical split certificate. -/
@[expose] noncomputable def physicalMovingInitial
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    {s b : ℝ} {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData (DressedSourceParameter s b) C) (z : DressedSourceParameter s b)
    (O : AdaptedInfraredCutoffData) (a c : {x : ℝ // 0 < x})
    (hp : ∀ i j, i ≠ j →
      2 * (movingNativeScale O.shell.dStar).val < momentumTorusDistance (O.shell.p i) (O.shell.p j))
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q K L T 1 sites z) a c ≠ ⊤)
    {S : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource S) :
    SourceRGRawKernel :=
  let V := movingFirstStepPhysicalInteraction Q L T K z sites a c
    (movingNativeScale O.shell.dStar) O.shell.p hp hK
  sourceRGRawAdd (coefficientRgCompensatedInitialInteraction V.toJetKernel O.shell.dStar.val z.val).value
    (coefficientRgFirstStepSourceField (movingFirstStepBulkKernel Q K L T sites z) O.shell.p X)

/-- The zero-source input is the reflected signed interaction plus the
physical compensating jet at the outer scale. -/
theorem physicalMovingInitial_zero
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    {s b : ℝ} {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData (DressedSourceParameter s b) C) (z : DressedSourceParameter s b)
    (O : AdaptedInfraredCutoffData) (a c : {x : ℝ // 0 < x})
    (hp : ∀ i j, i ≠ j →
      2 * (movingNativeScale O.shell.dStar).val < momentumTorusDistance (O.shell.p i) (O.shell.p j))
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q K L T 1 sites z) a c ≠ ⊤)
    (S : Finset CoefficientRgEdge) :
    let V := movingFirstStepPhysicalInteraction Q L T K z sites a c
      (movingNativeScale O.shell.dStar) O.shell.p hp hK
    physicalMovingInitial Q L T sites K z O a c hp hK (S := S) 0 =
      (coefficientRgCompensatedInitialInteraction V.toJetKernel O.shell.dStar.val z.val).value := by
  intro V
  rw [physicalMovingInitial, coefficientRgFirstStepSourceField_zero]
  funext n α x
  exact add_zero _

end TiltedIsing.Impl.RG.Packet3

