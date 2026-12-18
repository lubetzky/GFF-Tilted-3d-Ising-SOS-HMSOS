-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GeneralFamilyMovingChartScale
public import TiltedIsing.Impl.RG.CoefficientRgUniformMatchedEndpoint
public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceKernel
import TiltedIsing.Impl.RG.BulkFirstStepSourceMarkedSupport
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointVerification
import TiltedIsing.Impl.RG.ReferenceLatticeFlavorExchange
import Mathlib.Tactic

/-! # The physical interaction at the common native scale

§5.4.1 [`sec:infrared-scales`]. The zero-source part of the joint marked budget bounds
the reflected, phased interaction with the same split certificate.
-/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Lozenge
open scoped ENNReal NNReal

/-- Convert the joint marked input bound to the endpoint and jet norms
of the physical interaction at the native scale. All coefficients and
the reflected phases are evaluated at the supplied moving chart. -/
theorem movingNativeEndpoint_of_markedNorm
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    {ι : Type} {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData ι C) (z : ι)
    (O : AdaptedInfraredCutoffData) (hs : O.shell.dStar.val ≤ 1)
    (a c : {x : ℝ // 0 < x}) (ε : ConditionalRGDegreeParameter)
    (hc : 4 / ε.val ≤ c.val) (B : ℝ)
    (hinput : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q K L T sites z)
      a c 0 ≤ ENNReal.ofReal B) :
    let A := movingNativeChart O
    let s := A.shell.dStar
    let κ : {x : ℝ // 0 < x} := ⟨a.val / 8, div_pos a.property (by norm_num)⟩
    let η := a.val / 2
    let budget := (16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s.val ^ 2)⁻¹) * B
    ∃ hp : ∀ i j, i ≠ j → 2 * s.val < momentumTorusDistance (A.shell.p i) (A.shell.p j),
    ∃ hK : anchoredKernelNorm (movingFirstStepSignedKernel Q K L T 1 sites z) a c ≠ ⊤,
      let W := movingFirstStepPhysicalInteraction Q L T K z sites a c s A.shell.p hp hK
      W.fermiPoint = A.shell.p ∧
      2 * κ.val * Real.sqrt s.val + η ≤ a.val ∧
      InitialEndpointMomentBudget W ε s κ budget ∧
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ ε.val⁻¹ → CoefficientRgMovingEndpointBoundsAt W ε s κ ρ budget := by
  intro A s κ η budget
  have hs₁ : s.val ≤ 1 := by
    change O.shell.dStar.val / 2 ≤ 1
    linarith
  obtain ⟨_, hη, hreserve⟩ :=
    initialEndpoint_spatialChoices a.val s.val a.property s.property hs₁
  have hraw : anchoredKernelNorm (movingFirstStepSignedKernel Q K L T 1 sites z) a c ≤
      ENNReal.ofReal B := by
    rwa [firstBulkSourceMarkedNorm_zero, show (fun S => movingFirstStepBulkKernel Q K L T sites z S 0) =
      movingFirstStepSignedKernel Q K L T 1 sites z from
      funext (movingFirstStepBulkKernel_zero_index Q K L T sites z)] at hinput
  have hp (i j : Fin 2) (hij : i ≠ j) :
      2 * s.val < momentumTorusDistance (A.shell.p i) (A.shell.p j) := by
    have h := A.shell.zero_separation
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change 2 * s.val < momentumTorusDistance (A.shell.p 0) (A.shell.p 1)
      exact (show 2 * s.val ≤ 8 * s.val by linarith [s.property]).trans_lt h
    · change 2 * s.val < momentumTorusDistance (A.shell.p 1) (A.shell.p 0)
      rw [momentumTorusDistance_comm]
      exact (show 2 * s.val ≤ 8 * s.val by linarith [s.property]).trans_lt h
    · exact (hij rfl).elim
  have hK := hraw.trans_lt ENNReal.ofReal_lt_top
  let W := movingFirstStepPhysicalInteraction Q L T K z sites a c s A.shell.p hp hK.ne
  have hb (ρ : ℝ) (hρ : 0 ≤ ρ) (hρε : ρ ≤ ε.val⁻¹) :
      CoefficientRgMovingEndpointBoundsAt W ε s κ ρ budget :=
    coefficientRgMovingEndpointBoundsAt_of_anchored W _ (fun _ _ _ => rfl)
      a c ε s κ η ρ B hs₁ hη hreserve hc hρ hρε hraw
  exact ⟨hp, hK.ne, rfl, hreserve,
    initialEndpoint_momentBudget W ε s κ budget hs₁ (hb 0 le_rfl (by positivity [ε.property.1])).1, hb⟩

end TiltedIsing.Impl.RG.Weak51

