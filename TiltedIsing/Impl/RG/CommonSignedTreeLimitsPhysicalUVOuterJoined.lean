-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalNativeEndpoint

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedEndpoint

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedSeed
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51
open scoped ENNReal

/-- The outer compensated input has joined mass controlled by the 
anchored input. The compensator has only quadratic and quartic sectors. -/
theorem physicalNativeUVOuterInput_joined_le_of_anchored
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    {s b : ℝ} {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData (DressedSourceParameter s b) C) (z : DressedSourceParameter s b)
    (O : AdaptedInfraredCutoffData) (a c : {x : ℝ // 0 < x})
    (hp : ∀ i j, i ≠ j →
      2 * (movingNativeScale O.shell.dStar).val < momentumTorusDistance (O.shell.p i) (O.shell.p j))
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q K L T 1 sites z) a c ≠ ⊤)
    (ε : ConditionalRGDegreeParameter) (κ : {x : ℝ // 0 < x}) (η ρ d Y : ℝ)
    (hs : O.shell.dStar.val ≤ 1) (hη : 0 < η)
    (hmargin : 2 * κ.val * Real.sqrt O.shell.dStar.val + η ≤ a.val)
    (hc : 4 / ε.val ≤ c.val) (hρ : 0 ≤ ρ) (hρε : ρ ≤ ε.val⁻¹) (hd : 0 ≤ d)
    (hy : ‖z.val‖ ≤ Y)
    (hbudget : anchoredKernelNorm (movingFirstStepSignedKernel Q K L T 1 sites z) a c ≤
      ENNReal.ofReal d) :
    let s₀ := O.shell.dStar.val
    let W := movingFirstStepPhysicalInteraction Q L T K z sites a c (movingNativeScale O.shell.dStar)
      O.shell.p hp hK
    let V := coefficientRgCompensatedInitialInteraction W.toJetKernel s₀ z.val
    wickJoinedNormAt V κ.val ρ s₀ ≤
      ENNReal.ofReal ((16 * (1 + 4 / η^2 + 24 / η^4) * (s₀^2)⁻¹) * d +
        (6 * ρ^2 + ρ^4) * Y) := by
  intro s₀ W V
  have hW := coefficientRgMovingEndpointBoundsAt_of_anchored W
    (movingFirstStepSignedKernel Q K L T 1 sites z) (fun _ _ _ => rfl)
    a c ε O.shell.dStar κ η ρ d hs hη hmargin hc hρ hρε hbudget
  have hY : 0 ≤ Y := (norm_nonneg _).trans hy
  have hparts : ‖z.val.1‖ ≤ Y ∧ ‖z.val.2.1‖ ≤ Y ∧ ‖z.val.2.2‖ ≤ Y := by
    simpa only [Prod.norm_def, max_le_iff] using hy
  let J := JetKernel.localize O.shell.p s₀ (coefficientRgCompensatingJet z.val)
  have hJ : J.normAt κ.val ρ s₀ ≤ ENNReal.ofReal ((6 * ρ^2 + ρ^4) * Y) := by
    apply JetKernel.localize_normAt_le_of_coefficients_le _ κ.val ρ s₀ O.shell.dStar.property _ Y hY
    · intro w
      fin_cases w <;> simpa [coefficientRgCompensatingJet] using hparts.1
    · intro w i
      fin_cases w <;> fin_cases i
      all_goals first
        | simpa [coefficientRgCompensatingJet] using hparts.2.1
        | simpa [coefficientRgCompensatingJet] using hparts.2.2
    · simpa [coefficientRgCompensatingJet] using hY
  have hJJoined := (wickJoinedNormAt_le_normAt_of_degree_le_four J κ.val ρ s₀
    O.shell.dStar.property.le (by
      intro n hn
      intro a x
      have h2 : n ≠ 2 := by omega
      have h4 : n ≠ 4 := by omega
      simp [J, JetKernel.localize, jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite,
        JetKernel.add, JetKernel.finSum, h2, h4])).trans hJ
  change wickJoinedNormAt (W.toJetKernel.add J) κ.val ρ s₀ ≤ _
  refine (wickJoinedNormAt_add_le _ _ _ _ _).trans ?_
  have hWJoined := (wickJoinedNormAt_toJetKernel_le_endpointNorm W ε O.shell.dStar κ ρ
    hρ hρε).trans hW.1
  apply (add_le_add hWJoined hJJoined).trans_eq
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]

end TiltedIsing.Impl.RG.Packet3
