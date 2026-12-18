-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYOutgoingDisc
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYOrderedExterior
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYColorInvariant
import Mathlib.Tactic

/-! # Absolute disc mass of both normalized Y receiving fields -/

public section

namespace TiltedIsing.Impl.RG

open Packet3 Weak51 Weak51.FiniteWindow.TwoRun

variable {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} (T : Packet8NativeTrajectoryAt hb hx w d)

/-- The actual physical and native incoming kernels give both outgoing
untrimmed disc masses and the exterior identities at the next shell. -/
theorem p8YNormalizedOrderedField_succ_discMass_of_colorInvariant
    (j : ℕ) {κ ρ c₁ cΓ : ℝ}
    (H : SourceRGShellBounds T.native j κ c₁ cΓ (T.shells j)) (hρ : 0 < ρ)
    (hI : P8YColorInductionInvariantAt T j κ ρ) (l : SourceWord) (hl : 0 < l.length) :
    let B := (packet8NativeRunYPhysical T).toPrimitive
    let D := physicalKernelChart (movingNativeChart T.outer) false
    let P := D.input (B.state j).1 (B.state j).2
    let V := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    let s := infraredScale T.native.shell j
    let g := sourceRGPairing T.native T.shells j
    let ζ := T.prescription.normalization j
    let N : SourceWord → Raw := fun v n a x => T.signedLatticeReadout j n a x v.get
    P.FiniteAt κ ρ s → V.FiniteAt κ ρ s →
    ((c₁ / cΓ) / 2 * (P.normAt κ ρ s).toReal < 1) →
    ((c₁ / cΓ) / 2 * (V.normAt κ ρ s).toReal < 1) →
    ζ ≠ 0 →
    (Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1) →
    (Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5) →
    (∀ v, SourceRGRawExteriorField (B.sourcePrepared j v) ∧ SourceRGRawExteriorField (N v)) →
    ∀ A ∈ ({B.sourcePrepared j,N} : Set (SourceWord → Raw)),
      let K := sourceRGRawNormalize ζ (orderedField g A l)
      (Summable fun z : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ (infraredScale T.native.shell (j+1)) 0 z *
          ‖K z.1 z.2.1 z.2.2‖) ∧ SourceRGRawExteriorField K := by
  intro B D P V s g ζ N hP hV hPsmall hVsmall hζ hBranch hSelf hExt A hA K
  obtain ⟨_, ⟨G⟩⟩ := H.1
  have hU₀ : B.sourcePrepared j [] = P.value := by
    simp only [Item5PrimitivePrefix.sourcePrepared, KernelChart.sourceInput, P, D]
  have hN₀ : N [] = V.value := by
    funext n a x
    exact T.signedLatticeReadout_zero_order j n a x ([] : SourceWord).get
  rw [infraredScale_succ]
  rcases Set.mem_insert_iff.mp hA with rfl | hA
  · refine ⟨?_, orderedField_normalize_exteriorField_of_incoming g (B.sourcePrepared j)
      (fun v => (hExt v).1) l ζ⟩
    exact orderedField_halfDiscMass_of_incomingDiscMass G hρ P hP (B.sourcePrepared j) hU₀
      (fun v hv => by simpa only [List.ofFn_get] using (hI.2.1 hv v.get).1)
      l hl ζ hζ hPsmall hBranch hSelf
  · obtain rfl := Set.mem_singleton_iff.mp hA
    exact ⟨orderedField_halfDiscMass_of_incomingDiscMass G hρ V hV N hN₀
      (fun v hv => (hI.2.1 hv v.get).2) l hl ζ hζ hVsmall hBranch hSelf,
      orderedField_normalize_exteriorField_of_incoming g N (fun v => (hExt v).2) l ζ⟩

end TiltedIsing.Impl.RG
