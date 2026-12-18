-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYColorPrefix
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYColorSlots
import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYOutgoingTests

/-! # Assemble the successor from the signed outgoing field tests -/

public section

namespace TiltedIsing.Impl.RG

open Classical MeasureTheory Packet3 Weak51 Weak51.FiniteWindow.TwoRun

variable {F : Family} {β x y d : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} (T : Packet8NativeTrajectoryAt hb hx w d)

/-- The outgoing tested field and its weighted rows recover both the
physical prefix and the signed vacuum slot replacement on the same
receiving trajectory. -/
theorem p8YColorInductionSuccessorAt_of_outgoing_fieldTests
    (hT : T.IsMatched) (j : ℕ) {κ ρ c₁ cΓ : ℝ}
    (H : SourceRGShellBounds T.native (j+1) κ c₁ cΓ (T.shells (j+1)))
    (hs : infraredScale T.native.shell (j+1) ≤ 1) (hρ : 0 < ρ) :
    let B := (packet8NativeRunYPhysical T).toPrimitive
    let D := physicalKernelChart (movingNativeChart T.outer) false
    let K := D.input (B.state (j+1)).1 (B.state (j+1)).2
    let V := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated (j+1)
    let s := infraredScale T.native.shell (j+1)
    let mass (K : Raw) := Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖K z.1 z.2.1 z.2.2‖
    (sourceRGActionSetoid T.native (j+1)).r K V →
    K.FiniteAt κ ρ s → V.FiniteAt κ ρ s →
    (∀ E n α x, AnalyticAt ℂ (fun A => T.runningSourceInput (j+1) E A n α x) 0) →
    (∀ E : Finset CoefficientRgEdge, AnalyticAt ℂ (T.shellSource (E := E) (j+1)) 0) →
    (P8YColorInductionInvariantAt T j κ ρ →
      ∀ {m : ℕ}, 0 < m → ∀ e : Fin m → CoefficientRgEdge,
      let U := B.sourcePrepared (j+1) (List.ofFn e)
      let W : Raw := fun n α x => T.signedLatticeReadout (j+1) n α x e
      mass U ∧ mass W ∧ SourceRGRawExteriorField U ∧ SourceRGRawExteriorField W) →
    (P8YColorInductionInvariantAt T j κ ρ →
      ∀ {m : ℕ}, 0 < m → ∀ (e : Fin m → CoefficientRgEdge)
        {n : ℕ}, 2 ≤ n → Even n → ∀ (φ : JetLowFamily Real.pi n),
      (∀ t a, ∀ᵐ q ∂(φ t a).spectralMeasure, q ∈ jetAdaptedLowRegion T.native (j+1)) →
      (∑ α, ∑' x, B.sourcePrepared (j+1) (List.ofFn e) n α x * ∏ t, φ.jetValue t (α t) (x t)) =
        ∑ α, ∑' x, T.signedLatticeReadout (j+1) n α x e * ∏ t, φ.jetValue t (α t) (x t)) →
    P8YColorInductionSuccessorAt T j κ ρ := by
  intro B D K V s mass hAction hK hV hInput hShell hMass hTests hI
  obtain ⟨_, ⟨G⟩⟩ := H.1
  have hColor : P8YColorAdaptedPairingAt T (j+1) :=
    p8YColorAdaptedPairingAt_of_unmasked T (j+1)
      (fun {m} hm e {n} hn he φ hφ => hTests hI (m := m) hm e (n := n) hn he φ hφ)
  have hPrefix : P8YPrefix T (j+1) :=
    p8YPrefix_of_colorPairing_and_discMass T hT (j+1) G.kappa_nonneg hρ hColor
      hAction hInput hShell (fun hm _ e => hMass hI hm e)
  have hNext : P8YColorInductionInvariantAt T (j+1) κ ρ :=
    ⟨hPrefix, fun hm e => ⟨(hMass hI hm e).1, (hMass hI hm e).2.1⟩, hColor⟩
  exact ⟨hNext, p8YSlotReplacementAt_of_colorInvariant T (j+1) H hs hρ hNext hK hV⟩

end TiltedIsing.Impl.RG
