-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYNativeOrderedRecurrence
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYOrderedFieldTests
import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYSourceRecurrence

/-! # Adapted receiving tests for the physical Y multi-source field -/

public section

namespace TiltedIsing.Impl.RG

open Classical MeasureTheory Packet3 Weak51 Weak51.FiniteWindow.TwoRun

variable {F : Family} {β x y d : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} (T : Packet8NativeTrajectoryAt hb hx w d)

/-- Multi-source physical Y keeps the full normalized field. With absolute
root mass and the native signed recurrence, the incoming colour pairing
therefore transports every unmasked adapted receiving test. -/
theorem p8YPrepared_multi_tested_succ_of_colorInvariant_and_rootMass
    (hT : T.IsMatched) (j : ℕ) {κ ρ c₁ cΓ : ℝ}
    (H : SourceRGShellBounds T.native j κ c₁ cΓ (T.shells j))
    (hs : infraredScale T.native.shell j ≤ 1) (hρ : 0 < ρ)
    (hI : P8YColorInductionInvariantAt T j κ ρ)
    (hK : let B := (packet8NativeRunYPhysical T).toPrimitive
      let D := physicalKernelChart (movingNativeChart T.outer) false
      (D.input (B.state j).1 (B.state j).2).FiniteAt κ ρ (infraredScale T.native.shell j))
    (hV : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
      κ ρ (infraredScale T.native.shell j))
    {m n : ℕ} (e : Fin (m+2) → CoefficientRgEdge) (hn : 2 ≤ n) (he : Even n)
    (φ : JetLowFamily Real.pi n)
    (hφ : ∀ t a, ∀ᵐ q ∂(φ t a).spectralMeasure, q ∈ jetAdaptedLowRegion T.native (j+1)) :
    let B := (packet8NativeRunYPhysical T).toPrimitive
    let g := sourceRGPairing T.native T.shells j
    let V : SourceWord → Raw := fun l n a y => T.signedLatticeReadout j n a y l.get
    let l := List.ofFn e
    let ζ := T.prescription.normalization j
    (∀ α x, T.signedLatticeReadout (j+1) n α x e =
      sourceRGRawNormalize ζ (orderedField g V l) n α x) →
    (∀ W ∈ ({B.sourcePrepared j,V} : Set (SourceWord → Raw)), ∀ α x,
      Summable fun i => ‖orderedFieldRoot g W l i n α x‖) →
    (∀ W ∈ ({B.sourcePrepared j,V} : Set (SourceWord → Raw)), ∀ α,
      Summable fun z : (Fin n → Pt) × OrderedFieldRoot =>
        ‖orderedFieldRoot g W l z.2 n α z.1 * ∏ t, φ.jetValue t (α t) (z.1 t)‖) →
    (∑ α, ∑' x, B.sourcePrepared (j+1) l n α x * ∏ t, φ.jetValue t (α t) (x t)) =
      ∑ α, ∑' x, T.signedLatticeReadout (j+1) n α x e * ∏ t, φ.jetValue t (α t) (x t) := by
  intro B g V l ζ hNative hRoots hMass
  have hPair : B.paired j = g :=
    (p8YPhysical_state_of_isMatched T hT j).2
  have hl : l.length = m+2 := List.length_ofFn
  have hDecompose (s : SourceWord) (hs : 2 ≤ s.length) :
      ∃ u v tail, s = u :: v :: tail := by
    rcases s with _ | ⟨u, _ | ⟨v, tail⟩⟩
    · simp at hs
    · simp at hs
    · exact ⟨u, v, tail, rfl⟩
  obtain ⟨u, v, tail, hword⟩ := hDecompose l (by rw [hl]; omega)
  have hPhysical : B.sourcePrepared (j+1) l =
      sourceRGRawNormalize ζ (orderedField g (B.sourcePrepared j) l) := by
    rw [hword, ← hPair]
    exact p8YPhysicalPrepared_succ_multi_of_isMatched T hT j u v tail
  have h := p8YOrderedField_tested_eq_of_colorInvariant_and_rootMass T j H hs hρ hI hK hV
    e hn he φ hφ hRoots hMass
  simp only [hPhysical, hNative, sourceRGRawNormalize, mul_assoc, tsum_mul_left, ← Finset.mul_sum]
  exact congrArg (ζ⁻¹ ^ (n / 2) * ·) h

end TiltedIsing.Impl.RG
