-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYColorDiscSuccessor
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYWordRecurrence
import Mathlib.Tactic

/-! # The successor on a packed native running disc -/

public section

namespace TiltedIsing.Impl.RG

open Packet3 Weak51 Weak51.FiniteWindow.TwoRun
open scoped NNReal

variable {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}

private theorem nativeReceivingUnit_eq_sqrt (ζ : ℂ) (hζ : ζ ≠ 0) :
    1 / Real.sqrt (2 * ‖ζ‖) = Real.sqrt (‖ζ⁻¹‖ / 2) := by
  have hInv : ‖ζ⁻¹‖ / 2 = (2 * ‖ζ‖)⁻¹ := by
    rw [norm_inv]
    field_simp [norm_ne_zero_iff.mpr hζ]
  rw [hInv, Real.sqrt_inv, one_div]

/-- On the physical run, the packed native disc supplies the signed
recurrence and both exterior-field conditions of the successor. -/
theorem p8YColorInductionSuccessorAt_of_runningDisc_and_ordinaryReserves
    (T : Packet8NativeTrajectoryAt hb hx w d) :
    ∃ cap > (0 : ℝ), ∀ (hT : T.IsMatched) (j : ℕ) {κ ρ c₁ cΓ Cp R B : ℝ}
      {r : Finset CoefficientRgEdge → NNReal}, 0 < κ → κ ≤ cap → 0 < ρ → 0 < Cp →
    P8RunningDisc T κ ρ R B r →
    SourceRGShellBounds T.native j κ c₁ cΓ (T.shells j) →
    SourceRGShellBounds T.native (j+1) κ c₁ cΓ (T.shells (j+1)) →
    infraredScale T.native.shell j ≤ 1 → infraredScale T.native.shell (j+1) ≤ 1 →
    let Y := (packet8NativeRunYPhysical T).toPrimitive
    let D := physicalKernelChart (movingNativeChart T.outer) false
    let P k := D.input (Y.state k).1 (Y.state k).2
    let V := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated
    let s := infraredScale T.native.shell
    let g := sourceRGPairing T.native T.shells j
    let ζ := T.prescription.normalization j
    let a := Real.sqrt (‖ζ⁻¹‖ / 2)
    let τ := Real.sqrt cΓ / ρ
    (∀ k, k = j ∨ k = j+1 → (P k).FiniteAt κ ρ (s k) ∧ (V k).FiniteAt κ ρ (s k)) →
    (c₁ / cΓ * ((P j).normAt κ ρ (s j)).toReal ≤ 1 / 2) →
    (c₁ / cΓ * ((V j).normAt κ ρ (s j)).toReal ≤ 1 / 2) →
    ζ ≠ 0 → a + 4 * τ ≤ 1 → a + τ ≤ 4 / 5 →
    (sourceRGActionSetoid T.native (j+1)).r (P (j+1)) (V (j+1)) →
    (∀ E : Finset CoefficientRgEdge, AnalyticAt ℂ (T.shellSource (E := E) (j+1)) 0) →
    (∀ E, (E.card : ℝ) * (r E : ℝ) ≤ R / 2) →
    (∀ E, SourceRGOrdinaryWickWordBudget g (T.runningSourceInput j E) ρ (s j) ζ (r E)) →
    (c₁ / cΓ) / 2 * (((V j).normAt κ ρ (s j)).toReal + (Cp / c₁) * s j * ((7/6 : ℝ)^j * B)) ≤ 1 / 2 →
    (∀ l v : JetLeg × (ℤ × ℤ), ‖g.value l v‖ *
      jetKernelOneStepLineWeight κ (s j) (l.2 - v.2) ≤
      Cp * (s j) ^ (1 + (l.1.2.order + v.1.2.order))) →
    P8YColorInductionSuccessorAt T j κ ρ := by
  obtain ⟨cap, hcap, hStep⟩ := p8YColorInductionSuccessorAt_of_discReserves_and_nativeRecurrence T
  refine ⟨cap, hcap, ?_⟩
  intro hT j κ ρ c₁ cΓ Cp R B r hκ hcap' hρ hCp hRun H Hnext hs hsNext
    Y D P V s g ζ a τ hFin hP hV hζ hBranch hSelf hAction hShell hPack hOrd hSmall hPoint
  have hIn (k : ℕ) := (hRun.2.2.2.2 k).1
  have hA (k : ℕ) := T.runningSourceInput_analyticAt_of_series k r (hIn k)
  have hExt := p8YIncoming_exteriorFields_of_isMatched_and_analytic T hT j (hA j)
  obtain ⟨hPFin, hVFin⟩ := hFin j (Or.inl rfl)
  have hUnit := nativeReceivingUnit_eq_sqrt ζ hζ
  have hRec := p8YNativeReceivingRecurrence_of_runningDisc T j hRun hρ hCp H hs hζ hPoint
    hPFin hVFin (by rwa [hUnit]) (by rwa [hUnit]) hSmall hPack hOrd
  exact hStep hT j hκ hcap' hρ H Hnext hs hsNext hFin hP hV hζ hBranch hSelf hAction
    (hA (j+1)) hShell hExt hRec

end TiltedIsing.Impl.RG
