-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYSingletonTests
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYMultiDiscTests
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYSingletonBilinearMass
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYReceivingDisc
import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYContactFromReceiving
import Mathlib.Tactic

/-! # Singleton receiving tests under the two actual incoming disc bounds -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Packet3 Weak51 Weak51.FiniteWindow.TwoRun

variable {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} (T : Packet8NativeTrajectoryAt hb hx w d)

private theorem p8YUntrimmed_singleton_mass_of_discReserves
    (hT : T.IsMatched) (j : ℕ) (e : CoefficientRgEdge)
    {κ ρ c₁ cΓ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) :
    (H : SourceRGShellBounds T.native j κ c₁ cΓ (T.shells j)) →
    P8YColorInductionInvariantAt T j κ ρ →
    let B := (packet8NativeRunYPhysical T).toPrimitive
    let D := physicalKernelChart (movingNativeChart T.outer) false
    let P := D.input (B.state j).1 (B.state j).2
    let V := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    let s := infraredScale T.native.shell j
    let g := sourceRGPairing T.native T.shells j
    let ζ := T.prescription.normalization j
    let N : SourceWord → Raw := fun v n a x => T.signedLatticeReadout j n a x v.get
    P.FiniteAt κ ρ s → V.FiniteAt κ ρ s →
    (c₁ / cΓ * (P.normAt κ ρ s).toReal ≤ 1 / 2) →
    (c₁ / cΓ * (V.normAt κ ρ s).toReal ≤ 1 / 2) →
    ζ ≠ 0 →
    (Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1) →
    (Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5) →
    (∀ v, SourceRGRawExteriorField (B.sourcePrepared j v) ∧ SourceRGRawExteriorField (N v)) →
    let K := sourceRGRawNormalize ζ (orderedField (B.paired j) (B.sourcePrepared j) [e])
    SourceRGRawExteriorField K ∧
      sourceBilinearMass κ s (bilinear e K) < ⊤ ∧
      Summable fun z : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ (infraredScale T.native.shell (j+1)) 0 z *
          ‖K z.1 z.2.1 (fun i => z.2.2 i + anchor e)‖ := by
  intro H hI B D P V s g ζ N hP hV hPs hVs hζ hBranch hSelf hExt K
  have hPair : B.paired j = g := (p8YPhysical_state_of_isMatched T hT j).2
  have hK : K = sourceRGRawNormalize ζ (orderedField g (B.sourcePrepared j) [e]) :=
    congrArg (fun g' => sourceRGRawNormalize ζ (orderedField g' (B.sourcePrepared j) [e])) hPair
  have hPs' : (c₁ / cΓ) / 2 * (P.normAt κ ρ s).toReal < 1 := by linarith
  have hVs' : (c₁ / cΓ) / 2 * (V.normAt κ ρ s).toReal < 1 := by linarith
  obtain ⟨_, ⟨G⟩⟩ := H.1
  have hInput₀ : B.sourcePrepared j [] = P.value := by
    simp only [Item5PrimitivePrefix.sourcePrepared, KernelChart.sourceInput, P, D]
  have hDisc := p8YNormalizedOrderedField_succ_discMass_of_colorInvariant T j H hρ hI [e]
    (by simp) hP hV hPs' hVs' hζ hBranch hSelf hExt (B.sourcePrepared j) (Set.mem_insert _ _)
  have hBil := orderedField_singleton_incomingBilinearMass_of_discMass G hρ ζ hSelf hBranch e
    P hP hPs (B.sourcePrepared j) hInput₀ (by simpa [List.ofFn_succ] using (hI.2.1 (by omega : 0 < 1) ![e]).1)
  have ht : 0 < infraredScale T.native.shell (j+1) :=
    div_pos T.native.shell.dStar.property (by positivity)
  have hCentered := hmsosSampledSourceDiscMass_center_of_discMass hκ hρ ht K (anchor e)
    (hK.symm ▸ hDisc.1)
  exact ⟨hK.symm ▸ hDisc.2, hK.symm ▸ hBil, hCentered⟩

/-- The singleton receiving comparison uses the common untrimmed adapted
test and the physical contact value at the same shell and edge. -/
theorem p8YPrepared_singleton_tested_succ_of_nativeRecurrence_and_discReserves :
    ∃ cap > (0 : ℝ), ∀ (hT : T.IsMatched) (j : ℕ) (e : CoefficientRgEdge)
      {κ ρ c₁ cΓ : ℝ}, 0 < κ → κ ≤ cap → 0 < ρ →
    (H : SourceRGShellBounds T.native j κ c₁ cΓ (T.shells j)) →
    (infraredScale T.native.shell j ≤ 1) →
    P8YColorInductionInvariantAt T j κ ρ →
    let B := (packet8NativeRunYPhysical T).toPrimitive
    let D := physicalKernelChart (movingNativeChart T.outer) false
    let P := D.input (B.state j).1 (B.state j).2
    let V := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    let s := infraredScale T.native.shell j
    let g := sourceRGPairing T.native T.shells j
    let ζ := T.prescription.normalization j
    let N : SourceWord → Raw := fun v n a x => T.signedLatticeReadout j n a x v.get
    P.FiniteAt κ ρ s → V.FiniteAt κ ρ s →
    (c₁ / cΓ * (P.normAt κ ρ s).toReal ≤ 1 / 2) →
    (c₁ / cΓ * (V.normAt κ ρ s).toReal ≤ 1 / 2) →
    ζ ≠ 0 →
    (Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1) →
    (Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5) →
    (∀ v, SourceRGRawExteriorField (B.sourcePrepared j v) ∧ SourceRGRawExteriorField (N v)) →
    (∀ E n a x, AnalyticAt ℂ (fun A => T.runningSourceInput (j+1) E A n a x) 0) →
    ((fun n α x => T.signedLatticeReadout (j+1) n α x ![e]) =
      sourceRGRawNormalize ζ (orderedField g N [e])) →
    ∀ (k : ℕ) (φ : JetLowFamily Real.pi (2*k+2)),
      (∀ t a, ∀ᵐ q ∂(φ t a).spectralMeasure, q ∈ jetAdaptedLowRegion T.native (j+1)) →
      (∑ α, ∑' x, B.sourcePrepared (j+1) [e] (2*k+2) α x * ∏ t, φ.jetValue t (α t) (x t)) =
        ∑ α, ∑' x, T.signedLatticeReadout (j+1) (2*k+2) α x ![e] *
          ∏ t, φ.jetValue t (α t) (x t) := by
  obtain ⟨cap, hcap, hTest⟩ := p8YPrepared_singleton_tested_succ_of_contact_and_discMass T
  refine ⟨cap, hcap, ?_⟩
  intro hT j e κ ρ c₁ cΓ hκ hcap hρ H hs hI B D P V s g ζ N hP hV hPs hVs hζ hBranch hSelf
    hExt hAnalytic hRec k φ hφ
  let K := sourceRGRawNormalize ζ (orderedField (B.paired j) (B.sourcePrepared j) [e])
  have hPair : B.paired j = g := (p8YPhysical_state_of_isMatched T hT j).2
  have hK : K = sourceRGRawNormalize ζ (orderedField g (B.sourcePrepared j) [e]) :=
    congrArg (fun g' => sourceRGRawNormalize ζ (orderedField g' (B.sourcePrepared j) [e])) hPair
  have hPs' : (c₁ / cΓ) / 2 * (P.normAt κ ρ s).toReal < 1 := by linarith
  have hVs' : (c₁ / cΓ) / 2 * (V.normAt κ ρ s).toReal < 1 := by linarith
  obtain ⟨hExterior, hBilinear, hCentered⟩ :=
    p8YUntrimmed_singleton_mass_of_discReserves T hT j e hκ.le hρ H hI hP hV hPs hVs hζ
      hBranch hSelf hExt
  have hl : List.ofFn (![e] : Fin 1 → CoefficientRgEdge) = [e] := by simp [List.ofFn_succ]
  have hLow' (k : ℕ) (φ : JetLowFamily Real.pi (2*k+2))
      (hφ : ∀ t a, ∀ᵐ q ∂(φ t a).spectralMeasure, q ∈ jetAdaptedLowRegion T.native (j+1)) :
      (∑ α, ∑' x, K (2*k+2) α x * ∏ t, φ.jetValue t (α t) (x t)) =
      ∑ α, ∑' x, T.signedLatticeReadout (j+1) (2*k+2) α x ![e] * ∏ t, φ.jetValue t (α t) (x t) := by
    have hLow := p8YNormalizedOrderedField_tested_eq_of_discReserves T j H hs hρ hI hP hV
      (![e] : Fin (0+1) → CoefficientRgEdge) (by omega) (by exact ⟨k+1, by omega⟩)
      φ hφ hζ hPs' hVs' hBranch hSelf
    change (∑ α, ∑' x, K (2*k+2) α x * ∏ t, φ.jetValue t (α t) (x t)) =
      ∑ α, ∑' x, (fun n a y => T.signedLatticeReadout (j+1) n a y ![e]) (2*k+2) α x *
         ∏ t, φ.jetValue t (α t) (x t)
    rw [hRec, hK]
    simpa only [N, B, g, ζ, hl] using hLow
  have hContact := q8YRestore_of_normalizedReceivingPairing T hT j e hAnalytic (hLow' 0)
  exact hTest hT j e hκ hcap hρ hExterior hBilinear hCentered hContact k φ hφ (hLow' k φ hφ)

end TiltedIsing.Impl.RG
