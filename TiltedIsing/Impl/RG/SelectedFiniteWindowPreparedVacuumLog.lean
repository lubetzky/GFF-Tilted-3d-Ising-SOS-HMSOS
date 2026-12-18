-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowLabelledVacuumLog
public import TiltedIsing.Impl.RG.FiniteWindowHistoryModeBridge

/-! # Vacuum log summability in the ordinary amplitude history -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann
open MeasureTheory
open scoped ENNReal SchwartzMap

/-- Small weighted mass of labelled words reconstructing the actual
zero-amplitude history gives the ordinary vacuum summability used in
the analytic value envelope for every marked coordinate. -/
theorem selectedFiniteWindowPreparedVacuumLog_summable_of_labelledInput
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ θ : ℝ, 1 ≤ Γ ∧ 0 < θ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
        {L : ℝ} (hL : 0 < L) (N : ℕ),
        let D := packet7C3SelectedChart P i
        let w : Window := ⟨D,L,hL,N⟩
        let c := packet7InitialRadius D
        let T := c/2*L
        let r := ((2 : ℝ)^j)⁻¹
        let Q := packet7C3Parameters D
        let z := zAt w g j
        let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
        let V := packet9PilotAmplitudeHistory w g
          (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j
        let X := gmt20NativeShellInput Q c L z (logNormalized V)
        let mask := nativeReceivingLowModeProjection c L j
        ‖z‖ ≤ 1/2 → 1 ≤ r*L →
        ∀ [Fact (0 < T)] [Fact (0 < r*T)] (κ ρ : ℝ), 0 ≤ κ → 16 * Real.sqrt Γ ≤ ρ →
        ∀ {I : Type} (f : I → ℕ), (∀ l, 0 < f l) → (∀ l, Even (f l)) →
        ∀ (β : ∀ l, Fin (f l) → Bool × Bool)
          (dirs : ∀ l, Fin (f l) → List (Fin 2)), (∀ l i, (dirs l i).length ≤ 2) →
        ∀ (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          [∀ l, IsFiniteMeasure (U l).variation],
          let mass := ∑' l, ordinaryJetMass T κ ρ r r (dirs l) (U l)
          let Y l := nativeOrdinaryPairedJetWord c L T a (β l) (dirs l) (U l)
          mass < ⊤ → ENNReal.ofReal θ * mass ≤ (2 : ℝ≥0∞)⁻¹ →
          (∀ u, Summable (fun l => ‖(basis _).coord u (mask (Y l))‖)) →
          (∀ u, HasSum (fun l => (basis _).coord u (mask (Y l))) ((basis _).coord u (mask X))) →
          Summable (fun n => ‖scalarPart (stepLogCoefficient (Q.shellCovariance c L j z)
            (substitute X) n)‖) := by
  obtain ⟨Γ, θ, hΓ, hθ, H⟩ := selectedFiniteWindowVacuumLog_summable_of_labelledInput_atRatio P
  refine ⟨Γ, θ, hΓ, hθ, ?_⟩
  intro i g j L hL N D w c T r Q z a V X mask
  exact H i z j hL X

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
