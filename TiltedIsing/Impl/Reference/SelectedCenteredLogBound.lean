-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredPairHistory
public import TiltedIsing.Impl.Reference.SelectedCenteredOccupiedSeries
public import TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import all TiltedIsing.Impl.Reference.C3WardVacuumDilation
import Mathlib.Tactic

/-! # Nonlinear connected coefficients on the restored shell-zero input -/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The selected nonlinear log coefficients of a paired, positive even
ordinary input satisfy an absolute geometric bound on the centered
pencil. The factorial is the original connected-expansion factorial.
The input can include the signed kinetic coefficient as a separate
index of degree two. -/
theorem selectedCenteredZeroLog_nonlinear_le_of_inputSeries
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ B κ : ℝ, 1 ≤ Γ ∧ 0 < B ∧ 0 < κ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ)
        {L : ℝ}, 0 < L → ∀ (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ),
        let D := packet7C3SelectedChart P i
        let Q := packet7C3Parameters D
        let c := packet7InitialRadius D
        let t := c/2
        let T := t*L
        let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
        ‖nativeStepRatio D g 0‖ ≤ 1/2 → ‖adaptedMode L (0,0)‖ ≤ c →
        ‖τ‖ * ((‖x.1‖ + ‖x.2‖) * (continuumSourceJetWeight κ 1 x).toReal) ≤ 1 →
        ((0 : ℤ), (0 : ℤ)) ∈ irModes c L →
        ∀ [Fact (0 < T)] {I : Type*} (f : I → ℕ) (hf : ∀ l, Even (f l))
          (β : ∀ l, Fin (f l) → Bool × Bool)
          (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          [∀ l, IsFiniteMeasure (U l).variation],
        ∀ A : ℝ, 1 + 4 * Real.sqrt Γ ≤ A →
          let mass := ∑' l, ENNReal.ofReal (A^(f l)) * (U l).variation Set.univ
          let θ := ENNReal.ofReal (B/Γ)
          θ * mass ≤ (2 : ℝ≥0∞)⁻¹ →
          ∀ J : Alg (irDim c L),
          let Y l := nativeCenteredPairedWord c L T a (β l) (U l)
          (∀ u, Summable (fun l => ‖(basis _).coord u (Y l)‖)) →
          (∀ u, HasSum (fun l => (basis _).coord u (Y l)) ((basis _).coord u J)) →
          let C l := nativeReceivingCovariance D g L 0 l *
            (1 + τ * nativeCenteredCovarianceDirection D g w L 0 x l)
          let K n := nativeOutgoingProbe D g w L 1 (stepLogCoefficient C (substitute J) (n+2))
          let M := ENNReal.ofReal (‖nativeCarry D 0 g‖ * (t*Q.sqrtDisc))
          (∀ n, ‖K n‖ₑ ≤ M * (2 * θ * mass^2) * (2 : ℝ≥0∞)⁻¹ ^ n) ∧
          (∑' n, ‖K n‖ₑ) ≤ M * (4 * θ * mass^2) := by
  classical
  obtain ⟨Γ, B, κ, hΓ, hB, hκ, H⟩ := selectedCenteredZeroOccupiedPair_nonlinear_sum_le P
  refine ⟨Γ, B, κ, hΓ, hB, hκ, ?_⟩
  intro i g w L hL x τ D Q c t T a hz hp hτ hn _ I f hf β U _ A hA mass θ hm J Y hs hJ C K M
  let F (n : ℕ) (l : Fin (n+2) → I) :=
    ∑ k : {k : (∀ i, Fin (f (l i)) → Option (Fin 2)) // referenceUV_hasUniquePlacementLabels k},
      nativeCenteredRestoredPairPlacementMass D g w L 0 x τ
        (fun i => β (l i)) k (fun i => U (l i))
  have hK (n : ℕ) : ‖K n‖ₑ ≤ ENNReal.ofReal ((↑(n+2).factorial : ℝ)⁻¹) * ∑' l, F n l := by
    have hsum := nativeCenteredPairedWords_stepLogCoefficient_hasSum_of_coordinates
      f c L T a β U C (nativeOutgoingProbe D g w L 1) J (n+2) hs hJ
    rw [← ENNReal.tsum_mul_left]
    apply hsum.enorm_le_of_bounded ENNReal.summable.hasSum
    intro l
    rw [enorm_mul, ← ofReal_norm, norm_inv, Complex.norm_natCast]
    apply mul_le_mul' le_rfl
    exact nativeCenteredPair_wordIntegral_le_occupied D g w L 0 x τ hn
      (fun i => β (l i)) (fun i => hf (l i)) (fun i => U (l i))
  obtain ⟨hn', hall⟩ := H i g w hL x τ hz hp hτ hn f β U A hA hm
  exact ⟨fun n => (hK n).trans (hn' n), (ENNReal.tsum_le_tsum hK).trans hall⟩

end TiltedIsing.Impl.Reference.Packet7R1
