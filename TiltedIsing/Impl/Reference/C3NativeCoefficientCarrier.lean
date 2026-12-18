-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledInput
public import TiltedIsing.Impl.Reference.NativeSampledNormInstances
public import TiltedIsing.Impl.Reference.ReceivingInteraction
import TiltedIsing.Impl.Reference.SelectedOrdinaryDepthOneSeries
import TiltedIsing.Impl.Reference.SelectedOrdinaryLowModes
import Mathlib.Tactic

/-! # Native ordinary coefficient carrier on the C.3 receiving mask -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open Packet7R1 GMT20Parameters TwoBlock

/-- Package the actual first ordinary successor on the square torus in
the labelled comparison carrier. Its position-space kinetic subtraction
is included in the family and agrees with the finite native subtraction
after projection to the receiving modes. The underlying native series
carries the full displacement dependence, so its derivative lists are empty. -/
theorem packet7C3NativeFirstInput_labelledCarrier
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ d C κ : ℝ, 0 < d ∧ 0 < C ∧ 0 < κ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let t := c / 2
        let Q := packet7C3Parameters D
        let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
        let r : ℝ := 1/2
        let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g
        let z := nativeStepRatio D g 1
        ‖z‖ ≤ 1/2 ∧ nativeDivisor D g 1 ≠ 0 ∧
        ∃ (I : Type) (f : I → ℕ) (β : ∀ l, Fin (f l) → Bool × Bool)
          (U : ℝ → ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          (Uplane : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ),
          (∀ l, 0 < f l ∧ Even (f l)) ∧
          (∀ L l, IsFiniteMeasure (U L l).variation) ∧
          (∀ l, IsFiniteMeasure (Uplane l).variation) ∧
          (∀ l, Tendsto (fun L => VectorMeasure.etvDist (U L l) (Uplane l)) atTop (𝓝 0)) ∧
          ∀ᶠ L : ℝ in atTop, ∀ hT : 0 < t*L,
            letI periodPositive : Fact (0 < t*L) := ⟨hT⟩
            let dirs (l : I) : Fin (f l) → List (Fin 2) := fun _ => []
            nativeReceivingVacuum D g L 0 ≠ 0 ∧
            ∃ (A : nativeJetFiniteFamilies 0 f (t*L) κ ρ r r dirs)
              (J : Alg (irDim c L)),
              A.val = U L ∧
              ordinaryNativeSampledNorm f (t*L) κ ρ r r dirs A ≤ C * ‖g‖ ∧
              nativeReceivingLowModeProjection c L 1 J =
                nativeReceivingLowModeProjection c L 1 (gmt20NativeShellInput Q c L z (V 1 L)) ∧
              let Y l := nativeOrdinaryPairedJetWord c L (t*L) a (β l) (dirs l) (A.val l)
              (∀ u, Summable (fun l => ‖(basis _).coord u (Y l)‖)) ∧
              (∀ u, HasSum (fun l => (basis _).coord u (Y l)) ((basis _).coord u J)) := by
  obtain ⟨d, C, κ, hd, hC, hκ, H⟩ := selectedOrdinaryFirstInput_engineeringSeries P ρ hρ
  refine ⟨d, C, κ, hd, hC, hκ, ?_⟩
  intro i g hg D c t Q a r V z
  obtain ⟨hz, hdiv, I, f, hf, β, U, Uplane, hfinite, hplane, E, hLim, hE, hL⟩ := H i g hg
  refine ⟨hz, hdiv, I, f, β, U, Uplane, hf, hfinite, hplane, hLim, ?_⟩
  filter_upwards [hL] with L hL
  intro hT dirs
  letI periodPositive : Fact (0 < t*L) := ⟨hT⟩
  letI scaledPeriodPositive : Fact (0 < r*(t*L)) :=
    ⟨mul_pos (by norm_num [r]) hT⟩
  obtain ⟨hVacuum, hBudget, J, hJ, hAbs, hSum⟩ := hL hT
  have hMass : nativeJetFamilyMass f (t*L) κ ρ r r dirs (U L) ≤
      ENNReal.ofReal (C * ‖g‖) := by
    apply le_trans (ENNReal.tsum_le_tsum _) hE
    intro l
    simpa only [nativeJetMass, ordinaryJetOrder, dirs, List.length_nil, Finset.sum_const_zero,
      Nat.add_zero, pow_zero, mul_one] using hBudget l
  have hMem : U L ∈ nativeJetFiniteFamilies 0 f (t*L) κ ρ r r dirs := by
    change nativeJetFamilyMassAt f (t*L) κ ρ r r dirs (U L) < ⊤
    rw [nativeJetFamilyMassAt, dite_eq_left scaledPeriodPositive.out]
    exact hMass.trans_lt ENNReal.ofReal_lt_top
  let A : nativeJetFiniteFamilies 0 f (t*L) κ ρ r r dirs := ⟨U L, hMem⟩
  refine ⟨hVacuum, A, J, rfl, ?_, ?_, ?_, ?_⟩
  · apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (norm_nonneg _))).mp
    rw [ordinaryNativeSampledNorm, ofReal_nativeJetFamilyRealNorm]
    exact hMass
  · exact hJ.trans (nativeOrdinaryInput_lowModes_eq_localizedKinetic D g L 1).symm
  · simpa only [A, dirs, nativeOrdinaryPairedJetWord_nil] using hAbs
  · simpa only [A, dirs, nativeOrdinaryPairedJetWord_nil] using hSum

end TiltedIsing.Impl.Reference
