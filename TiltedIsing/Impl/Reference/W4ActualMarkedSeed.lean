-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4NativeMarkedUVComparison
public import TiltedIsing.Impl.Reference.W4NativeUVIncomingRead
import TiltedIsing.Impl.Reference.SquareChartSourceDegree
import TiltedIsing.Impl.Reference.NativeComplexDiscUV
import TiltedIsing.Impl.Reference.PositionShellSectorReadout
import Mathlib.Tactic

/-! # Actual calibrated marked UV rows on the W4 labels -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock

/-- Keep the calibrated bare row of W4 and use the actual positive-order
UV measures at the finite period. -/
@[expose] noncomputable def nativeW4ActualMarkedSeed
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (μ : ∀ l : NativeUVMarkedIndex, VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ) :
    ∀ l : MarkedUVPositionIndex 1,
      VectorMeasure ((Fin ((markedUVPositionLabels D w).degree 1 l) ⊕ Fin (1 : Fin 2).val) → ℝ × ℝ) ℂ
  | .inl u => selectedMarkedUVPositionSeed D g w 1 (.inl u)
  | .inr l => (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹ • μ l

/-- On one common disc the actual marked UV rows converge to the W4 seed in
the input family mass and have the exact finite-period insertion read. -/
theorem selectedNativeW4ActualMarkedSeed_of_uv
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ κ d : ℝ, 0 < κ ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
      g ∈ ball (0 : ℂ) d → ∀ w : ℤˣ,
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c / 2 * L
      let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      let labels := markedUVPositionLabels D w
      ∃ μ : ℝ → ∀ l : NativeUVMarkedIndex,
          VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ,
        Tendsto (fun L => nativeJetFamilyMassAt (m := (1 : Fin 2).val) (labels.degree 1) (T L) κ ρ 1 1
          (labels.directions 1)
          (fun l => nativeW4ActualMarkedSeed D g w (μ L) l - selectedMarkedUVPositionSeed D g w 1 l))
          atTop (𝓝 0) ∧
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ [Fact (0 < T L)],
          ∃ H : Alg (irDim c L),
            NativeUVInteractionLimit (packet7C3Parameters D) packet7C3UVProfile packet7Gaussian
              g c L w H ∧
            ∀ u, HasSum (fun l => (basis _).coord u
              (nativeSuccessorPairedJetWord c L (T L) a (labels.colors 1 l)
                (labels.directions 1 l) (nativeW4ActualMarkedSeed D g w (μ L) l)))
              ((basis _).coord u (nativeCalibratedInsertion D g w L 0)) := by
  obtain ⟨κT, κ, d, A, hκT, hκ, hd, hA, hSeed⟩ :=
    selectedNativeUVInteraction_signedWords_and_markedUVOrders P ρ hρ
  obtain ⟨dc, hdc, hCal⟩ := selectedNativeUVRestart_initialColumn_guards P
  refine ⟨κ, min d dc, hκ, lt_min hd hdc, ?_⟩
  intro i g hg w D c T a labels
  obtain ⟨μ, _, hCmp, hμ⟩ := hSeed i g (ball_subset_ball (min_le_left ..) hg) w
  obtain ⟨hDiv, _, _⟩ := hCal i w g (ball_subset_ball (min_le_right ..) hg)
  refine ⟨μ, ?_, ?_⟩
  · let z := (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹
    have ht := ENNReal.Tendsto.const_mul hCmp (a := ‖z‖ₑ) (Or.inr enorm_ne_top)
    rw [mul_zero] at ht
    apply ht.congr
    intro L
    let V := nativeUVMarkedMeasure (g / ((packet7C3Parameters D).discriminant : ℂ))
      ((((c/2) * (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ)⁻¹)
      (fun f hf β => markedUVOrders D w f hf.1 β)
    change ‖z‖ₑ * nativeJetFamilyMassAt (m := 1) (fun l : NativeUVMarkedIndex => l.1.val)
      (T L) κ ρ 1 1 (fun _ _ => []) (fun l => μ L l - V l) =
      nativeJetFamilyMassAt (m := (1 : Fin 2).val) (labels.degree 1) (T L) κ ρ 1 1
        (labels.directions 1)
        (fun l => nativeW4ActualMarkedSeed D g w (μ L) l - selectedMarkedUVPositionSeed D g w 1 l)
    by_cases hT : 0 < (1 : ℝ) * T L
    · let : Fact (0 < (1 : ℝ) * T L) := ⟨hT⟩
      simp only [nativeJetFamilyMassAt, dite_eq_left hT, nativeJetFamilyMass]
      rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
      have hBare : (∑' u : Unit, nativeJetMass (m := (1 : Fin 2).val) (T L) κ ρ 1 1
          (labels.directions 1 (Sum.inl u))
          (nativeW4ActualMarkedSeed D g w (μ L) (.inl u) -
            selectedMarkedUVPositionSeed D g w 1 (.inl u))) = 0 := by
        simp only [nativeW4ActualMarkedSeed, sub_self, nativeJetMass, VectorMeasure.variation_zero,
          lintegral_zero_measure, mul_zero, tsum_zero]
      rw [hBare, zero_add, ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro l
      change ‖z‖ₑ * nativeJetMass (m := 1) (T L) κ ρ 1 1 (fun _ => []) (μ L l - V l) =
        nativeJetMass (m := 1) (T L) κ ρ 1 1 (fun _ => []) (z • μ L l - z • V l)
      rw [← smul_sub, nativeJetMass_smul_eq]
    · simp only [nativeJetFamilyMassAt, dite_eq_right hT, mul_zero]
  · filter_upwards [hμ] with L hμL
    intro hL _
    let : Fact (0 < (1 : ℝ) * T L) := ⟨by simpa only [one_mul] using Fact.out (p := 0 < T L)⟩
    obtain ⟨H, hH, hMass, hCoords⟩ := hμL
    refine ⟨H, hH, nativeW4CalibratedUVIncoming_coord_hasSum_of_nativeInteraction
      D g w hL hDiv H hH (μ L) ?_ hCoords⟩
    intro l
    exact isFiniteMeasure_variation_of_nativeJetMass_lt_top (T L) κT ρ 1 1 hκT.le
      (zero_lt_one.trans_le hρ) zero_lt_one (by have := l.1.property.1; omega)
      (fun _ => []) (μ L l) ((ENNReal.le_tsum l).trans_lt (hMass.trans_lt ENNReal.ofReal_lt_top))

end TiltedIsing.Impl.Reference.Packet7R1
