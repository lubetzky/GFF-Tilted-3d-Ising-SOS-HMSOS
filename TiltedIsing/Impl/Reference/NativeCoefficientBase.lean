-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeCoefficientLift
import TiltedIsing.Impl.Reference.C3NativeCoefficientCarrier
import Mathlib.Tactic

/-! # The depth-one signed native coefficient reconstruction -/

public section

open Filter MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open GMT20Parameters Packet7R1 TwoBlock

/-- The depth-one labelled carrier gives the full receiving-mask readout
with the labels chosen after the coupling. Its coefficients are in the
square-torus chart before composition with the selected sampler. -/
theorem packet7R1NativeFirstInput_continuumReadout
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ R κ : ℝ, 0 < R ∧ 0 < κ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
        g ∈ Metric.ball (0 : ℂ) R →
        let G := packet7C3SelectedChart P i
        let c := packet7InitialRadius G
        let Q := packet7C3Parameters G
        let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
        let r : ℝ := 1/2
        let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g
        let z := Q.scalarRatio (limitLocalValues c (V 1))
        ∃ (I : Type) (f : I → ℕ) (β : ∀ l, Fin (f l) → Bool × Bool)
          (U : ℝ → ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ),
          (∀ l, 0 < f l ∧ Even (f l)) ∧
          (∀ L l, IsFiniteMeasure (U L l).variation) ∧
          ∀ᶠ L : ℝ in atTop, ∀ hT : 0 < (c/2)*L,
            let T := (c/2)*L
            letI : Fact (0 < T) := ⟨hT⟩
            let dirs (l : I) : Fin (f l) → List (Fin 2) := fun _ => []
            nativeJetFamilyMassAt f T κ ρ r r dirs (U L) < ⊤ ∧
            ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
              (∀ Y, read (nativeReceivingLowModeProjection c L 1 Y) = read Y) →
              HasSum (fun l => read (nativeOrdinaryPairedJetWord c L T a (β l) (dirs l) (U L l)))
                (read (nativeReceivingLowModeProjection c L 1
                  (gmt20NativeShellInput Q c L z (V 1 L)))) := by
  obtain ⟨R, C, κ, hR, _, hκ, H⟩ := packet7C3NativeFirstInput_labelledCarrier P ρ hρ
  refine ⟨R, κ, hR, hκ, ?_⟩
  intro i g hg G c Q a r V z
  have hg' : ‖g‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hg
  obtain ⟨_, _, I, f, β, U, _, hf, hFinite, _, _, hPeriods⟩ := H i g hg'
  refine ⟨I, f, β, U, hf, hFinite, ?_⟩
  filter_upwards [hPeriods] with L hL
  intro hT T dirs
  letI periodPositive : Fact (0 < T) := ⟨hT⟩
  obtain ⟨_, A, J, hA, _, hJ, _, hSum⟩ := hL hT
  let row l := nativeOrdinaryPairedJetWord c L T a (β l) (dirs l) (U L l)
  have hA' : A.val = U L := hA
  have hSum' : ∀ u, HasSum (fun l => (basis _).coord u (row l)) ((basis _).coord u J) := by
    rw [hA'] at hSum
    exact hSum
  refine ⟨hA' ▸ A.property, ?_⟩
  exact nativeReceiving_hasSum_of_coordinateReconstruction c L 1 _ J row row
    hJ (fun _ => rfl) hSum'

end TiltedIsing.Impl.Reference
