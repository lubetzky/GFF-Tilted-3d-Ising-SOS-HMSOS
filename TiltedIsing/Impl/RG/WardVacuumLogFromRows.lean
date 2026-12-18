-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardRootedWord
import TiltedIsing.Impl.Reference.NativeSuccessorVacuumSummation
import TiltedIsing.Impl.RG.SharpTwoEdgeWardScaleZeroReadout
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- Positive ordinary positional rows with masked reconstruction and
small activity supply the scalar vacuum logarithm at an active shell. -/
theorem selectedWardVacuumLog_of_maskedOrdinaryRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ θ : ℝ, 1 ≤ Γ ∧ 0 < θ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) {L : ℝ}, 0 < L →
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let T := c/2*L
        let R := ((2 : ℝ)^j)⁻¹
        let Q := packet7C3Parameters D
        let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g
        let X := gmt20NativeShellInput Q c L (nativeStepRatio D g j) (V j L)
        let mask := nativeReceivingLowModeProjection c L j
        ‖nativeStepRatio D g j‖ ≤ 1/2 →
        ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ ρ : ℝ), 0 ≤ κ → 16 * Real.sqrt Γ ≤ ρ →
        ∀ {I : Type} (f : I → ℕ), (∀ l, 0 < f l) → (∀ l, Even (f l)) →
        ∀ (β : ∀ l, Fin (f l) → Bool × Bool)
          (dirs : ∀ l, Fin (f l) → List (Fin 2)), (∀ l k, (dirs l k).length ≤ 2) →
        ∀ (U : ∀ l, VectorMeasure (Slots (f l) 0) ℂ) [∀ l, IsFiniteMeasure (U l).variation],
          let Y l := rootedJetWord D L (β l) (dirs l) (referenceUV_restoreCoefficient T (U l))
          ENNReal.ofReal θ * (∑' l, ordinaryJetMass T κ ρ R R (dirs l) (U l)) ≤ (2 : ℝ≥0∞)⁻¹ →
          (∀ u, Summable (fun l => ‖(basis _).coord u (mask (Y l))‖)) →
          (∀ u, HasSum (fun l => (basis _).coord u (mask (Y l))) ((basis _).coord u (mask X))) →
          Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
            (substitute X) n)‖) ∧
          Summable (fun n => ‖firstSourceOrdinaryLogCoefficient
            (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick (nativeReceivingCovariance D g L j))
              (substitute X)) n‖) := by
  obtain ⟨Γ, θ, hΓ, hθ, hLog⟩ := selectedNativeVacuumLog_summable_of_labelledInput P
  refine ⟨Γ, θ, hΓ, hθ, ?_⟩
  intro i g j L hL D c T R Q V X mask hz _ _ κ ρ hκ hρ I f hf hEven β dirs hDirs U _ Y hSmall hSum hRead
  let E := ∑' l, ordinaryJetMass T κ ρ R R (dirs l) (U l)
  have hFin : E < ⊤ := by
    by_contra! h
    change ENNReal.ofReal θ*E ≤ (2 : ℝ≥0∞)⁻¹ at hSmall
    rw [top_unique h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hθ).ne'] at hSmall
    exact (not_le_of_gt (ENNReal.inv_lt_top.mpr (by norm_num))) hSmall
  let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
  have hY (l : I) : Y l = nativeOrdinaryPairedJetWord c L T a (β l) (dirs l) (U l) :=
    rootedJetWord_restoreCoefficient D L (β l) (dirs l) (U l)
  simp_rw [hY] at hSum hRead
  have h := hLog i g j hL hz κ ρ hκ hρ f hf hEven β dirs hDirs U hFin hSmall hSum hRead
  refine ⟨h, ?_⟩
  let G := nativeReceivingCovariance D g L j
  let Z := substitute X
  have he (n : ℕ) : firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick G) Z) n =
        scalarPart (stepLogCoefficient G Z n) := by
    let ι : Alg (irDim c L) →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
    rw [scalarPart_eq_algebraMapInv]
    change _ = ι (stepLogCoefficient G Z n)
    rw [stepLogCoefficient, firstSourceOrdinaryLogCoefficient_map_algHom]
    congr 1
    ext k
    rw [PowerSeries.coeff_map]
    simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply]
    change _ = ι (_ • _)
    rw [map_smul]
  change Summable (fun n => ‖firstSourceOrdinaryLogCoefficient
    (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick G) Z) n‖)
  simp_rw [he]
  exact h

end TiltedIsing.Impl.RG.Weak51.WardMerger
