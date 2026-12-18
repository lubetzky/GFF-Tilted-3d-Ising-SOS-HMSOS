-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardUnaryShellReserve
public import TiltedIsing.Impl.RG.WardUnaryScalarFromRows
public import TiltedIsing.Impl.RG.WardRootedMask
import TiltedIsing.Impl.RG.WardRootedSelfContractionMass
public import TiltedIsing.Impl.RG.WardReceivingContractionMask
import all TiltedIsing.Impl.RG.WardRootedDecomposition
import all TiltedIsing.Impl.RG.WardRootedShellAssembly
import TiltedIsing.Impl.Reference.NativeColumnCarry
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann
open Packet7R1 GMT20Parameters TwoBlock

/-- The unary contraction and scalar rows give the one-source clause
once the positive-degree interaction rows fit their activity budget.
Parity is used on the incoming receiving mask. -/
theorem selectedWardUnaryShell_of_ordinaryRows_and_interaction
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let R := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D (g : ℂ) j‖ ≤ 1/201 →
        ∀ (L : ℝ), 0 < L → let T := c/2*L
        ∀ (hT : 0 < T) [Fact (0 < T)] [Fact (0 < R*T)]
          (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ → 0 < ρ →
        let A := (99/100)*ρ
        ρ * Real.sqrt (1/2) + 4*Real.sqrt Γ ≤ A →
        Γ ≤ (A/4)^2 → 16*Γ/A^2 ≤ 1/100 →
        (16*(384/Real.pi^2))*(201/200)/ρ^2 ≤ 1/100 →
        ∀ {I : Type} (f : I → ℕ) (hf : ∀ l, Even (f l)) (β : ∀ l, Fin (f l) → Bool × Bool)
          (dirs : ∀ l, Fin (f l) → List (Fin 2)), (∀ l k, (dirs l k).length ≤ 2) →
        ∀ (U : ∀ l, VectorMeasure (Slots (f l) 0) ℂ) [∀ l, IsFiniteMeasure (U l).variation],
        let V := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian (g : ℂ)
        let O := gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D (g : ℂ) j) (V j L)
        let Q := nativeReceivingLowModeProjection c L j
        let Y l := rootedJetWord D L (β l) (dirs l) (referenceUV_restoreCoefficient T (U l))
        let E := ∑' l, ENNReal.ofReal (A^(f l) * (Real.sqrt R)^(f l) *
          R^(ordinaryJetOrder (dirs l)) / R^2) *
            ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun k => R • y k) ∂(U l).variation
        ENNReal.ofReal θ * E ≤ ENNReal.ofReal (1/800) →
        scalarPart (substitute O) = 0 → nativeReceivingVacuum D (g : ℂ) L j ≠ 0 →
        (∀ u, Summable (fun l => ‖(basis _).coord u (Q (Y l))‖)) →
        (∀ u, HasSum (fun l => (basis _).coord u (Q (Y l))) ((basis _).coord u (Q O))) →
        let B := RootedWardRepresented D L hT κ ρ
        (∀ x a, a < ⊤ → parityMap _ x = x → B j x a →
          B (j+1) (nativeInteractionInsertion D g L j x) (ENNReal.ofReal (1/100)*a)) →
        ∀ x a, a < ⊤ → B j x a →
          ∃ b c, B (j+1) (nativeSelfContraction D g L j x) b ∧
            B (j+1) (nativeInteractionInsertion D g L j x) c ∧
            ENNReal.ofReal (2/3)*a + (b+c) ≤ ENNReal.ofReal q*a ∧
            ‖scalarPart (read D g L false j 0 0 x)‖ₑ + ENNReal.ofReal q*a ≤ a := by
  obtain ⟨θ, Γs, κs, hθ, hΓs, hκs, hScalar⟩ := selectedWardUnaryScalar_emission_le_of_ordinaryRows P
  obtain ⟨Γu, κu, hΓu, hκu, hUnary⟩ := selectedRootedSelfContraction_of_finiteMass P
  refine ⟨θ, max Γs Γu, min κs κu, hθ, hΓs.trans (le_max_left _ _), lt_min hκs hκu, ?_⟩
  intro i g j D c R hz L hL T hT _ _ κ ρ hκ hcap hρ A hRes hGram hPrice hScalarPrice
    I f hf β dirs hDirs U _ V O Q Y E hE hO hW hYs hY B hInteraction x a ha hx
  let ζ := (nativeDivisor D (g : ℂ) j)⁻¹
  let δ := (16*(384/Real.pi^2))*‖ζ‖/ρ^2
  have hζ : ‖ζ‖ ≤ 201/200 := nativeDivisor_inv_norm_le_of_smallStepRatio D g j hz
  have hδ : δ ≤ 1/100 := by
    refine le_trans ?_ hScalarPrice
    unfold δ
    gcongr
  have hb : B (j+1) (nativeSelfContraction D g L j x) (ENNReal.ofReal (1/100)*a) := by
    have h := hUnary i (g : ℂ) j hz L hL hT κ hκ (hcap.trans (min_le_right _ _)) ρ hρ
      ((le_max_right Γs Γu).trans hGram) x a ha hx
    exact RootedWardRepresented.mono h (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_trans (by gcongr; exact le_max_right Γs Γu)
      hPrice)) le_rfl)
  have hQ (y : Field D L) : Q (Q y) = Q y := receivingMask_idempotent c L j y
  obtain ⟨hxQ, hEven⟩ := rootedWardRepresented_mask_even D L hT κ ρ j x a hx
  have hSc : ‖scalarPart (read D g L false j 0 0 x)‖ₑ ≤ ENNReal.ofReal (2/100)*a := by
    have hReserve : 4*Real.sqrt Γs ≤ A := by
      have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left Γs Γu)) (by norm_num : (0 : ℝ) ≤ 4)
      exact h.trans ((le_add_of_nonneg_left (by positivity)).trans hRes)
    have hSmall : ENNReal.ofReal (1/800 : ℝ) ≤ (1/2 : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat (n := 2),
        ← ENNReal.ofReal_div_of_pos (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    have hS := hScalar i g j (hz.trans (by norm_num)) hζ L hL hT κ ρ hκ
      (hcap.trans (min_le_left _ _)) hρ hReserve (hδ.trans (by norm_num))
      f hf β dirs hDirs U (hE.trans hSmall) hO hW hYs hY (Q x) a ha hEven hxQ
    rw [read_scalar_eq_of_receivingMask D g L false j 0 0 x 0 0 (Q x) rfl rfl (hQ _).symm]
    refine hS.trans ?_
    have hActivity : 8 * ENNReal.ofReal θ * a * E ≤ ENNReal.ofReal (1/100)*a := by
      calc
        _ = (8 * (ENNReal.ofReal θ * E)) * a := by ac_rfl
        _ ≤ (8 * ENNReal.ofReal (1/800)) * a :=
          mul_le_mul' (mul_le_mul' le_rfl hE) le_rfl
        _ = _ := by
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
    rw [show (2/100 : ℝ) = 1/100+1/100 by norm_num, ENNReal.ofReal_add (by norm_num) (by norm_num), add_mul]
    exact add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal hδ) le_rfl) hActivity
  have hc : B (j+1) (nativeInteractionInsertion D g L j x) (ENNReal.ofReal (1/100)*a) := by
    have hcQ := hInteraction (Q x) a ha hEven hxQ
    exact rootedWardRepresented_congr_mask D L hT κ ρ (j+1) _ _ _ hcQ
      (scalarPart_gmt20NativeLogInsertion _ _)
      ((receivingContractions_eq_of_mask D g L j x (Q x) (hQ _).symm).2.symm)
  exact ⟨_, _, hb, hc, wardUnaryShell_budget_le a _ _ _ le_rfl le_rfl hSc⟩

end TiltedIsing.Impl.RG.Weak51.WardMerger
