-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionKineticBranchSum
import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import Mathlib.Tactic

/-! # Bounds for the actual finite-period second kinetic test -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
  GMT20Parameters TwoBlock

/-- A fixed receiving activity budget controls the second kinetic test
above a period threshold chosen before the coupling. -/
theorem selectedPositionOrdinaryKineticTest_le_of_finiteReceivingBudget
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ N κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 ≤ N ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (κ ρ A : ℝ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let c := packet7InitialRadius D
      let T (L : ℝ) := (c / 2) * L
      0 < κ → κ ≤ κ₀ → 0 < ρ → 0 < A →
      ρ * Real.sqrt (1/2) + 4 * Real.sqrt Γ ≤ A → ρ * Real.sqrt (1/2) + A/4 ≤ A →
      Γ ≤ (A/4)^2 →
      ∃ M ≥ 0, ∃ L₀ : ℝ, ∀ (g : ℂ) {L : ℝ}, L₀ ≤ L →
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)],
      ∀ {I : Fin 2 → Type} (labels : NativePositionWordLabels I),
      (∀ n i k, (labels.directions n i k).length ≤ 2) →
      ∀ (U : NativePositionWords labels) [∀ n i, IsFiniteMeasure (U n i).variation],
      (∀ n i, (∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • y l)
          ∂(U n i).variation) < ⊤) →
      (∀ᶠ N : ℤ in Filter.atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
        packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) →
      (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) →
      let Q := packet7C3Parameters D
      let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g
      let Ain := gmt20NativeShellInput Q c L (nativeStepRatio D g j) (V j L)
      let Pr := nativeReceivingLowModeProjection c L j
      let bs := basis (irDim c L)
      let a' : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
      let Y := fun i : I 0 => nativeSuccessorPairedJetWord c L (T L) a'
        (labels.colors 0 i) (labels.directions 0 i) (U 0 i)
      let e (l : I 0) :=
        ENNReal.ofReal (A^(labels.degree 0 l) * (Real.sqrt R)^(labels.degree 0 l) *
          R^(ordinaryJetOrder (labels.directions 0 l)) / R^2) *
        ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • y l) ∂(U 0 l).variation
      ENNReal.ofReal θ * (∑' l, e l) ≤ 1/2 →
      Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
        (substitute Ain) n)‖) →
      (∀ v, Summable fun i => ‖bs.coord v (Pr (Y i))‖) →
      (∀ v, HasSum (fun i => bs.coord v (Pr (Y i))) (bs.coord v (Pr Ain))) →
      ‖nativeKineticTestTwo c L (V (j+1) L)‖ ≤ M := by
  obtain ⟨θ, Γ, N, κ₀, hθ, hΓ, hN, hκ₀, hRead⟩ :=
    selectedPositionOrdinaryKineticTest_eq_branchError_add_contacts P
  refine ⟨θ, Γ, N, κ₀, hθ, hΓ, hN, hκ₀, ?_⟩
  intro i j κ ρ A D R c T hκ hcap hρ hA hRes hRes' hGram
  have hc : 0 < c / 2 := packet7InitialRadius_half_pos D
  have hR : 0 < R := by dsimp [R]; positivity
  let Q := packet7C3Parameters D
  let E₀ := ENNReal.ofReal (1 / (2 * θ))
  let B₀ := ENNReal.ofReal (R^2) * (ENNReal.ofReal N * E₀ + 8 * ENNReal.ofReal θ * E₀ * E₀)
  let Cb := ENNReal.ofReal (Q.sqrtDisc * (2 * Real.pi / ((R/2) * ρ^2))) *
    (8 * ENNReal.ofReal (nativePositionTorusTrimCost κ)) * ENNReal.ofReal (4/R^2)
  let Ct := ENNReal.ofReal Q.sqrtDisc * (72 *
    ENNReal.ofReal (((ρ * Real.sqrt (1/2))^2 * R^2)⁻¹))
  let C := Cb * B₀ + Ct * B₀
  have hC : C ≠ ⊤ := by dsimp [C, Cb, Ct, B₀, E₀]; finiteness
  let L₀ := max ((2 * Real.pi / c) * 2^j) (max (1 / (c/2)) ((Real.pi / (R/2/2)) / (c/2)))
  refine ⟨C.toReal, ENNReal.toReal_nonneg, L₀, ?_⟩
  intro g L hL₀ hz _ _ _ I labels hDirs U _ hSpatial hUV hIR Q' V Ain Pr bs a' Y e hSmall hVac hYs hY
  have hTL : 1 ≤ T L := by
    have hh : 1/(c/2) ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL₀)
    exact ((div_le_iff₀ hc).mp hh).trans_eq (mul_comm _ _)
  have hL : 0 < L := (mul_pos_iff_of_pos_left hc).mp (zero_lt_one.trans_le hTL)
  have hFine : Real.pi / T L ≤ R/2/2 := by
    have hh : (Real.pi / (R/2/2)) / (c/2) ≤ L :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hL₀)
    have hh' : Real.pi / (R/2/2) ≤ T L :=
      ((div_le_iff₀ hc).mp hh).trans_eq (mul_comm _ _)
    have hh'' := (div_le_iff₀ (by positivity : 0 < R/2/2)).mp hh'
    rw [mul_comm (T L) (R/2/2)] at hh''
    exact (div_le_iff₀ (zero_lt_one.trans_le hTL)).mpr hh''
  obtain ⟨_, _, heq, hb, _, ht⟩ := hRead i g j hz hL κ hκ hcap
    ((le_max_left _ _).trans hL₀) hFine labels hDirs U hSpatial hUV hIR ρ A hρ hA
    hRes hRes' hGram hSmall hVac hYs hY
  have hθE : ENNReal.ofReal θ * E₀ = 1/2 := by
    rw [← ENNReal.ofReal_mul hθ.le,
      show θ * (1 / (2 * θ)) = 1/2 by field_simp,
      ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  have hE : (∑' l, e l) ≤ E₀ := by
    rw [← hθE] at hSmall
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hθ).ne'
      ENNReal.ofReal_ne_top).mp (by simpa only [mul_comm] using hSmall)
  let B := ENNReal.ofReal (R^2) * (ENNReal.ofReal N * (∑' l, e l) +
    8 * ENNReal.ofReal θ * (∑' l, e l) * (∑' l, e l))
  have hB : B ≤ B₀ := by dsimp only [B, B₀]; gcongr
  have hBranch : ENNReal.ofReal (Q.sqrtDisc * (2 * Real.pi / (T L * (R/2) * ρ^2))) *
      (8 * ENNReal.ofReal (nativePositionTorusTrimCost κ)) * ENNReal.ofReal (4/R^2) ≤ Cb := by
    dsimp only [Cb]
    refine mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) le_rfl
    apply mul_le_mul_of_nonneg_left _ Q.sqrtDisc_pos.le
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    calc
      R / 2 * ρ^2 = 1 * (R/2) * ρ^2 := by ring
      _ ≤ T L * (R/2) * ρ^2 := by gcongr
  have hNorm : ‖nativeKineticTestTwo c L (V (j+1) L)‖ₑ ≤ C := by
    rw [heq]
    refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact hb.trans (mul_le_mul' hBranch hB)
    · have hq : ‖(Q.sqrtDisc : ℂ)‖ₑ = ENNReal.ofReal Q.sqrtDisc := by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg Q.sqrtDisc_pos.le]
      have hi : ‖Complex.I‖ₑ = 1 := by rw [← ofReal_norm, Complex.norm_I]; simp
      rw [enorm_mul, enorm_mul, hq, hi, one_mul]
      have hContactBound := ht.trans (mul_le_mul' (le_rfl :
        72 * ENNReal.ofReal (((ρ * Real.sqrt (1/2))^2 * R^2)⁻¹) ≤
          72 * ENNReal.ofReal (((ρ * Real.sqrt (1/2))^2 * R^2)⁻¹)) hB)
      rw [show Ct * B₀ = ENNReal.ofReal Q.sqrtDisc *
        ((72 * ENNReal.ofReal (((ρ * Real.sqrt (1/2))^2 * R^2)⁻¹)) * B₀) from mul_assoc _ _ _]
      exact mul_le_mul' le_rfl hContactBound
  simpa only [toReal_enorm] using ENNReal.toReal_mono hC hNorm

end TiltedIsing.Impl.Reference.Packet7R1
