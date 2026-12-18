-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryVacuumLog
public import TiltedIsing.Impl.Reference.SelectedFirstCenteredReadout
import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticArity

/-! # First absorbed ratio from coincident signed kinetic orders -/

public section

open Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem hasSum_remove_zero_term (F : ℕ → ℂ) (v : ℂ)
    (hF : HasSum F v) (hZero : F 0 = 0) : (∑' r, F (r+1)) = v := by
  have h := tsum_eq_zero_add' (f := F) ((summable_nat_add_iff 1).mpr hF.summable)
  rw [hF.tsum_eq, hZero, zero_add] at h
  exact h.symm

/-- Agreement of the signed connected kinetic limits implies agreement
of the absorbed ratio, using the native connected-order envelope. -/
theorem selectedNativeStepRatio_one_eq_of_kineticOrderLimits
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      ∀ v : ℕ → ℂ,
        (∀ r, Tendsto (fun L : ℝ =>
          nativeKineticTestTwo c L (nativeCenteredLogCoefficient D g 1 L 0 0 0 (r+1)))
          atTop (𝓝 (v r))) →
        nativeStepRatio D g 1 = -(∑' r, v r) / ((packet7C3Parameters D).sqrtDisc : ℂ) := by
  obtain ⟨db,B,hdb,hB,Hb⟩ := selectedOrdinaryKineticOrder_enorm_le P
  obtain ⟨dc,C,hdc,hC,Hc⟩ := selectedNativeFirstSuccessor_kinetic_enorm_le P
  refine ⟨min db dc,lt_min hdb hdc,?_⟩
  intro i g hg D c v hv
  let Q := packet7C3Parameters D
  let F (L : ℝ) (r : ℕ) :=
    nativeKineticTestTwo c L (nativeCenteredLogCoefficient D g 1 L 0 0 0 r)
  let M (r : ℕ) := ENNReal.ofReal (Q.sqrtDisc * B * ‖g‖) * (2 : ℝ≥0∞)⁻¹ ^ r
  have hM : (∑' r, M r) ≠ ⊤ := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)
  have hDom : ∀ᶠ L in atTop, ∀ r, ‖F L (r+1)‖ₑ ≤ M r :=
    (Hb i g (hg.trans_le (min_le_left _ _))).mono fun _ h r => h r
  have hLim := tendsto_tsum_of_enorm_le_envelope (fun L r => F L (r+1)) v M hM hDom hv
  have hZero (L : ℝ) : F L 0 = 0 := by
    simp [F, nativeCenteredLogCoefficient, stepLogCoefficient, firstSourceOrdinaryLogCoefficient]
  have hRead : Tendsto (fun L : ℝ => nativeKineticTestTwo c L
      (gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g 1 L))
      atTop (𝓝 (∑' r, v r)) := by
    refine hLim.congr' ((Hc i g (hg.trans_le (min_le_right _ _))).mono fun L hL => ?_)
    have hSum : HasSum (F L) (nativeKineticTestTwo c L
        (gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g 1 L)) := hL.1
    exact hasSum_remove_zero_term (F L) _ hSum (hZero L)
  exact nativeStepRatio_succ_eq_of_kinetic_limit D g 0 _ hRead

private theorem auxiliaryVacuumLog_eventually_on_periodSide
    (D : AdaptedInfraredCutoffData) (g : ℝ) (bound : ℝ) (hbound : 0 < bound)
    (h : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N in atTop,
      finiteWindowFirstAuxiliaryVacuumLogSummable ⟨D,L,hL,N⟩ g) :
    ∀ᶠ L : {L : ℝ // bound ≤ L} in atTop, ∀ᶠ N in atTop,
      finiteWindowFirstAuxiliaryVacuumLogSummable ⟨D,L.val,hbound.trans_le L.property,N⟩ g := by
  let S := {L : ℝ // bound ≤ L}
  have hT : Tendsto (Subtype.val : S → ℝ) atTop atTop := by
    apply tendsto_atTop.mpr
    intro x
    let t : S := ⟨max bound x,le_max_left _ _⟩
    exact (eventually_ge_atTop t).mono fun _ h => (le_max_right _ _).trans h
  exact (hT.eventually h).mono fun L hL => hL (hbound.trans_le L.property)

/-- Absolute vacuum-log summability removes the conditional premise from
the physical cutoff and period convergence of the first absorbed ratio. -/
theorem selectedFiniteWindow_zAt_one_physicalLimits
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let S := {L : ℝ // max 1 (c/2)⁻¹ ≤ L}
      let w (L : S) (N : ℕ) : Window :=
        ⟨D,L.val,zero_lt_one.trans_le ((le_max_left _ _).trans L.property),N⟩
      ∃ Z : S → ℂ, ∃ z : ℂ,
        (∀ᶠ L in atTop, Tendsto (fun N => zAt (w L N) g 1) atTop (𝓝 (Z L))) ∧
        Tendsto Z atTop (𝓝 z) := by
  obtain ⟨a,ha,H⟩ := selectedFiniteWindow_zAt_one_physicalLimits_of_auxiliaryVacuum P
  obtain ⟨b,hb,J⟩ := selectedFiniteWindowFirstAuxiliaryVacuumLog_summable P
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro i g hg D c S w
  have hVac := auxiliaryVacuumLog_eventually_on_periodSide D g (max 1 (c/2)⁻¹)
    (zero_lt_one.trans_le (le_max_left _ _)) (J i g (hg.trans_le (min_le_right _ _)))
  exact H i g (hg.trans_le (min_le_left _ _)) hVac

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
