-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryDepthOneSeries
public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticFromInput
import all TiltedIsing.Impl.Reference.SelectedCenteredScaledReadout
import all TiltedIsing.Impl.Reference.SelectedKineticArityLimit
import Mathlib.Tactic

/-! # The actual depth-two kinetic ratio on the selected native run -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The weighted prepared first successor gives the second native kinetic
limit and its receiving vacuum guard on a common complex disc. -/
theorem selectedNativeSecondSuccessor_kinetic_limit
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
        let D := packet7C3SelectedChart P i
        let Q := packet7C3Parameters D
        let c := packet7InitialRadius D
        ‖nativeStepRatio D g 2‖ ≤ C*‖g‖ ∧ ‖nativeStepRatio D g 2‖ ≤ 1/2 ∧
        (∀ᶠ L : ℝ in atTop, nativeReceivingVacuum D g L 1 ≠ 0) ∧
        ∃ v : ℂ, Tendsto (fun L => nativeKineticTestTwo c L
          (gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g 2 L)) atTop (𝓝 v) := by
  obtain ⟨θ,A,κ₀,hθ,hA,hκ₀,H⟩ := selectedOrdinaryKineticSuccessor_of_weightedInput P
  obtain ⟨d,C,κ₁,hd,hC,hκ₁,H₁⟩ := selectedOrdinaryFirstInput_engineeringSeries P A hA
  obtain ⟨du,hdu,HU⟩ := selectedCenteredUV_eventually_ne_zero P
  let κ := min κ₀ κ₁
  let B := 2*C
  refine ⟨min (min d du) (min (2*θ*C)⁻¹ (2*B)⁻¹), B,
    lt_min (lt_min hd hdu) (lt_min (by positivity) (by positivity)),by positivity,?_⟩
  intro i g hg D Q c
  simp only [lt_min_iff] at hg
  obtain ⟨hz,_,I,f,hf,β,U,V,hU,hV,E,hLim,hE,hData⟩ := H₁ i g hg.1.1
  letI finiteInput := hU
  letI finitePlane := hV
  have hSmall : ENNReal.ofReal θ * (∑' l, E l) ≤ (2 : ℝ≥0∞)⁻¹ := by
    refine (mul_le_mul' le_rfl hE).trans ?_
    rw [← ENNReal.ofReal_mul hθ.le, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have h := hg.2.1
    rw [inv_eq_one_div,lt_div_iff₀ (by positivity : 0 < 2*θ*C)] at h
    rw [show (2 : ℝ)⁻¹ = 1/2 by ring]
    nlinarith only [h]
  have hReady := H i g 1 hz κ (le_min hκ₀.le hκ₁.le) (min_le_left _ _)
    f (fun l => (hf l).1) (fun l => (hf l).2) β U V hLim E
    (hE.trans_lt ENNReal.ofReal_lt_top).ne hSmall
  specialize hReady ?_ ?_
  · as_aux_lemma =>
    filter_upwards [hData] with L hL hT
    let hPeriod : Fact (0 < c/2*L) := ⟨hT⟩
    let hHalfPeriod : Fact (0 < (1/2 : ℝ)*(c/2*L)) := ⟨mul_pos (by norm_num) hT⟩
    obtain ⟨_,hM,hMask⟩ := hL hT
    refine ⟨?_,?_⟩
    · intro l
      let : Nonempty (Fin (f l) ⊕ Fin 0) := ⟨.inl ⟨0,(hf l).1⟩⟩
      have hRadius : ((2 : ℝ)^(1 : ℕ))⁻¹ = 1/2 := by norm_num
      have hWeight (x : (Fin (f l) ⊕ Fin 0) → ℝ × ℝ) :
          referenceUV_torusSteinerWeight ((1/2 : ℝ)*(c/2*L)) κ (fun k => (1/2 : ℝ) • x k) ≤
            referenceUV_torusSteinerWeight ((1/2 : ℝ)*(c/2*L)) κ₁ (fun k => (1/2 : ℝ) • x k) :=
        torusSteinerWeight_mono_exponent _ (min_le_right _ _) _
      have hBound := (mul_le_mul' (a := ENNReal.ofReal (A^(f l) * (Real.sqrt (1/2))^(f l) / (1/2)^2))
        le_rfl (lintegral_mono (μ := (U L l).variation) hWeight)).trans (hM l)
      simpa only [hRadius] using hBound
    · exact hMask
  · let t := c/2
    have ht : 0 < t := half_pos (packet7Radius_pos D)
    filter_upwards [HU i g hg.1.2, hData, eventually_gt_atTop (0 : ℝ)] with L hUV hL hPos
    refine ⟨hUV,fun k hk => ?_⟩
    have he : k = 0 := by omega
    subst k
    exact (hL (mul_pos ht hPos)).1
  obtain ⟨hVac,v,hv,hNorm⟩ := hReady
  have hb : ‖nativeStepRatio D g 2‖ ≤ B*‖g‖ := by
    have h := hNorm.trans (mul_le_mul' le_rfl hE)
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ofReal_norm] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (by simpa only [B,mul_assoc] using h)
  refine ⟨hb,hb.trans ?_,hVac,v,hv⟩
  have h := hg.2.2
  rw [inv_eq_one_div,lt_div_iff₀ (by positivity : 0 < 2*B)] at h
  nlinarith only [h]

end TiltedIsing.Impl.Reference.Packet7R1
