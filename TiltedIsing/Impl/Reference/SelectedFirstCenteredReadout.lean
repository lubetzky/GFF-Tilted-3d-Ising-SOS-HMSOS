-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredZeroReadoutLimit
public import TiltedIsing.Impl.Reference.SelectedKineticArityLimit
public import TiltedIsing.Impl.Reference.SelectedKineticSuccessor
import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticArity
import all TiltedIsing.Impl.Reference.SelectedCenteredZeroArityLimit
import Mathlib.Tactic

/-! # The selected continuum centered readout at the first shell -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open GMT20Parameters TwoBlock

/-- The actual first native successor has a signed kinetic plane limit.
Its kinetic ratio is bounded by the coupling on a chart-uniform disc. -/
theorem selectedNativeFirstSuccessor_kinetic_limit
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let Q := packet7C3Parameters D
        ∃ v : ℂ,
          Tendsto (fun L : ℝ => nativeKineticTestTwo c L
            (gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g 1 L)) atTop (𝓝 v) ∧
          ‖nativeStepRatio D g 1‖ ≤ C * ‖g‖ := by
  obtain ⟨da,hda,Ha⟩ := selectedOrdinaryKineticArity_tendsto P
  obtain ⟨db,B,hdb,hB,Hb⟩ := selectedOrdinaryKineticOrder_enorm_le P
  obtain ⟨dc,C,hdc,hC,Hc⟩ := selectedNativeFirstSuccessor_kinetic_enorm_le P
  refine ⟨min da (min db dc),C,lt_min hda (lt_min hdb hdc),hC,?_⟩
  intro i g hg D c Q
  simp only [lt_min_iff] at hg
  obtain ⟨hga,hgb,hgc⟩ := hg
  let F (L : ℝ) (n : ℕ) := nativeKineticTestTwo c L (nativeCenteredLogCoefficient D g 1 L 0 0 0 n)
  let M : ℕ → ℝ≥0∞
    | 0 => 0
    | n+1 => ENNReal.ofReal (Q.sqrtDisc * B * ‖g‖) * (2 : ℝ≥0∞)⁻¹ ^ n
  have h0 (L : ℝ) : F L 0 = 0 := by
    simp [F, nativeCenteredLogCoefficient, stepLogCoefficient, firstSourceOrdinaryLogCoefficient]
  have hM : (∑' n, M n) ≠ ⊤ := by
    rw [tsum_eq_zero_add' ENNReal.summable]
    simp only [M, zero_add, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)
  have hBound : ∀ᶠ L in atTop, ∀ n, ‖F L n‖ₑ ≤ M n :=
    (Hb i g hgb).mono fun L hL n => by
      cases n with
      | zero => rw [h0, enorm_zero]
      | succ n => exact hL n
  have hLim (n : ℕ) : ∃ v, Tendsto (fun L => F L n) atTop (𝓝 v) := by
    cases n with
    | zero => exact ⟨0,tendsto_const_nhds.congr fun L => (h0 L).symm⟩
    | succ n => exact Ha i g hga n
  obtain ⟨v,hv⟩ := tendsto_tsum_of_enorm_bound F M hM hBound hLim
  have ht : Tendsto (fun L : ℝ => nativeKineticTestTwo c L
      (gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g 1 L)) atTop (𝓝 v) :=
    hv.congr' ((Hc i g hgc).mono fun L hL => hL.1.tsum_eq)
  refine ⟨v,ht,?_⟩
  have hn : ‖v‖ ≤ Q.sqrtDisc * C * ‖g‖ := le_of_tendsto ht.norm
    ((Hc i g hgc).mono fun L hL => (ENNReal.ofReal_le_ofReal_iff (by positivity [Q.sqrtDisc_pos])).mp
      (by simpa only [ofReal_norm] using hL.2))
  rw [show (1 : ℕ) = 0+1 by rfl, nativeStepRatio_succ_eq_of_kinetic_limit D g 0 v ht,
    norm_div, norm_neg, Complex.norm_of_nonneg Q.sqrtDisc_pos.le, div_le_iff₀ Q.sqrtDisc_pos]
  exact hn.trans_eq (by ring)

/-- The selected centered readout target at shell zero, with the signed
plane limit and its first moment on a uniform complex disc
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem selectedCenteredZeroReadout
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d A κ : ℝ, 0 < d ∧ 0 < A ∧ 0 < κ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (w : ℤˣ) (g : ℂ),
      ‖g‖ < d → ∀ x : (ℝ × ℝ) × (ℝ × ℝ),
      let D := packet7C3SelectedChart P i
      let X L := nativeReceivingBilinear D g w L 0 (VectorMeasure.dirac x 1)
      let V L := X L - (nativeOutgoingProbe D g w L 0 (X L)) • nativeSourceUnit D g w L 0
      ∃ v : ℂ, Tendsto (fun L : ℝ => nativeOutgoingProbe D g w L 1
          (nativeInteractionInsertion D g L 0 (V L))) atTop (𝓝 v) ∧
        ‖v‖ₑ ≤ ENNReal.ofReal (A * ‖g‖ * (‖x.1‖ + ‖x.2‖)) * continuumSourceJetWeight κ 1 x := by
  obtain ⟨dr,A,κ,hdr,hA,hκ,H⟩ := selectedCenteredZeroReadout_limit P
  obtain ⟨dk,C,hdk,hC,K⟩ := selectedNativeFirstSuccessor_kinetic_limit P
  refine ⟨min dr (min dk ((2*C)⁻¹)), 2*A, κ,
    lt_min hdr (lt_min hdk (by positivity)), by positivity, hκ, ?_⟩
  intro i w g hg x D X V
  simp only [lt_min_iff] at hg
  obtain ⟨hr,hk,hsmall⟩ := hg
  obtain ⟨_,_,hz⟩ := K i g hk
  have hzHalf : ‖nativeStepRatio D g 1‖ ≤ 1/2 := hz.trans (by
    have h := (lt_div_iff₀ (by positivity : 0 < 2*C)).mp
      (by simpa only [one_div] using hsmall : ‖g‖ < 1/(2*C))
    nlinarith only [h])
  have hnorm : 1/2 ≤ ‖nativeDivisor D g 1‖ := by
    change 1/2 ≤ ‖1 + nativeStepRatio D g 1‖
    have h := norm_sub_le (1 + nativeStepRatio D g 1) (nativeStepRatio D g 1)
    rw [add_sub_cancel_right,norm_one] at h
    linarith
  have hCarry : ‖nativeCarry D 0 g‖ ≤ 2 := by
    rw [nativeCarry,norm_inv,inv_le_iff_one_le_mul₀ (by linarith : 0 < ‖nativeDivisor D g 1‖)]
    linarith
  obtain ⟨v,hv,hb⟩ := H i w g hr x
  refine ⟨v,hv,hb.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)⟩
  simpa only [mul_comm 2 A] using
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCarry hA.le)
      (norm_nonneg g)) (add_nonneg (norm_nonneg x.1) (norm_nonneg x.2))

end TiltedIsing.Impl.Reference.Packet7R1
