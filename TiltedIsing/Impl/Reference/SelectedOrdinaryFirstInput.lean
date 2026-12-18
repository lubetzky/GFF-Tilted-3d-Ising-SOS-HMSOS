-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinarySuccessor
import TiltedIsing.Impl.Reference.SelectedFirstCenteredReadout
import TiltedIsing.Impl.Reference.SelectedUVStart
import all TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

/-! # The signed coefficients entering the second selected native shell -/

public section

open Filter

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open GMT20Parameters TwoBlock

/-- The ordinary input at depth one, on a disc chosen before the chart,
has the signed connected shell-zero coefficients with the actual depth-one
kinetic subtraction and its corresponding field division. The UV and
shell-zero vacuum and the depth-one divisor are guarded on this disc. -/
theorem selectedOrdinaryFirstInput_coord_hasSum
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d : ℝ, 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let Q := packet7C3Parameters D
        let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g
        let z := nativeStepRatio D g 1
        let K (L : ℝ) := localQuadratic c L (fun _ => 0) (fun w =>
          (z * Complex.I * Q.sqrtDisc, -z * ((w : ℤ) : ℂ) * Q.sqrtDisc))
        ‖z‖ ≤ 1/2 ∧ nativeDivisor D g 1 ≠ 0 ∧
        ∀ᶠ L : ℝ in atTop,
          nativeReceivingVacuum D g L 0 ≠ 0 ∧
          ∀ u : Finset (Fin (4*irDim c L)), u.Nonempty →
            let a n := (1+z)⁻¹ ^ (u.card/2) *
              ((basis _).coord u (nativeCenteredLogCoefficient D g 1 L 0 0 0 (n+1)) -
                if n = 0 then (basis _).coord u (K L) else 0)
            Summable (fun n => ‖a n‖) ∧
            HasSum a ((basis _).coord u (gmt20NativeShellInput Q c L z (V 1 L))) := by
  obtain ⟨du,hdu,L₀,Hu⟩ := selectedNativeUV_vacuum_eventually_ne_zero P
  obtain ⟨dv,_,_,hdv,_,_,Hv⟩ := selectedCenteredZeroLog_vacuum_summable P
  obtain ⟨dk,C,hdk,hC,Hk⟩ := selectedNativeFirstSuccessor_kinetic_limit P
  refine ⟨min (min du dv) (min dk (2*C)⁻¹),
    lt_min (lt_min hdu hdv) (lt_min hdk (by positivity)), ?_⟩
  intro i g hg D c Q V z K
  simp only [lt_min_iff] at hg
  obtain ⟨⟨hgu,hgv⟩,hgk,hsmall⟩ := hg
  obtain ⟨_,_,hz⟩ := Hk i g hgk
  have hzHalf : ‖z‖ ≤ 1/2 := hz.trans (by
    rw [inv_eq_one_div] at hsmall
    have h := (lt_div_iff₀ (show 0 < 2*C by positivity)).mp hsmall
    nlinarith only [h])
  have hd : nativeDivisor D g 1 ≠ 0 := by
    change (1 : ℂ) + z ≠ 0
    intro he
    have h : z = -1 := by linear_combination he
    rw [h, norm_neg, norm_one] at hzHalf
    norm_num at hzHalf
  refine ⟨hzHalf,hd,?_⟩
  have ht : 0 < c/2 := half_pos (packet7Radius_pos D)
  have hSide : ∀ᶠ L : ℝ in atTop, 1 ≤ c/2*L :=
    (tendsto_id.const_mul_atTop ht).eventually_ge_atTop 1
  filter_upwards [eventually_ge_atTop L₀, eventually_gt_atTop (0 : ℝ),
    eventually_zeroMode_mem D, hSide] with L hL₀ hL hn hSide
  obtain ⟨_,hLog,_⟩ := Hv i g 1 hgv hL 0 0 hSide hn (by simp)
  have h := nativeOrdinarySuccessor_coord_hasSum_of_vacuumLog D g L 0
    (Hu i g hgu.le L hL₀) (by simp)
  simp only [nativeCenteredLogCoefficient, zero_mul, add_zero, mul_one] at hLog ⊢
  exact h hLog

end TiltedIsing.Impl.Reference.Packet7R1
