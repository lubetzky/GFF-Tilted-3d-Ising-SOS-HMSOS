-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticWordBound
public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticWeightedInput
import TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import TiltedIsing.Impl.Reference.SelectedCenteredKinetic

import all TiltedIsing.Impl.Reference.SelectedCenteredConnected
import all TiltedIsing.Impl.RG.O4ReferenceR1Candidate
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniform
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellOrderSum
import Mathlib.Tactic

/-! # Geometric bounds on the actual first-shell kinetic orders -/

public section

open Filter MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- On a common disc, every positive connected order of the actual first-shell
kinetic stencil has a geometric bound, with the total incoming mass measured
after the kinetic subtraction and the single field division. -/
theorem selectedOrdinaryKineticOrder_enorm_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        ∀ᶠ L : ℝ in atTop, ∀ n : ℕ,
          ‖nativeKineticTestTwo c L (nativeCenteredLogCoefficient D g 1 L 0 0 0 (n+1))‖ₑ ≤
            ENNReal.ofReal ((packet7C3Parameters D).sqrtDisc * C * ‖g‖) * (2 : ℝ≥0∞)⁻¹ ^ n := by
  classical
  obtain ⟨A,B,κ₀,hA,hB,hκ₀,H⟩ := selectedOrdinaryKineticWord_le P
  obtain ⟨du,C,κ,hdu,hC,hκ,U,_,_,HU⟩ := selectedCenteredZeroInput_signedBudget P A
    (zero_lt_one.trans_le hA)
  obtain ⟨dz,Cz,hdz,hCz,HZ⟩ := selectedNativeUV_kinetic_le P
  let d := min (min du dz) ((2*B*C)⁻¹)
  have hd : 0 < d := lt_min (lt_min hdu hdz) (by positivity)
  refine ⟨d,C,hd,hC,?_⟩
  intro i g hg D c
  let t := c/2
  have ht : 0 < t := half_pos (packet7Radius_pos D)
  have hgU := hg.trans_le ((min_le_left _ _).trans (min_le_left du dz))
  have hgZ := hg.trans_le ((min_le_left _ _).trans (min_le_right du dz))
  have hSide : ∀ᶠ L : ℝ in atTop, 1 ≤ t*L := (tendsto_id.const_mul_atTop ht).eventually_ge_atTop 1
  filter_upwards [eventually_gt_atTop (0 : ℝ), hSide, eventually_nativeKineticModes D,
    eventually_selectedProbe_in_lowShell D 0] with L hL hSide hMode hmesh
  let T := t*L
  letI periodPositive : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
  let Q := packet7C3Parameters D
  let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc))⁻¹
  let z := nativeStepRatio D g 0
  let side : {T : ℝ // 1 ≤ T} := ⟨T,hSide⟩
  let w : Set.Icc (s.val / (4 * (1+b*s.val))) (1/2) := ⟨t,
    (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2⟩
  let V := nativeCenteredZeroMeasure z (g / (Q.discriminant : ℂ))
    (fun f hf β r => U f hf β w side r) (nativeCenteredC3KineticCoefficient Q t T 0 z a)
  let f := nativeCenteredZeroDegree
  let J := rescaleEven (1+z)⁻¹
    (gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g L -
      nativeCenteredKinetic Q c L 0 z)
  let M (l : NativeCenteredZeroIndex) :=
    ENNReal.ofReal (A^f l) * ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(V l).variation
  have hInput := (HU i g hgU).2 L hL hSide
  have hMass : (∑' l, M l) ≤ ENNReal.ofReal (C * ‖g‖) :=
    (nativeCenteredZeroMeasure_steinerMass_le T κ z _ _ _ A).trans hInput.2.2.1
  have hPos (l : NativeCenteredZeroIndex) : 0 < f l := by
    cases l with
    | inl l => exact zero_lt_two.trans_le l.1.property.1
    | inr _ => exact zero_lt_two
  have hEven (l : NativeCenteredZeroIndex) : Even (f l) := by
    cases l with
    | inl l => exact l.1.property.2
    | inr _ => exact even_two
  letI slotsNonempty (l : NativeCenteredZeroIndex) : Nonempty (Fin (f l) ⊕ Fin 0) :=
    ⟨.inl ⟨0,hPos l⟩⟩
  have finiteV (l : NativeCenteredZeroIndex) : IsFiniteMeasure (V l).variation := by
    refine ⟨?_⟩
    calc
      _ = ∫⁻ x, 1 ∂(V l).variation := lintegral_one.symm
      _ ≤ ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(V l).variation :=
        lintegral_mono (referenceUV_torusSteinerWeight_one_le T κ hκ.le)
      _ ≤ M l := le_mul_of_one_le_left' (by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hA))
      _ < ⊤ := ((ENNReal.le_tsum (f := M) l).trans hMass).trans_lt ENNReal.ofReal_lt_top
  letI vFinite (l : NativeCenteredZeroIndex) : IsFiniteMeasure (V l).variation := finiteV l
  obtain ⟨_,hAbs,hSigned⟩ := hInput.2.2.2.2 hA
  let η := min κ κ₀
  have hη : 0 ≤ η := le_min hκ.le hκ₀.le
  have hp : ‖adaptedMode L (0,0)‖ ≤ c := (norm_le_planeNorm _).trans (by simpa using hmesh)
  have hZ := (HZ i g hgZ).2.1
  intro n
  let W (p : Fin (n+1) → NativeCenteredZeroIndex) :=
    nativeOrdinaryKineticWord D g L 0 (fun k => nativeCenteredZeroColors (p k)) (fun k => V (p k))
  have hW (p : Fin (n+1) → NativeCenteredZeroIndex) :
      ‖W p‖ₑ ≤ (ENNReal.ofReal Q.sqrtDisc * ENNReal.ofReal ((n+1).factorial * B^n)) *
        ∏ k, M (p k) := by
    refine (H i g hL hZ hp hMode (fun k => hPos (p k)) (fun k => hEven (p k))
      (fun k => nativeCenteredZeroColors (p k)) (fun k => V (p k)) η hη (min_le_right _ _)).trans ?_
    refine mul_le_mul' le_rfl (Finset.prod_le_prod fun k _ => mul_le_mul' le_rfl ?_)
    apply lintegral_mono
    intro x
    unfold referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight referenceUV_steinerWeight
    apply ENNReal.ofReal_le_ofReal
    have hs := referenceUV_steinerLength_nonneg
      (Finset.univ.image fun k => referenceUV_toSquareTorus T (x k))
      (Finset.image_nonempty.mpr Finset.univ_nonempty)
    gcongr
    exact min_le_left κ κ₀
  have hsum := nativeCenteredPairedWords_stepLogCoefficient_hasSum_of_coordinates
    f c L T a nativeCenteredZeroColors V (nativeReceivingCovariance D g L 0)
    (nativeKineticTestTwo c L) J (n+1) hAbs hSigned
  have hEq : nativeKineticTestTwo c L (nativeCenteredLogCoefficient D g 1 L 0 0 0 (n+1)) =
      nativeKineticTestTwo c L (stepLogCoefficient (nativeReceivingCovariance D g L 0)
        (substitute J) (n+1)) := by
    have hm (q : ℤ × ℤ) (hq : q ∈ ({(0,0),(0,-1),(-1,0),(-1,-1)} : Finset (ℤ × ℤ))) :=
      (nativeCenteredLogCoefficient_mode_eq_localizedKinetic D g 1 L 0 0 0 (n+1) q
        ((Finset.mem_filter.mp (hMode q hq)).2.le.trans_eq (by simp))).2
    simp only [nativeKineticTestTwo, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply]
    rw [hm (0,0) (by simp), hm (0,-1) (by simp), hm (-1,0) (by simp), hm (-1,-1) (by simp)]
    simp only [J, zero_mul, add_zero, mul_one, gmt20NativePotential]
    rfl
  rw [hEq, ← hsum.tsum_eq]
  change ‖∑' p : Fin (n+1) → NativeCenteredZeroIndex, ((n+1).factorial : ℂ)⁻¹ * W p‖ₑ ≤ _
  have hfact : ENNReal.ofReal (((n+1).factorial : ℝ)⁻¹) *
      ENNReal.ofReal ((n+1).factorial : ℝ) = 1 := by
    have hp : (0 : ℝ) < (n+1).factorial := by positivity
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne', ENNReal.ofReal_one]
  have hBW : ENNReal.ofReal B * ENNReal.ofReal (C * ‖g‖) ≤ (2 : ℝ≥0∞)⁻¹ := by
    have hHalf : ENNReal.ofReal (1/2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [← ENNReal.ofReal_mul hB.le, ← hHalf]
    apply ENNReal.ofReal_le_ofReal
    have h : ‖g‖ < 1 / (2*B*C) := by
      rw [one_div]
      exact hg.trans_le (min_le_right _ _)
    have he := (lt_div_iff₀ (by positivity : 0 < 2*B*C)).mp h
    nlinarith only [he]
  calc
    _ ≤ ∑' p : Fin (n+1) → NativeCenteredZeroIndex, ‖((n+1).factorial : ℂ)⁻¹ * W p‖ₑ :=
      enorm_tsum_le_tsum_enorm
    _ ≤ ∑' p : Fin (n+1) → NativeCenteredZeroIndex,
        (ENNReal.ofReal Q.sqrtDisc * ENNReal.ofReal (B^n)) * ∏ k, M (p k) := by
      apply ENNReal.tsum_le_tsum
      intro p
      rw [enorm_mul, ← ofReal_norm, norm_inv, Complex.norm_natCast]
      refine (mul_le_mul' le_rfl (hW p)).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (n+1).factorial)]
      rw [show ∀ a b c d e : ℝ≥0∞, a * ((b * (c*d)) * e) = (a*c) * ((b*d)*e) from
        fun a b c d e => by ac_rfl, hfact, one_mul]
    _ ≤ (ENNReal.ofReal Q.sqrtDisc * ENNReal.ofReal (B^n)) *
        (ENNReal.ofReal (C*‖g‖))^(n+1) := by
      rw [ENNReal.tsum_mul_left, tsum_pi_product (fun _ : Fin (n+1) => M),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul' le_rfl (pow_le_pow_left' hMass _)
    _ ≤ _ := by
      rw [ENNReal.ofReal_pow hB.le, pow_succ']
      rw [show ∀ a b c : ℝ≥0∞, (a * b^n) * (c * c^n) = (a*c) * (b*c)^n from
        fun a b c => by rw [mul_pow]; ac_rfl]
      rw [← ENNReal.ofReal_mul Q.sqrtDisc_pos.le]
      rw [← mul_assoc Q.sqrtDisc C ‖g‖]
      exact mul_le_mul' le_rfl (pow_le_pow_left' hBW _)

/-- The absolute connected kinetic series is uniformly summable at large
period, with an order-one coupling bound in the undivided kinetic units. -/
theorem selectedOrdinaryKineticSeries_enorm_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        ∀ᶠ L : ℝ in atTop,
          let K (n : ℕ) := nativeKineticTestTwo c L (nativeCenteredLogCoefficient D g 1 L 0 0 0 n)
          Summable (fun n => ‖K n‖) ∧
            (∑' n, ‖K n‖ₑ) ≤ ENNReal.ofReal ((packet7C3Parameters D).sqrtDisc * C * ‖g‖) := by
  obtain ⟨d,C,hd,hC,H⟩ := selectedOrdinaryKineticOrder_enorm_le P
  refine ⟨d,2*C,hd,by positivity,?_⟩
  intro i g hg D c
  filter_upwards [H i g hg] with L hL K
  have h0 : K 0 = 0 := by
    simp [K, nativeCenteredLogCoefficient, stepLogCoefficient, firstSourceOrdinaryLogCoefficient]
  have hsum : (∑' n, ‖K n‖ₑ) ≤ ENNReal.ofReal ((packet7C3Parameters D).sqrtDisc * (2*C) * ‖g‖) := by
    rw [tsum_eq_zero_add' ENNReal.summable, h0, enorm_zero, zero_add]
    refine (ENNReal.tsum_le_tsum hL).trans_eq ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by positivity [(packet7C3Parameters D).sqrtDisc_pos])]
    congr 1
    ring
  exact ⟨tsum_enorm_ne_top_iff_summable_norm.mp (hsum.trans_lt ENNReal.ofReal_lt_top).ne, hsum⟩

end TiltedIsing.Impl.Reference.Packet7R1
