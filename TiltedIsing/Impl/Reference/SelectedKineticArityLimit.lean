-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedKineticInput
public import TiltedIsing.Impl.Reference.SelectedKineticWordLimit
import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticWordBound
import TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import all TiltedIsing.Impl.Reference.SelectedCenteredZeroArityLimit
import all TiltedIsing.Impl.Reference.FreeRun
import all TiltedIsing.Impl.RG.O4ReferenceR1Candidate
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellOrderSum
import Mathlib.Tactic

/-! # The signed first-shell thermodynamic kinetic orders -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem torusSteinerWeight_mono_exponent {I : Type*} [Fintype I] [Nonempty I]
    (T : ℝ) [Fact (0 < T)] {a b : ℝ} (h : a ≤ b) (y : I → ℝ × ℝ) :
    referenceUV_torusSteinerWeight T a y ≤ referenceUV_torusSteinerWeight T b y := by
  classical
  unfold referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight referenceUV_steinerWeight
  apply ENNReal.ofReal_le_ofReal
  have hs := referenceUV_steinerLength_nonneg
    (Finset.univ.image fun k => referenceUV_toSquareTorus T (y k))
    (Finset.image_nonempty.mpr Finset.univ_nonempty)
  gcongr

/-- The four-mode signed kinetic stencil has a plane limit at each
connected order of the actual first absorbed shell. The ordered sum
includes the compensated incoming kinetic words. -/
theorem selectedOrdinaryKineticArity_tendsto
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d : ℝ, 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        ∀ n : ℕ, ∃ v : ℂ, Tendsto (fun L : ℝ =>
          nativeKineticTestTwo c L (nativeCenteredLogCoefficient D g 1 L 0 0 0 (n+1)))
          atTop (𝓝 v) := by
  classical
  obtain ⟨A,B,κ₀,hA,hB,hκ₀,H⟩ := selectedOrdinaryKineticWord_le P
  obtain ⟨du,C,κ,hdu,hC,hκ,HU⟩ := selectedCenteredZeroInput_weightedMeasureLimit P A hA
  obtain ⟨dz,Cz,hdz,hCz,HZ⟩ := selectedNativeUV_kinetic_le P
  refine ⟨min du dz,lt_min hdu hdz,?_⟩
  intro i g hg D c n
  have hgU := hg.trans_le (min_le_left _ _)
  have hz := (HZ i g (hg.trans_le (min_le_right _ _))).2.1
  obtain ⟨U,V,hU,hV,hVar,hInput,hEnvelope⟩ := HU i g hgU
  letI finiteU (L : ℝ) (l : NativeCenteredZeroIndex) := hU L l
  letI finiteV (l : NativeCenteredZeroIndex) := hV l
  let Q := packet7C3Parameters D
  let t := c/2
  let T (L : ℝ) := t*L
  let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc))⁻¹
  let I := Fin (n+1) → NativeCenteredZeroIndex
  let η := min κ κ₀
  have hη : 0 ≤ η := le_min hκ.le hκ₀.le
  let ξ (l : NativeCenteredZeroIndex) := ENNReal.ofReal (C*‖g‖) * match l with
    | .inl p => (8 : ℝ≥0∞)⁻¹ ^ p.1.val * (2 : ℝ≥0∞)⁻¹ ^ p.2.1
    | .inr _ => 1
  let f := nativeCenteredZeroDegree
  have hPos (l : NativeCenteredZeroIndex) : 0 < f l := by
    cases l with
    | inl l => exact zero_lt_two.trans_le l.1.property.1
    | inr _ => exact zero_lt_two
  have hEven (l : NativeCenteredZeroIndex) : Even (f l) := by
    cases l with
    | inl l => exact l.1.property.2
    | inr _ => exact even_two
  letI slotNonempty (l : NativeCenteredZeroIndex) : Nonempty (Fin (f l) ⊕ Fin 0) :=
    ⟨.inl ⟨0,hPos l⟩⟩
  have hξ (l : NativeCenteredZeroIndex) : ξ l ≤ ENNReal.ofReal (C*‖g‖) := by
    apply mul_le_of_le_one_right'
    cases l with
    | inl l =>
      exact mul_le_one' (pow_le_one₀ (by simp) (by norm_num))
        (pow_le_one₀ (by simp) (by norm_num))
    | inr w => exact le_rfl
  have hSide : ∀ᶠ L : ℝ in atTop, 1 ≤ T L :=
    (tendsto_id.const_mul_atTop (half_pos (packet7Radius_pos D))).eventually_ge_atTop 1
  have hWeighted (L : ℝ) (hSide : 1 ≤ T L) (l : NativeCenteredZeroIndex) :
      letI : Fact (0 < T L) := ⟨zero_lt_one.trans_le hSide⟩
      ENNReal.ofReal (A^f l) * (∫⁻ y, referenceUV_torusSteinerWeight (T L) η y ∂(U L l).variation)
        ≤ ξ l := by
    letI : Fact (0 < T L) := ⟨zero_lt_one.trans_le hSide⟩
    refine (mul_le_mul' le_rfl ?_).trans (hEnvelope L hSide l)
    exact lintegral_mono (torusSteinerWeight_mono_exponent (T L) (min_le_left _ _))
  let F (L : ℝ) (p : I) := if hT : 0 < T L then
    letI : Fact (0 < T L) := ⟨hT⟩
    nativeOrdinaryKineticWord D g L 0 (fun j => nativeCenteredZeroColors (p j)) (fun j => U L (p j))
    else 0
  have hF (p : I) : ∃ v : ℂ, Tendsto (fun L => F L p) atTop (𝓝 v) := by
    refine tendsto_nativeOrdinaryKineticWord_of_variation_and_mass
      (fun j => hPos (p j)) (fun j => hEven (p j)) D g 0 hz
      (fun j => nativeCenteredZeroColors (p j)) (fun L j => U L (p j)) (fun j => V (p j))
      (fun j => hVar (p j)) (fun _ => C*‖g‖) (fun _ => mul_nonneg hC.le (norm_nonneg _)) ?_
    filter_upwards [hSide] with L hSide hT j
    letI : Fact (0 < T L) := ⟨hT⟩
    have he : 1 ≤ ENNReal.ofReal (A^f (p j)) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hA)
    calc
      _ ≤ ∫⁻ y, referenceUV_torusSteinerWeight (T L) η y ∂(U L (p j)).variation :=
        lintegral_mono (torusSteinerWeight_mono_exponent (T L) hη)
      _ ≤ _ := (le_mul_of_one_le_left' he).trans ((hWeighted L hSide (p j)).trans (hξ (p j)))
  let M (p : I) := (ENNReal.ofReal Q.sqrtDisc * ENNReal.ofReal ((n+1).factorial * B^n)) *
    ∏ j, ξ (p j)
  have hM : (∑' p, M p) ≠ ⊤ := by
    rw [show (∑' p, M p) = (ENNReal.ofReal Q.sqrtDisc * ENNReal.ofReal ((n+1).factorial * B^n)) *
      ∑' p : I, ∏ j, ξ (p j) from ENNReal.tsum_mul_left]
    rw [tsum_pi_product (fun _ : Fin (n+1) => ξ), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.pow_ne_top ((nativeCenteredZeroEnvelope_tsum_le _).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num))).ne)
  have hDom : ∀ᶠ L in atTop, ∀ p, ‖F L p‖ₑ ≤ M p := by
    filter_upwards [hSide,eventually_gt_atTop (0 : ℝ), eventually_nativeKineticModes D] with L hSide hL hmode
    intro p
    have hT : 0 < T L := zero_lt_one.trans_le hSide
    letI : Fact (0 < T L) := ⟨hT⟩
    have hp : ‖adaptedMode L (0,0)‖ ≤ c :=
      (norm_le_planeNorm _).trans ((Finset.mem_filter.mp (hmode (0,0) (by simp))).2.le)
    simp only [F,dite_eq_left hT]
    exact (H i g hL hz hp hmode (fun k => hPos (p k)) (fun k => hEven (p k))
      (fun k => nativeCenteredZeroColors (p k)) (fun k => U L (p k)) η hη (min_le_right _ _)).trans
        (mul_le_mul' le_rfl (Finset.prod_le_prod fun k _ => hWeighted L hSide (p k)))
  obtain ⟨v,hv⟩ := tendsto_tsum_of_enorm_bound F M hM hDom hF
  refine ⟨_, (hv.const_mul ((n+1).factorial : ℂ)⁻¹).congr' ?_⟩
  filter_upwards [hSide,eventually_gt_atTop (0 : ℝ), eventually_nativeKineticModes D] with L hSide hL hMode
  have hT : 0 < T L := zero_lt_one.trans_le hSide
  letI : Fact (0 < T L) := ⟨hT⟩
  let J := rescaleEven (1+nativeStepRatio D g 0)⁻¹
    (gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g L -
      nativeCenteredKinetic Q c L 0 (nativeStepRatio D g 0))
  obtain ⟨_,hAbs,hSigned⟩ := hInput L hL hSide
  have hsum := nativeCenteredPairedWords_stepLogCoefficient_hasSum_of_coordinates
    f c L (T L) a nativeCenteredZeroColors (U L) (nativeReceivingCovariance D g L 0)
    (nativeKineticTestTwo c L) J (n+1) hAbs hSigned
  have hEq (q : ℤ × ℤ) (hq : q ∈ ({(0,0),(0,-1),(-1,0),(-1,-1)} : Finset (ℤ × ℤ))) :=
    (nativeCenteredLogCoefficient_mode_eq_localizedKinetic D g 1 L 0 0 0 (n+1) q
      ((Finset.mem_filter.mp (hMode q hq)).2.le.trans_eq (by simp))).2
  have hK : nativeKineticTestTwo c L (nativeCenteredLogCoefficient D g 1 L 0 0 0 (n+1)) =
      nativeKineticTestTwo c L (stepLogCoefficient (nativeReceivingCovariance D g L 0) (substitute J) (n+1)) := by
    simp only [nativeKineticTestTwo, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply]
    rw [hEq (0,0) (by simp), hEq (0,-1) (by simp), hEq (-1,0) (by simp), hEq (-1,-1) (by simp)]
    simp only [J, zero_mul, add_zero, mul_one, gmt20NativePotential]
    rfl
  rw [hK, ← hsum.tsum_eq, ← tsum_mul_left]
  apply tsum_congr
  intro p
  rw [show F L p = nativeOrdinaryKineticWord D g L 0 (fun j => nativeCenteredZeroColors (p j))
    (fun j => U L (p j)) by simp only [F,dite_eq_left hT]]
  rfl

end TiltedIsing.Impl.Reference.Packet7R1
