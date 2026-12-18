-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryScaledOrders
public import TiltedIsing.Impl.Reference.SelectedKineticInput
import TiltedIsing.Impl.Reference.SelectedCenteredZeroEnvelope
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedSeries
import all TiltedIsing.Impl.Reference.SelectedKineticArityLimit
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellOrderSum
import Mathlib.Tactic

/-! # One common finite-period envelope for individual first-shell words -/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- For the actual first native receiving shell, the paired UV input supplies a
cutoff-independent majorant of each retained word. The sum of those majorants
is linear in the bare coupling. The words are the signed connected terms
before the succeeding preparation and converge individually in variation. -/
theorem selectedOrdinaryFirstShell_wordEnvelope
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (a : ℝ) (ha : 1 ≤ a) :
    ∃ d C κ : ℝ, 0 < d ∧ 0 < C ∧ 0 < κ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let t := c/2
        let Q := packet7C3Parameters D
        let A : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
        let I n := Fin (n+1) → NativeCenteredZeroIndex
        let K (n : ℕ) (p : I n) := ∀ l, Finset (Fin (nativeCenteredZeroDegree (p l)))
        ∃ (f : ∀ n p, K n p → ℕ) (β : ∀ n p k, Fin (f n p k) → Bool × Bool)
          (ν : ℝ → ∀ n p k, VectorMeasure ((Fin (f n p k) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          (νplane : ∀ n p k, VectorMeasure ((Fin (f n p k) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          (E : ∀ n p, K n p → ℝ≥0∞),
          (∀ n p k, ¬ Even (f n p k) → (∀ L, ν L n p k = 0) ∧ νplane n p k = 0) ∧
          (∀ L n p k, IsFiniteMeasure (ν L n p k).variation) ∧
          (∀ n p k, IsFiniteMeasure (νplane n p k).variation ∧
            Tendsto (fun L => VectorMeasure.etvDist (ν L n p k) (νplane n p k)) atTop (𝓝 0)) ∧
          (∑' n, ∑' p, ∑ k, E n p k) ≤ ENNReal.ofReal (C * ‖g‖) ∧
          ∀ᶠ L : ℝ in atTop, ∀ hSide : 1 ≤ t*L,
            let T := t*L
            letI : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
            (∀ n p k, ENNReal.ofReal (a^(f n p k)) *
              (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(ν L n p k).variation) ≤ E n p k) ∧
            ∀ (read : Alg (irDim c L) →ₗ[ℂ] ℂ), read 1 = 0 →
              (∀ Y, read (nativeReceivingLowModeProjection c L 0 Y) = read Y) →
              let test := nativeCenteredRetainedRead c L T A read
              (∀ k γ (y : Fin k → ℝ × ℝ) w, test k γ (fun l => y l + w) = test k γ y) →
              let X := gmt20NativeShellInput Q c L (nativeStepRatio D g 0)
                (gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g 0 L)
              ∀ n, HasSum (fun p => (T : ℂ)^2 * ∑ k, ∫ᵛ y, test (f n p k) (β n p k) (y ∘ Sum.inl)
                ∂[ContinuousLinearMap.mul ℝ ℂ; ν L n p k])
                (read (stepLogCoefficient (nativeReceivingCovariance D g L 0) (substitute X) (n+1))) := by
  obtain ⟨θ,Γ,κ₀,hθ,hΓ,hκ₀,H⟩ := selectedOrdinaryScaledOrders_of_weightedInput P
  let ρ := a + 4 * Real.sqrt Γ
  have hρ : 1 ≤ ρ := ha.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨d,C,κ₁,hd,hC,hκ₁,H₀⟩ := selectedCenteredZeroInput_weightedMeasureLimit P ρ hρ
  obtain ⟨dz,_,hdz,_,hz⟩ := selectedNativeUV_kinetic_le P
  let κ := min κ₀ κ₁
  refine ⟨min d (min dz ((12*θ*C)⁻¹)),12*C,κ,lt_min hd (lt_min hdz (by positivity)),
    by positivity,lt_min hκ₀ hκ₁,?_⟩
  intro i g hg D c t Q A I K
  have hg₀ := hg.trans_le (min_le_left _ _)
  have hgz := hg.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hratio : ‖nativeStepRatio D g 0‖ ≤ 1/2 := (hz i g hgz).2.1
  obtain ⟨U,V,hU,hV,hUV,hReconstruct,hEnvelope⟩ := H₀ i g hg₀
  let finU (L : ℝ) (l : NativeCenteredZeroIndex) := hU L l
  let finV (l : NativeCenteredZeroIndex) := hV l
  let f₀ := nativeCenteredZeroDegree
  let β₀ := nativeCenteredZeroColors
  have hf₀ (l : NativeCenteredZeroIndex) : Even (f₀ l) := by
    cases l with
    | inl p => exact p.1.property.2
    | inr w => change Even 2; decide
  let e (l : NativeCenteredZeroIndex) := ENNReal.ofReal (C*‖g‖) * match l with
    | .inl p => (8 : ℝ≥0∞)⁻¹ ^ p.1.val * (2 : ℝ≥0∞)⁻¹ ^ p.2.1
    | .inr _ => 1
  let M := ENNReal.ofReal (6*C*‖g‖)
  have hM : (∑' l, e l) ≤ M := by
    refine (nativeCenteredZeroEnvelope_tsum_le (C*‖g‖)).trans_eq ?_
    rw [← show ENNReal.ofReal (6 : ℝ) = 6 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hsmall : ENNReal.ofReal θ * M ≤ (2 : ℝ≥0∞)⁻¹ := by
    dsimp only [M]
    rw [← ENNReal.ofReal_mul hθ.le, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have hh := hg.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [inv_eq_one_div, lt_div_iff₀ (by positivity : 0 < 12*θ*C)] at hh
    rw [show (2 : ℝ)⁻¹ = 1/2 by ring]
    nlinarith only [hh]
  have hOrder n := H i g 0 hratio κ (le_min hκ₀.le hκ₁.le) (min_le_left _ _)
    f₀ hf₀ β₀ U V hUV a ρ (zero_le_one.trans ha) le_rfl e n
  choose f β ν νplane E _ hOdd hFin hPlane hE hTest using hOrder
  refine ⟨f,β,fun L n => ν n L,νplane,E,hOdd,fun L n => hFin n L,hPlane,?_,?_⟩
  · calc
      _ ≤ ∑' n : ℕ, ENNReal.ofReal θ ^ n * M^(n+1) := by
        apply ENNReal.tsum_le_tsum
        intro n
        refine (ENNReal.tsum_le_tsum (hE n)).trans ?_
        simp only [pow_zero, inv_one, one_pow, ENNReal.ofReal_one, one_mul,
          ENNReal.tsum_mul_left, tsum_pi_product (fun _ : Fin (n+1) => e),
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact mul_le_mul' le_rfl (pow_le_pow_left' hM _)
      _ = ∑' n : ℕ, M * (ENNReal.ofReal θ * M)^n := by
        congr 1
        funext n
        rw [mul_pow, pow_succ M]
        ac_rfl
      _ ≤ ∑' n : ℕ, M * ((2 : ℝ≥0∞)⁻¹)^n :=
        ENNReal.tsum_le_tsum fun n => mul_le_mul' le_rfl (pow_le_pow_left' hsmall _)
      _ = _ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
        dsimp only [M]
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  have hp : ∀ᶠ L : ℝ in atTop, ‖adaptedMode L (0,0)‖ ≤ c :=
    (eventually_zeroMode_mem D).mono fun L hL =>
      (norm_le_planeNorm _).trans ((Finset.mem_filter.mp hL).2.le)
  filter_upwards [hp, eventually_gt_atTop (0 : ℝ)] with L hMode hL
  intro hSide T
  let posT : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
  have hEnv (l : NativeCenteredZeroIndex) :
      ENNReal.ofReal (ρ^f₀ l) * (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(U L l).variation) ≤ e l := by
    have hf : 0 < f₀ l := by
      cases l with
      | inl p => exact zero_lt_two.trans_le p.1.property.1
      | inr w => exact Nat.zero_lt_succ 1
    let : Nonempty (Fin (f₀ l) ⊕ Fin 0) := ⟨.inl ⟨0,hf⟩⟩
    exact (mul_le_mul' le_rfl
      (lintegral_mono (torusSteinerWeight_mono_exponent T (min_le_right _ _)))).trans
        (hEnvelope L hSide l)
  have hData n := hTest n L hL (by simpa only [pow_zero, inv_one, mul_one] using hMode)
    (by simpa only [pow_zero, inv_one, Real.sqrt_one, one_pow, mul_one, one_mul, div_one, one_smul] using hEnv)
  refine ⟨fun n p k => ?_,?_⟩
  · simpa only [pow_zero, inv_one, Real.sqrt_one, one_pow, mul_one, one_mul, one_smul] using (hData n).1 p k
  · intro read hr hlow test htrans X n
    obtain ⟨_,hCoord,hSum⟩ := hReconstruct L hL hSide
    exact (hData n).2.2 (nativeCenteredPositionInput D g L 0) rfl hCoord hSum read hr hlow htrans

end TiltedIsing.Impl.Reference.Packet7R1
