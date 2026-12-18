-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinarySubsetPlane
public import TiltedIsing.Impl.Reference.SelectedOrdinaryLowModes
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.SelectedOrdinarySuccessorMass
import TiltedIsing.Impl.Reference.SelectedCenteredZeroEnvelope
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellOrderSum
import all TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

/-! # Weighted plane coefficients of the nonlinear first native shell -/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- At each positive connected order of the first native shell, the
actual signed finite coefficients have a plane limit in variation for
every ordered tuple and retained subset. The weighted unary term is
linear in the coupling. Orders two and higher have a quadratic
geometric majorant. The finite kernel
identity uses the incoming low-mode projection and the original Haar
normalization. -/
theorem selectedOrdinaryFirstShell_weightedPlaneOrders
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (a : ℝ) (ha : 1 ≤ a) :
    ∃ δ C₁ C₂ κ : ℝ, 0 < δ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < κ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < δ →
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let t := c/2
        let Q := packet7C3Parameters D
        let A : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
        ∀ n : ℕ,
          let I := Fin (n+1) → NativeCenteredZeroIndex
          let K (p : I) := ∀ l, Finset (Fin (nativeCenteredZeroDegree (p l)))
          ∃ (f : ∀ p : I, K p → ℕ) (β : ∀ (p : I) (k : K p), Fin (f p k) → Bool × Bool)
            (ν : ℝ → ∀ (p : I) (k : K p), VectorMeasure ((Fin (f p k) ⊕ Fin 0) → ℝ × ℝ) ℂ)
            (νplane : ∀ (p : I) (k : K p), VectorMeasure ((Fin (f p k) ⊕ Fin 0) → ℝ × ℝ) ℂ)
            (E : I → ℝ≥0∞),
            (∀ L p k, IsFiniteMeasure (ν L p k).variation) ∧
            (∀ p k, IsFiniteMeasure (νplane p k).variation) ∧
            (∀ p k, Tendsto (fun L => VectorMeasure.etvDist (ν L p k) (νplane p k)) atTop (𝓝 0)) ∧
            (∑' p, E p) ≤ (if n = 0 then ENNReal.ofReal (C₁ * ‖g‖)
                else ENNReal.ofReal (C₂ * ‖g‖^2) * (2 : ℝ≥0∞)⁻¹ ^ (n-1)) ∧
            ∀ (L : ℝ), 0 < L → ∀ (hSide : 1 ≤ t*L), ‖adaptedMode L (0,0)‖ ≤ c →
            let T := t*L
            letI : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
            (∀ p, (∑ k, ENNReal.ofReal (a^(f p k)) *
              (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(ν L p k).variation)) ≤ E p) ∧
            ∀ (read : Alg (irDim c L) →ₗ[ℂ] ℂ), read 1 = 0 →
              (∀ Y, read (nativeReceivingLowModeProjection c L 0 Y) = read Y) →
              let test := nativeCenteredRetainedRead c L T A read
              (∀ k γ (y : Fin k → ℝ × ℝ) z, test k γ (fun l => y l + z) = test k γ y) →
              let X := gmt20NativeShellInput Q c L (nativeStepRatio D g 0)
                (gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g 0 L)
              HasSum (fun p => (T : ℂ)^2 * ∑ k, ∫ᵛ y, test (f p k) (β p k) (y ∘ Sum.inl)
                ∂[ContinuousLinearMap.mul ℝ ℂ; ν L p k])
                (read (stepLogCoefficient (nativeReceivingCovariance D g L 0) (substitute X) (n+1))) := by
  classical
  obtain ⟨B, Γ, κ₀, hB, hΓ, hκ₀, hSubsets⟩ := selectedOrdinaryFirstShell_weightedSubsetPlane P
  let θ := B/Γ
  have hθ : 0 < θ := div_pos hB (zero_lt_one.trans_le hΓ)
  let ρ := a + 4*Real.sqrt Γ
  have hρ : 1 ≤ ρ := ha.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨d,C,κ₁,hd,hC,hκ₁,hU⟩ := selectedCenteredZeroInput_weightedMeasureLimit P ρ hρ
  obtain ⟨dz,_,hdz,_,hz⟩ := selectedNativeUV_kinetic_le P
  let κ := min κ₀ κ₁
  let δ := min (min d dz) (2*θ*(6*C))⁻¹
  refine ⟨δ, 6*C, θ*(6*C)^2, κ, lt_min (lt_min hd hdz) (by positivity), by positivity,
    by positivity, lt_min hκ₀ hκ₁, ?_⟩
  intro i g hg D c t Q A n I K
  have hgd := hg.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hgz := hg.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hratio : ‖nativeStepRatio D g 0‖ ≤ 1/2 := (hz i g hgz).2.1
  obtain ⟨U,V,hUfinite,hVfinite,hUV,hReconstruct,hEnvelope⟩ := hU i g hgd
  let finiteCoefficients (L : ℝ) (l : NativeCenteredZeroIndex) : IsFiniteMeasure (U L l).variation :=
    hUfinite L l
  let finitePlane (l : NativeCenteredZeroIndex) : IsFiniteMeasure (V l).variation := hVfinite l
  let f₀ := nativeCenteredZeroDegree
  let β₀ := nativeCenteredZeroColors
  have hEven (l : NativeCenteredZeroIndex) : Even (f₀ l) := by
    cases l with
    | inl l => exact l.1.property.2
    | inr l => change Even 2; decide
  have hSub (p : I) := hSubsets i g hratio κ (le_of_lt (lt_min hκ₀ hκ₁))
    (min_le_left _ _) (f₀ ∘ p) (fun k => hEven (p k))
    (fun k => β₀ (p k)) 0 (fun L k => U L (p k)) (fun k => V (p k)) (fun k => hUV (p k))
  choose f β ν νplane _ hν hνplane hLim hWeights using hSub
  let α := (((n+1).factorial : ℝ)⁻¹)
  let η : ℝ := if n = 0 then 1 else ((n-1).factorial : ℝ) / 4^(n+1) * θ^n
  let e (l : NativeCenteredZeroIndex) := ENNReal.ofReal (C*‖g‖) * match l with
    | .inl p => (8 : ℝ≥0∞)⁻¹ ^ p.1.val * (2 : ℝ≥0∞)⁻¹ ^ p.2.1
    | .inr _ => 1
  let E (p : I) := ENNReal.ofReal θ ^ n * ∏ k, e (p k)
  have hMass : (∑' l, e l) ≤ ENNReal.ofReal (6*C*‖g‖) := by
    refine (nativeCenteredZeroEnvelope_tsum_le (C*‖g‖)).trans_eq ?_
    rw [← show ENNReal.ofReal (6 : ℝ) = 6 by norm_num, ← ENNReal.ofReal_mul (by positivity : 0 ≤ C*‖g‖)]
    congr 1
    ring
  have hsmall : ENNReal.ofReal θ * ENNReal.ofReal (6*C*‖g‖) ≤ (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_mul hθ.le, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have hh := hg.trans_le (min_le_right _ _)
    rw [inv_eq_one_div, lt_div_iff₀ (by positivity : 0 < 2*θ*(6*C))] at hh
    nlinarith only [hh]
  refine ⟨f, β, fun L p k => α • ν p L k, fun p k => α • νplane p k, E, ?_, ?_, ?_, ?_, ?_⟩
  · intro L p k
    have : IsFiniteMeasure (ν p L k).variation := hν p L k
    rw [VectorMeasure.variation_smul]
    infer_instance
  · intro p k
    have : IsFiniteMeasure (νplane p k).variation := hνplane p k
    rw [VectorMeasure.variation_smul]
    infer_instance
  · intro p k
    have h := ENNReal.Tendsto.const_mul (a := (‖α‖₊ : ℝ≥0∞)) (hLim p k)
      (Or.inr ENNReal.coe_ne_top)
    refine (show Tendsto (fun L => (‖α‖₊ : ℝ≥0∞) * VectorMeasure.etvDist (ν p L k) (νplane p k))
      atTop (𝓝 0) by simpa only [mul_zero] using h).congr fun L => ?_
    unfold VectorMeasure.etvDist
    rw [← smul_sub, VectorMeasure.variation_smul, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  · dsimp only [E]
    rw [ENNReal.tsum_mul_left, tsum_pi_product (fun _ : Fin (n+1) => e),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine (mul_le_mul' le_rfl (pow_le_pow_left' hMass _)).trans ?_
    cases n with
    | zero => simp
    | succ n =>
      simpa only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, one_pow, ENNReal.ofReal_one,
        one_mul, Nat.succ_eq_add_one, Nat.add_assoc] using
        nonlinearOrdinaryOrderSum_le (T := 1) hθ.le (show 0 ≤ 6*C by positivity)
          (norm_nonneg g) hsmall n
  intro L hL hSide hp T
  let positiveSide : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
  have hTest (p : I) := (hWeights p L hL hp).1
  have hBudget (p : I) := (hWeights p L hL hp).2
  refine ⟨?_,?_⟩
  · let m (l : NativeCenteredZeroIndex) := ENNReal.ofReal (ρ^f₀ l) *
      (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(U L l).variation)
    have hEnv (l : NativeCenteredZeroIndex) : m l ≤ e l := by
      refine le_trans ?_ (hEnvelope L hSide l)
      apply mul_le_mul' le_rfl
      apply lintegral_mono
      intro x
      unfold referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight referenceUV_steinerWeight
      apply ENNReal.ofReal_le_ofReal
      gcongr
      · apply referenceUV_steinerLength_nonneg
        have hpos : 0 < f₀ l := by
          cases l with
          | inl l => exact zero_lt_two.trans_le l.1.property.1
          | inr l => exact Nat.zero_lt_succ 1
        let : Nonempty (Fin (f₀ l) ⊕ Fin 0) := ⟨.inl ⟨0,hpos⟩⟩
        exact Finset.univ_nonempty.image _
      · exact min_le_right _ _
    have hScale : (‖(((n+1).factorial : ℝ)⁻¹)‖₊ : ℝ≥0∞) =
        ENNReal.ofReal (((n+1).factorial : ℝ)⁻¹) := by
      rw [← enorm_eq_nnnorm, ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    have hη : 0 ≤ η := by dsimp only [η]; split_ifs <;> positivity
    have hbase : ENNReal.ofReal α * ENNReal.ofReal η ≤ ENNReal.ofReal θ ^ n := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow hθ.le]
      apply ENNReal.ofReal_le_ofReal
      by_cases hn : n = 0
      · simp [α, η, hn]
      · dsimp only [α, η]
        rw [if_neg hn, inv_mul_le_iff₀ (by positivity)]
        have hf : ((n-1).factorial : ℝ) ≤ (n+1).factorial := by
          exact_mod_cast Nat.factorial_le (show n-1 ≤ n+1 by omega)
        simpa only [mul_comm ((n+1).factorial : ℝ)] using
          mul_le_mul_of_nonneg_right
            ((div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans hf) (pow_nonneg hθ.le _)
    have hPoint (p : I) :
        (∑ k, ENNReal.ofReal (a ^ f p k) *
          ∫⁻ x, referenceUV_torusSteinerWeight T κ x
            ∂((((n+1).factorial : ℝ)⁻¹ • ν p L k).variation)) ≤
          ENNReal.ofReal θ ^ n * ∏ k, m (p k) := by
      simp_rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, hScale]
      simp_rw [mul_left_comm (ENNReal.ofReal (a^_)), ← Finset.mul_sum]
      have h := hBudget p a ρ (zero_le_one.trans ha) le_rfl
      refine (mul_le_mul' le_rfl h).trans ?_
      rw [show (∏ k, m (p k)) = ENNReal.ofReal (ρ^(∑ k, f₀ (p k))) *
          ∏ k, ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(U L (p k)).variation by
        dsimp only [m]
        rw [Finset.prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg
          (fun _ _ => pow_nonneg (zero_le_one.trans hρ) _), Finset.prod_pow_eq_pow_sum]]
      simp only [Function.comp_apply]
      rw [ENNReal.ofReal_mul hη]
      refine le_trans ?_ (mul_le_mul' hbase le_rfl)
      let mass := ∏ k, ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(U L (p k)).variation
      let d₀ := ENNReal.ofReal (((n+1).factorial : ℝ)⁻¹)
      let d₁ := ENNReal.ofReal η
      let d₂ := ENNReal.ofReal (ρ^(∑ k, f₀ (p k)))
      change d₀ * (mass * (d₁ * d₂)) ≤ (d₀ * d₁) * (d₂ * mass)
      exact le_of_eq (by ac_rfl)
    intro p
    exact (hPoint p).trans (mul_le_mul' le_rfl (Finset.prod_le_prod' fun k _ => hEnv (p k)))
  · intro read hr hlow test htrans X
    obtain ⟨_,hCoord,hReconstructCoord⟩ := hReconstruct L hL hSide
    have hEq := congrArg read (nativeOrdinaryLogCoefficient_lowModes_eq_localizedKinetic D g L 0 (n+1))
    rw [hlow, hlow] at hEq
    rw [hEq]
    refine (ordinaryTorusSubsetSeries_hasSum D g hL hratio f₀ hEven β₀ (U L) n
      read hr hCoord hReconstructCoord htrans).congr_fun ?_
    intro p
    have ht (k : K p) := hTest p test
      (fun l γ => (nativeCenteredRetainedRead_measurable_bounded c L T A read l γ).1)
      (fun l γ => (nativeCenteredRetainedRead_measurable_bounded c L T A read l γ).2) k
    simp_rw [VectorMeasure.integral_smul_vectorMeasure, Complex.real_smul, ht, ← Finset.mul_sum]
    rw [Complex.ofReal_inv, Complex.ofReal_natCast]
    let S := ∑ k : K p, nativeCenteredProjectedTorusSubsetPair
      D g 0 L 0 (fun k => β₀ (p k)) (fun k => U L (p k)) k test
    change (T : ℂ)^2 * (((n+1).factorial : ℂ)⁻¹ * S) =
      ((n+1).factorial : ℂ)⁻¹ * (T : ℂ)^2 * S
    ac_rfl

end TiltedIsing.Impl.Reference.Packet7R1
