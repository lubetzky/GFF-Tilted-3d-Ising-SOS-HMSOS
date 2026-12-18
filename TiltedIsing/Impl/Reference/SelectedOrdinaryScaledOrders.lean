-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinarySubsetPlane
public import TiltedIsing.Impl.Reference.SelectedOrdinaryLowModes
import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusRead
import TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import all TiltedIsing.Impl.Reference.FreeRun
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import TiltedIsing.Impl.RG.ReferencePlanarShellAccumulation
import Mathlib.Tactic

/-! # Ordinary connected orders at the receiving scale -/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem ordinaryConnectedOrder_factorial_le (n : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    ((n+1).factorial : ℝ)⁻¹ *
      (if n = 0 then 1 else ((n-1).factorial : ℝ) / 4^(n+1) * θ^n) ≤ θ^n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [ite_eq_right hn, inv_mul_le_iff₀ (by positivity)]
    have hf : ((n-1).factorial : ℝ) ≤ (n+1).factorial := by
      exact_mod_cast Nat.factorial_le (show n-1 ≤ n+1 by omega)
    simpa only [mul_comm ((n+1).factorial : ℝ)] using
      mul_le_mul_of_nonneg_right
        ((div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans hf) (pow_nonneg hθ _)

private theorem ordinaryConnectedOrder_read_eq_of_lowModes
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j n : ℕ) :
    let c := packet7InitialRadius D
    ∀ (J : Alg (irDim c L)),
      nativeReceivingLowModeProjection c L j J =
        nativeReceivingLowModeProjection c L j (nativeCenteredPositionInput D g L j) →
      ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
        (∀ Y, read (nativeReceivingLowModeProjection c L j Y) = read Y) →
        read (stepLogCoefficient (nativeReceivingCovariance D g L j) (substitute J) (n+1)) =
          read (stepLogCoefficient (nativeReceivingCovariance D g L j)
            (substitute (nativeCenteredPositionInput D g L j)) (n+1)) := by
  intro c J hMask read hlow
  let Q := packet7C3Parameters D
  have hCov (l : Fin (irDim c L)) (hl : l ∉ lowShellModes c L j) :
      nativeReceivingCovariance D g L j l = 0 :=
    Q.shellCovariance_eq_zero_off_lowShellModes c (packet7Radius_pos D) L j
      (nativeStepRatio D g j) l hl
  let mask := Finset.univ.filter (fun k : Fin (4 * irDim c L) => blockMode k ∈ lowShellModes c L j)
  have hSlots (k : Fin (4 * irDim c L)) (hk : k ∈ mask) : blockMode k ∈ lowShellModes c L j :=
    (Finset.mem_filter.mp hk).2
  have hProjection := nativeReceivingLowModeProjection_eq c L j
  have hMask' := hMask
  rw [hProjection] at hMask'
  have h := projectedStepLog_congr (nativeReceivingCovariance D g L j)
    (lowShellModes c L j) hCov mask hSlots J (nativeCenteredPositionInput D g L j) hMask' (n+1)
  dsimp only [mask] at h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  have hLog := congrArg read h
  rw [← hProjection, hlow, hlow] at hLog
  exact hLog

/-- Signed connected orders on the selected receiving covariance for a
paired incoming family. This form also applies to a degree sector of
the input. -/
theorem selectedOrdinaryScaledOrders_of_pairedInput
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let t := c/2
      let Q := packet7C3Parameters D
      let A : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {I : Type*} (f : I → ℕ), (∀ l, Even (f l)) →
      ∀ (β : ∀ l, Fin (f l) → Bool × Bool)
        (U : ℝ → ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (V : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
        [∀ L l, IsFiniteMeasure (U L l).variation] [∀ l, IsFiniteMeasure (V l).variation],
        (∀ l, Tendsto (fun L => VectorMeasure.etvDist (U L l) (V l)) atTop (𝓝 0)) →
        ∀ (a ρ : ℝ), 0 ≤ a → a + 4 * Real.sqrt Γ ≤ ρ →
        ∀ (e : I → ℝ≥0∞) (n : ℕ),
        let K (p : Fin (n+1) → I) := ∀ k, Finset (Fin (f (p k)))
        ∃ (m : ∀ p, K p → ℕ) (γ : ∀ p k, Fin (m p k) → Bool × Bool)
          (ν : ℝ → ∀ p k, VectorMeasure ((Fin (m p k) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          (νplane : ∀ p k, VectorMeasure ((Fin (m p k) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          (E : ∀ p, K p → ℝ≥0∞),
          (∀ p k, m p k = ∑ l, (k l).card) ∧
          (∀ p k, ¬ Even (m p k) → (∀ L, ν L p k = 0) ∧ νplane p k = 0) ∧
          (∀ L p k, IsFiniteMeasure (ν L p k).variation) ∧
          (∀ p k, IsFiniteMeasure (νplane p k).variation ∧
            Tendsto (fun L => VectorMeasure.etvDist (ν L p k) (νplane p k)) atTop (𝓝 0)) ∧
          (∀ p, (∑ k, E p k) ≤ ENNReal.ofReal (R^2) * ENNReal.ofReal θ ^ n * ∏ k, e (p k)) ∧
          ∀ (L : ℝ), 0 < L → ∀ [hT : Fact (0 < t*L)], ‖adaptedMode L (0,0)‖ ≤ c*R →
          let T := t*L
          letI : Fact (0 < R*T) := ⟨mul_pos (by dsimp only [R]; positivity) hT.out⟩
          (∀ l, ENNReal.ofReal (ρ^(f l) * (Real.sqrt R)^(f l) / R^2) *
            (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun k => R • x k) ∂(U L l).variation) ≤ e l) →
          (∀ p k, ENNReal.ofReal (a^(m p k) * (Real.sqrt R)^(m p k)) *
            (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • x l) ∂(ν L p k).variation) ≤
              E p k) ∧
          (∀ p, (∑ k, ENNReal.ofReal (a^(m p k) * (Real.sqrt R)^(m p k)) *
            (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • x l) ∂(ν L p k).variation)) ≤
                ENNReal.ofReal (R^2) * ENNReal.ofReal θ ^ n * ∏ k, e (p k)) ∧
          ∀ (J : Alg (irDim c L)),
          let Y l := nativeCenteredPairedWord c L T A (β l) (U L l)
          (∀ u, Summable (fun l => ‖(basis _).coord u (Y l)‖)) →
          (∀ u, HasSum (fun l => (basis _).coord u (Y l)) ((basis _).coord u J)) →
          ∀ (read : Alg (irDim c L) →ₗ[ℂ] ℂ), read 1 = 0 →
            let test := nativeCenteredRetainedRead c L T A read
            (∀ k γ (y : Fin k → ℝ × ℝ) z, test k γ (fun l => y l + z) = test k γ y) →
            HasSum (fun p => (T : ℂ)^2 * ∑ k, ∫ᵛ y, test (m p k) (γ p k) (y ∘ Sum.inl)
              ∂[ContinuousLinearMap.mul ℝ ℂ; ν L p k])
              (read (stepLogCoefficient (nativeReceivingCovariance D g L j) (substitute J) (n+1))) := by
  classical
  obtain ⟨B, Γ, κ₀, hB, hΓ, hκ₀, H⟩ := selectedOrdinaryWeightedSubsetPlane P
  let θ := B/Γ
  have hθ : 0 < θ := div_pos hB (zero_lt_one.trans_le hΓ)
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D c t Q A R hz κ hκ hk I f hf β U V _ _ hUV a ρ ha hρ e n K
  have hR : 0 < R := by dsimp only [R]; positivity
  have hρ₀ : 0 ≤ ρ := (by positivity : 0 ≤ a+4*Real.sqrt Γ).trans hρ
  have hSub (p : Fin (n+1) → I) := H i g j hz κ hκ hk (f ∘ p) (fun k => hf (p k))
    (fun k => β (p k)) 0 (fun L k => U L (p k)) (fun k => V (p k)) (fun k => hUV (p k))
  choose m γ ν νplane hm hOdd hν hνplane hLim hReserve hWeights using hSub
  let α := (((n+1).factorial : ℝ)⁻¹)
  let C p (k : K p) :=
    (Nat.card (JetKernelOneStepAssignedWickTrees (fun l => f (p l) - (k l).card)) : ℝ≥0∞) *
      ENNReal.ofReal B ^ n *
      ENNReal.ofReal (Γ^((∑ l, (f (p l) - (k l).card))/2 - n))
  let mass (p : Fin (n+1) → I) := ENNReal.ofReal (R^2) * ∏ k, e (p k)
  let degree (p : Fin (n+1) → I) := ENNReal.ofReal (ρ^(∑ k, f (p k)))
  let E p (k : K p) := (mass p * (degree p)⁻¹ * ENNReal.ofReal α) *
    (ENNReal.ofReal (a^(m p k)) * C p k)
  have hρpos : 0 < ρ := (by positivity : 0 < a+4*Real.sqrt Γ).trans_le hρ
  have hdegree (p : Fin (n+1) → I) : degree p ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hρpos _)
  have hα : 0 ≤ α := by dsimp only [α]; positivity
  have hScale : (‖α‖₊ : ℝ≥0∞) = ENNReal.ofReal α := by
    rw [← enorm_eq_nnnorm, ← ofReal_norm, Real.norm_of_nonneg hα]
  have hTotal (p : Fin (n+1) → I) :
      (∑ k, E p k) ≤ ENNReal.ofReal (R^2) * ENNReal.ofReal θ ^ n * ∏ k, e (p k) := by
    let η : ℝ := if n = 0 then 1 else ((n-1).factorial : ℝ) / 4^(n+1) * θ^n
    have hη : 0 ≤ η := by dsimp only [η]; split_ifs <;> positivity
    have hc := hReserve p a ρ ha hρ
    change (∑ k, ENNReal.ofReal (a^(m p k)) * C p k) ≤
      ENNReal.ofReal (η * ρ^(∑ k, f (p k))) at hc
    have hbase : ENNReal.ofReal α * ENNReal.ofReal η ≤ ENNReal.ofReal θ ^ n := by
      rw [← ENNReal.ofReal_mul hα, ← ENNReal.ofReal_pow hθ.le]
      exact ENNReal.ofReal_le_ofReal (ordinaryConnectedOrder_factorial_le n hθ.le)
    calc
      _ ≤ (mass p * (degree p)⁻¹ * ENNReal.ofReal α) * ENNReal.ofReal (η * ρ^(∑ k, f (p k))) := by
        simp only [E, ← Finset.mul_sum]
        exact mul_le_mul' le_rfl hc
      _ = mass p * (ENNReal.ofReal α * ENNReal.ofReal η) := by
        rw [ENNReal.ofReal_mul hη]
        change _ * (_ * degree p) = _
        rw [show mass p * (degree p)⁻¹ * ENNReal.ofReal α * (ENNReal.ofReal η * degree p) =
          mass p * (ENNReal.ofReal α * ENNReal.ofReal η) * ((degree p)⁻¹ * degree p) by ac_rfl,
          ENNReal.inv_mul_cancel (hdegree p) ENNReal.ofReal_ne_top, mul_one]
      _ ≤ _ := (mul_le_mul' le_rfl hbase).trans_eq (by dsimp only [mass]; ac_rfl)
  refine ⟨m, γ, fun L p k => α • ν p L k, fun p k => α • νplane p k, E, hm, ?_, ?_, ?_, hTotal, ?_⟩
  · intro p k hk
    obtain ⟨hFinite, hPlane⟩ := hOdd p k hk
    simp only [hFinite, hPlane, smul_zero, implies_true, and_self]
  · intro L p k
    have : IsFiniteMeasure (ν p L k).variation := hν p L k
    rw [VectorMeasure.variation_smul]
    infer_instance
  · intro p k
    have : IsFiniteMeasure (νplane p k).variation := hνplane p k
    constructor
    · rw [VectorMeasure.variation_smul]
      infer_instance
    · have h := ENNReal.Tendsto.const_mul (a := (‖α‖₊ : ℝ≥0∞)) (hLim p k)
        (Or.inr ENNReal.coe_ne_top)
      refine (show Tendsto (fun L => (‖α‖₊ : ℝ≥0∞) * VectorMeasure.etvDist (ν p L k) (νplane p k))
        atTop (𝓝 0) by simpa only [mul_zero] using h).congr fun L => ?_
      unfold VectorMeasure.etvDist
      rw [← smul_sub, VectorMeasure.variation_smul, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  intro L hL hT hp T hEnvelope
  let positiveScaledSide : Fact (0 < R*T) := ⟨mul_pos hR hT.out⟩
  have hWeighted (p : Fin (n+1) → I) (k : K p) :
      ENNReal.ofReal (a^(m p k) * (Real.sqrt R)^(m p k)) *
        (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • x l)
          ∂(α • ν p L k).variation) ≤ E p k := by
    let d (l : I) := ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ
      (fun k => R • x k) ∂(U L l).variation
    let m₀ (l : I) := ENNReal.ofReal (ρ^(f l) * (Real.sqrt R)^(f l) / R^2) * d l
    let scale := ENNReal.ofReal ((Real.sqrt R)^(∑ k, f (p k)) / R^(2*n))
    have hEngineering : degree p * ((∏ k, d (p k)) * scale) =
        ENNReal.ofReal (R^2) * ∏ k, m₀ (p k) := by
      rw [show degree p * ((∏ k, d (p k)) * scale) =
        (scale * degree p) * ∏ k, d (p k) by ac_rfl]
      dsimp only [m₀, scale, degree]
      rw [Finset.prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity),
        ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 2
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← pow_mul, Nat.mul_succ, pow_add]
      field_simp
    have hmass : (∏ k, d (p k)) * scale ≤ mass p * (degree p)⁻¹ := by
      have h := hEngineering.le.trans (mul_le_mul' le_rfl (Finset.prod_le_prod fun k _ => hEnvelope (p k)))
      have h' := mul_le_mul' (a := (degree p)⁻¹) le_rfl h
      rwa [← mul_assoc, ENNReal.inv_mul_cancel (hdegree p) ENNReal.ofReal_ne_top, one_mul,
        mul_comm ((degree p)⁻¹)] at h'
    have h := (hWeights p L hL hp).2.1 k
    change _ ≤ ((∏ k, d (p k)) * scale) * C p k at h
    rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, hScale,
      ENNReal.ofReal_mul (pow_nonneg ha _)]
    calc
      _ = (ENNReal.ofReal α * ENNReal.ofReal (a^(m p k))) *
          (ENNReal.ofReal ((Real.sqrt R)^(m p k)) *
            ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • x l) ∂(ν p L k).variation) := by
        rw [mul_mul_mul_comm, mul_comm (ENNReal.ofReal (a^(m p k))) (ENNReal.ofReal α)]
      _ ≤ (ENNReal.ofReal α * ENNReal.ofReal (a^(m p k))) *
          ((mass p * (degree p)⁻¹) * C p k) :=
        mul_le_mul' le_rfl (h.trans (mul_le_mul' hmass le_rfl))
      _ = E p k := by dsimp only [E]; ac_rfl
  refine ⟨hWeighted, ?_, ?_⟩
  · intro p
    exact (Finset.sum_le_sum fun k _ => hWeighted p k).trans (hTotal p)
  · intro J Y hCoord hReconstruct read hr test htrans
    have hsum := nativeCenteredPairedWords_stepLogCoefficient_hasSum_of_coordinates
      f c L T A β (U L) (nativeReceivingCovariance D g L j) read J (n+1) hCoord hReconstruct
    refine hsum.congr_fun fun p => ?_
    have hpair := nativeCenteredRestoredCumulant_pair_eq_torusSubsetSum_of_translate D g j hL hz
      (fun k => hf (p k)) 0 (fun k => β (p k)) (fun k => U L (p k)) read hr htrans
    have ht (k : K p) := (hWeights p L hL hp).1 test
      (fun l γ => (nativeCenteredRetainedRead_measurable_bounded c L T A read l γ).1)
      (fun l γ => (nativeCenteredRetainedRead_measurable_bounded c L T A read l γ).2) k
    rw [hpair]
    simp_rw [VectorMeasure.integral_smul_vectorMeasure, Complex.real_smul, ht, ← Finset.mul_sum]
    rw [Complex.ofReal_inv, Complex.ofReal_natCast]
    let S := ∑ k : K p, nativeCenteredProjectedTorusSubsetPair
      D g j L 0 (fun k => β (p k)) (fun k => U L (p k)) k test
    change (T : ℂ)^2 * (((n+1).factorial : ℂ)⁻¹ * S) =
      ((n+1).factorial : ℂ)⁻¹ * ((T : ℂ)^2 * S)
    rw [← mul_assoc, mul_comm ((T : ℂ)^2), mul_assoc]

/-- A signed spatial input family with a common weighted envelope gives the
positive-field connected orders at the same native shell. The output keeps
the full signed relative coefficients, and a tuple of arity `n+1` pays
`R^2 (B/Γ)^n` times the product of its engineering input masses. -/
theorem selectedOrdinaryScaledOrders_of_weightedInput
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let t := c/2
      let Q := packet7C3Parameters D
      let A : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {I : Type*} (f : I → ℕ), (∀ l, Even (f l)) →
      ∀ (β : ∀ l, Fin (f l) → Bool × Bool)
        (U : ℝ → ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (V : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
        [∀ L l, IsFiniteMeasure (U L l).variation] [∀ l, IsFiniteMeasure (V l).variation],
        (∀ l, Tendsto (fun L => VectorMeasure.etvDist (U L l) (V l)) atTop (𝓝 0)) →
        ∀ (a ρ : ℝ), 0 ≤ a → a + 4 * Real.sqrt Γ ≤ ρ →
        ∀ (e : I → ℝ≥0∞) (n : ℕ),
        let K (p : Fin (n+1) → I) := ∀ k, Finset (Fin (f (p k)))
        ∃ (m : ∀ p, K p → ℕ) (γ : ∀ p k, Fin (m p k) → Bool × Bool)
          (ν : ℝ → ∀ p k, VectorMeasure ((Fin (m p k) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          (νplane : ∀ p k, VectorMeasure ((Fin (m p k) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          (E : ∀ p, K p → ℝ≥0∞),
          (∀ p k, m p k = ∑ l, (k l).card) ∧
          (∀ p k, ¬ Even (m p k) → (∀ L, ν L p k = 0) ∧ νplane p k = 0) ∧
          (∀ L p k, IsFiniteMeasure (ν L p k).variation) ∧
          (∀ p k, IsFiniteMeasure (νplane p k).variation ∧
            Tendsto (fun L => VectorMeasure.etvDist (ν L p k) (νplane p k)) atTop (𝓝 0)) ∧
          (∀ p, (∑ k, E p k) ≤ ENNReal.ofReal (R^2) * ENNReal.ofReal θ ^ n * ∏ k, e (p k)) ∧
          ∀ (L : ℝ), 0 < L → ∀ [hT : Fact (0 < t*L)], ‖adaptedMode L (0,0)‖ ≤ c*R →
          let T := t*L
          letI : Fact (0 < R*T) := ⟨mul_pos (by dsimp only [R]; positivity) hT.out⟩
          (∀ l, ENNReal.ofReal (ρ^(f l) * (Real.sqrt R)^(f l) / R^2) *
            (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun k => R • x k) ∂(U L l).variation) ≤ e l) →
          (∀ p k, ENNReal.ofReal (a^(m p k) * (Real.sqrt R)^(m p k)) *
            (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • x l) ∂(ν L p k).variation) ≤
              E p k) ∧
          (∀ p, (∑ k, ENNReal.ofReal (a^(m p k) * (Real.sqrt R)^(m p k)) *
            (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • x l) ∂(ν L p k).variation)) ≤
                ENNReal.ofReal (R^2) * ENNReal.ofReal θ ^ n * ∏ k, e (p k)) ∧
          ∀ (J : Alg (irDim c L)),
          nativeReceivingLowModeProjection c L j J =
            nativeReceivingLowModeProjection c L j (nativeCenteredPositionInput D g L j) →
          let Y l := nativeCenteredPairedWord c L T A (β l) (U L l)
          (∀ u, Summable (fun l => ‖(basis _).coord u (Y l)‖)) →
          (∀ u, HasSum (fun l => (basis _).coord u (Y l)) ((basis _).coord u J)) →
          ∀ (read : Alg (irDim c L) →ₗ[ℂ] ℂ), read 1 = 0 →
            (∀ Y, read (nativeReceivingLowModeProjection c L j Y) = read Y) →
            let test := nativeCenteredRetainedRead c L T A read
            (∀ k γ (y : Fin k → ℝ × ℝ) z, test k γ (fun l => y l + z) = test k γ y) →
            let X := gmt20NativeShellInput Q c L (nativeStepRatio D g j)
              (gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g j L)
            HasSum (fun p => (T : ℂ)^2 * ∑ k, ∫ᵛ y, test (m p k) (γ p k) (y ∘ Sum.inl)
              ∂[ContinuousLinearMap.mul ℝ ℂ; ν L p k])
              (read (stepLogCoefficient (nativeReceivingCovariance D g L j) (substitute X) (n+1))) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, H⟩ := selectedOrdinaryScaledOrders_of_pairedInput P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D c t Q A R hz κ hκ hk I f hf β U V _ _ hUV a ρ ha hρ e n K
  obtain ⟨m, γ, ν, νplane, E, hm, hOdd, hFin, hLim, hE, hOp⟩ :=
    H i g j hz κ hκ hk f hf β U V hUV a ρ ha hρ e n
  refine ⟨m, γ, ν, νplane, E, hm, hOdd, hFin, hLim, hE, ?_⟩
  intro L hL hT hp T hEnvelope
  obtain ⟨hWeighted, hTotal, hRead⟩ := hOp L hL hp hEnvelope
  refine ⟨hWeighted, hTotal, ?_⟩
  intro J hMask Y hCoord hReconstruct read hr hlow test htrans X
  have hEq := congrArg read (nativeOrdinaryLogCoefficient_lowModes_eq_localizedKinetic D g L j (n+1))
  rw [hlow, hlow] at hEq
  rw [hEq, ← ordinaryConnectedOrder_read_eq_of_lowModes D g L j n J hMask read hlow]
  exact hRead J hCoord hReconstruct read hr htrans

/-- The outgoing engineering weight of a position coefficient after one
field division. The degree reserve is evaluated at
`a * sqrt (‖d‖ / 2)`, where `d` is the inverse outgoing divisor.
The quotient Steiner weight shrinks when both the radius and the
period in scaled coordinates are halved. -/
theorem selectedOrdinary_weightedFieldDivision_le
    {n : ℕ} (hn₀ : 0 < n) (hn : Even n) (T R κ a : ℝ)
    [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hT : 0 < T) (hR : 0 < R) (hκ : 0 ≤ κ) (ha : 0 ≤ a)
    (d : ℂ) (U : VectorMeasure ((Fin n ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    ENNReal.ofReal (a^n * (Real.sqrt (R/2))^n / (R/2)^2) *
      (∫⁻ x, referenceUV_torusSteinerWeight ((R/2)*T) κ (fun k => (R/2) • x k)
        ∂((d^(n/2)) • U).variation) ≤
        ENNReal.ofReal (4/R^2) *
          (ENNReal.ofReal ((a * Real.sqrt (‖d‖/2))^n * (Real.sqrt R)^n) *
            ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun k => R • x k) ∂U.variation) := by
  let X := (Fin n ⊕ Fin 0) → ℝ × ℝ
  let W (r : ℝ) [Fact (0 < r*T)] (x : X) :=
    referenceUV_torusSteinerWeight (r*T) κ (fun k => r • x k)
  let : Nonempty (Fin n ⊕ Fin 0) := ⟨.inl ⟨0,hn₀⟩⟩
  have hW : ∀ x, W (R/2) x ≤ W R x :=
    referencePlanar_scaledTorusSteinerWeight_mono T (R/2) R κ hT (half_pos hR) hR
      (by linarith) hκ
  change ENNReal.ofReal _ * (∫⁻ x, W (R/2) x ∂((d^(n/2)) • U).variation) ≤
    ENNReal.ofReal _ * (ENNReal.ofReal _ * ∫⁻ x, W R x ∂U.variation)
  rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
    ← enorm_eq_nnnorm, ← ofReal_norm, norm_pow, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul' _ (lintegral_mono hW)
  apply ENNReal.ofReal_le_ofReal
  have hpow (x : ℝ) (hx : 0 ≤ x) : (Real.sqrt x)^n = x^(n/2) := by
    obtain ⟨m, hm⟩ := hn
    have he : n = 2*m := by omega
    rw [he, pow_mul, Real.sq_sqrt hx]
    congr 1
    omega
  rw [mul_pow, hpow (R/2) (by positivity), hpow R hR.le, hpow (‖d‖/2) (by positivity),
    div_pow, div_pow]
  field_simp [hR.ne']
  rw [div_pow ‖d‖ (2 : ℝ)]
  have htwo : (2 : ℝ)^(n/2) ≠ 0 := by positivity
  apply le_of_eq
  field_simp [htwo]
  ring

end TiltedIsing.Impl.Reference.Packet7R1
