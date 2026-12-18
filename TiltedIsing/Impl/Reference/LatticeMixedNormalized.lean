-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledOrderBudget
public import TiltedIsing.Impl.Reference.LabelledPairedOrders
public import TiltedIsing.Impl.Reference.LatticeMixedSubsets
import Mathlib.Tactic

/-! # Normalized mixed shell coefficients and their signed differences -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Normalize the actual signed retained-subset coefficients by the
factorial of the ordinary slots at a distinguished root. A bijection of source slots accounts for
all source engineering powers. Both the order bound and the bound for a
single signed difference use the incoming spatial weight. -/
theorem selectedMixedLabelledNormalizedSubsets
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let T (L : ℝ) := packet7InitialRadius D/2*L
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r m : ℕ}, 0 < r →
      ∀ (f src : Fin (r+1) → ℕ), (∀ i, Even (f i)) →
      ∀ (β : ∀ i, Fin (f i) → Bool × Bool)
        (dirs : ∀ i, Fin (f i) → List (Fin 2)), (∀ i l, (dirs i l).length ≤ 2) →
      ∀ (keepSource : Fin m ≃ Σ i, Fin (src i)),
      let Inputs := ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ
      let KSet := ∀ i, Finset (Fin (f i))
      let weight {n m' : ℕ} (ν : VectorMeasure ((Fin n ⊕ Fin m') → ℝ × ℝ) ℂ) :=
        ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • y l) ∂ν.variation
      let mass a {n : ℕ} (d : Fin n → List (Fin 2))
          (ν : VectorMeasure ((Fin n ⊕ Fin m) → ℝ × ℝ) ℂ) :=
        ENNReal.ofReal ((a*Real.sqrt R)^n * R^(ordinaryJetOrder d + m)) * weight ν
      let e ρ (i : Fin (r+1)) (ν : VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ) :=
        ENNReal.ofReal (ρ^(f i) * (Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i) + src i) / R^2) *
          weight ν
      ∃ (n : KSet → ℕ) (γ : ∀ K, Fin (n K) → Bool × Bool)
        (d : ∀ K, Fin (n K) → List (Fin 2))
        (C : ∀ K, Inputs → VectorMeasure ((Fin (n K) ⊕ Fin m) → ℝ × ℝ) ℂ),
        (∀ K, n K = ∑ i, (K i).card) ∧
        (∀ K l, (d K l).length ≤ 2) ∧
        (∀ (U : Inputs) [∀ i, IsFiniteMeasure (U i).variation],
          (∀ K, IsFiniteMeasure (C K U).variation) ∧
          (∀ K, ¬ (0 < n K ∧ Even (n K)) → C K U = 0) ∧
          (∀ (test : (n : ℕ) → (Fin n → Bool × Bool) → (Fin n → List (Fin 2)) →
              ((Fin n ⊕ Fin m) → ℝ × ℝ) → ℂ),
            (∀ n γ d, Measurable (test n γ d)) →
            (∀ n γ d, ∃ B : ℝ, ∀ y, ‖test n γ d y‖ ≤ B) →
            ∀ K, (∫ᵛ y, test (n K) (γ K) (d K) y
              ∂[ContinuousLinearMap.mul ℝ ℂ; C K U]) =
              (r.factorial : ℂ)⁻¹ *
                nativeMixedLabelledTorusSubsetPair D g j L 0 β dirs keepSource U K test) ∧
          ∀ a ρ : ℝ, 0 ≤ a → a + 4 * Real.sqrt Γ ≤ ρ →
            (∑ K, mass a (d K) (C K U)) ≤
              ENNReal.ofReal (R^2) * ENNReal.ofReal θ ^ r * ∏ i, e ρ i (U i)) ∧
        ∀ (U V : Inputs) [∀ i, IsFiniteMeasure (U i).variation]
          [∀ i, IsFiniteMeasure (V i).variation] (a ρ : ℝ), 0 ≤ a → a + 4 * Real.sqrt Γ ≤ ρ →
          (∑ K, mass a (d K) (C K U - C K V)) ≤
            ENNReal.ofReal (R^2) * ENNReal.ofReal θ ^ r *
              ∑ i, ∏ k, e ρ k (if k = i then U k - V k else if k < i then U k else V k) := by
  classical
  obtain ⟨B, Γ, κ₀, hB, hΓ, hκ₀, H⟩ := selectedMixedLabelledCountedSubsets P
  let θ₀ := B/Γ
  have hθ₀ : 0 < θ₀ := div_pos hB (zero_lt_one.trans_le hΓ)
  let θ := 2*θ₀
  have hθ : 0 < θ := by dsimp [θ]; positivity
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D T R hz L hL _ _ κ hκ hκcap r m hr f src hf β dirs hd keepSource Inputs KSet weight mass e
  let α : ℝ := (r.factorial : ℝ)⁻¹
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hScale : (‖α‖₊ : ℝ≥0∞) = ENNReal.ofReal α := by
    rw [← enorm_eq_nnnorm, ← ofReal_norm, Real.norm_of_nonneg hα]
  have hmass (a : ℝ) {n : ℕ} (d : Fin n → List (Fin 2))
      (ν : VectorMeasure ((Fin n ⊕ Fin m) → ℝ × ℝ) ℂ) :
      mass a d (α • ν) = ENNReal.ofReal α * mass a d ν := by
    unfold mass weight
    rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, hScale]
    ac_rfl
  obtain ⟨n, γ, d, C, hn, hdOut, hC, hDiff⟩ := H i g j hz hL κ hκ hκcap hr f src hf β dirs hd 0 keepSource
  have hR : 0 < R := by dsimp [R]; positivity
  have hm : m = ∑ i, src i := by
    simpa only [Fintype.card_fin, Fintype.card_sigma] using Fintype.card_congr keepSource
  let source := ENNReal.ofReal (R^m)
  let power := ENNReal.ofReal (R^2 * ∏ i, (Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i)) / R^2)
  have hPower : source * power = ENNReal.ofReal
      (R^2 * ∏ i, (Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i) + src i) / R^2) := by
    dsimp only [source, power]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hprod :
        (∏ i, R^(src i)) * (∏ i, (Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i)) / R^2) =
          ∏ i, (Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i) + src i) / R^2 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [pow_add]; ring
    rw [← mul_assoc, mul_comm (R^m) (R^2), mul_assoc, hm, ← Finset.prod_pow_eq_pow_sum, hprod]
  let fieldMass (a : ℝ) {n : ℕ} (d : Fin n → List (Fin 2))
      (ν : VectorMeasure ((Fin n ⊕ Fin m) → ℝ × ℝ) ℂ) :=
    ENNReal.ofReal ((a*Real.sqrt R)^n * R^(ordinaryJetOrder d)) * weight ν
  have hMass (a : ℝ) (ha : 0 ≤ a) {n : ℕ} (d : Fin n → List (Fin 2))
      (ν : VectorMeasure ((Fin n ⊕ Fin m) → ℝ × ℝ) ℂ) : mass a d ν = source * fieldMass a d ν := by
    dsimp only [mass, source, fieldMass]
    rw [pow_add, ← mul_assoc, ENNReal.ofReal_mul (by positivity)]
    ac_rfl
  have hOrder (w : Fin (r+1) → ℝ≥0∞) (ρ : ℝ) (hρ : 0 ≤ ρ) :
      ENNReal.ofReal α * (source * ((∏ i, w i) *
        (power * ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * θ₀^r * ρ^(∑ i, f i))))) ≤
      ENNReal.ofReal (R^2) * ENNReal.ofReal θ ^ r *
        ∏ i, ENNReal.ofReal (ρ^(f i) * (Real.sqrt R)^(f i) *
          R^(ordinaryJetOrder (dirs i) + src i) / R^2) * w i := by
    rw [show source * ((∏ i, w i) * (power * ENNReal.ofReal
        (((r-1).factorial : ℝ) / 4^(r+1) * θ₀^r * ρ^(∑ i, f i)))) =
      (∏ i, w i) * ((source * power) * ENNReal.ofReal
        (((r-1).factorial : ℝ) / 4^(r+1) * θ₀^r * ρ^(∑ i, f i))) by ac_rfl, hPower]
    let A := ENNReal.ofReal (((r+1).factorial : ℝ)⁻¹)
    have hαfactor : ENNReal.ofReal α = (↑(r+1 : ℕ) : ℝ≥0∞) * A := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      dsimp [α, A]
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp
    rw [hαfactor, mul_assoc]
    refine (mul_le_mul' le_rfl (labelledConnected_orderBudget hr f
      (fun i => ordinaryJetOrder (dirs i) + src i) R ρ θ₀ hR hρ hθ₀.le w)).trans ?_
    have htwo : (↑(r+1 : ℕ) : ℝ≥0∞) ≤ 2^r := by
      exact_mod_cast (show r+1 ≤ 2^r by
        simpa using Nat.choose_succ_le_two_pow r 1)
    rw [show ENNReal.ofReal θ = 2 * ENNReal.ofReal θ₀ by
      dsimp [θ]
      rw [ENNReal.ofReal_mul (by norm_num)]
      norm_num, mul_pow]
    calc
      _ ≤ (2 : ℝ≥0∞)^r * _ := mul_le_mul' htwo le_rfl
      _ = _ := by ac_rfl
  refine ⟨n, γ, d, fun K U => α • C K U, hn, hdOut, ?_, ?_⟩
  · intro U _
    obtain ⟨hFin, hZero, hPair, hBudget⟩ := hC U
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro K
      let finite := hFin K
      rw [VectorMeasure.variation_smul]
      infer_instance
    · intro K hBad
      change α • C K U = 0
      rw [hZero K hBad, smul_zero]
    · intro test hm hb K
      rw [VectorMeasure.integral_smul_vectorMeasure, Complex.real_smul, hPair test hm hb K]
      congr 1
      simp only [α, Complex.ofReal_inv, Complex.ofReal_natCast]
    · intro a ρ ha hρ
      have hρ₀ : 0 ≤ ρ := (by positivity : 0 ≤ a+4*Real.sqrt Γ).trans hρ
      simp only [hmass, hMass a ha, ← Finset.mul_sum]
      exact (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hBudget a ρ ha hρ))).trans
        (hOrder (fun i => weight (U i)) ρ hρ₀)
  · intro U V _ _ a ρ ha hρ
    have hρ₀ : 0 ≤ ρ := (by positivity : 0 ≤ a+4*Real.sqrt Γ).trans hρ
    simp only [← smul_sub, hmass, hMass a ha, ← Finset.mul_sum]
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hDiff U V a ρ ha hρ))).trans ?_
    let w (i k : Fin (r+1)) := weight (if k = i then U k - V k else if k < i then U k else V k)
    let br := ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * θ₀^r * ρ^(∑ i, f i))
    change ENNReal.ofReal α * (source * ((∑ i, ∏ k, w i k) * (power * br))) ≤ _
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hOrder (w i) ρ hρ₀

end TiltedIsing.Impl.Reference.Packet7R1
