-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardInputs
public import TiltedIsing.Impl.RG.WardChartTransfer
public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePhysicalRow
public import TiltedIsing.Impl.Reference.NativeUVCalibrationHolomorphy
public import TiltedIsing.Impl.Reference.C3WardCompactProfiles
import all TiltedIsing.Impl.RG.WardTerminalProfilePoisson

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- The tested profiles have uniform calibrated endpoint budgets on one
complex disc. Both source labels use their own native density calibration,
and the profile norm constants precede the torus period and coupling. -/
theorem selectedWardComplexProfileMass_of_compactFourier
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b),
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D / 2
    ∀ (w₁ w₂ : ℤˣ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
      HasCompactSupport (packet8ProfileFourier J₁) → HasCompactSupport (packet8ProfileFourier J₂) →
      let ω : Fin 2 → ℤˣ := ![w₁, w₂]
      let cal (k : Fin 2) (g : ℂ) := (c : ℂ)⁻¹ * packet7C3WardLabelCalibration D g (ω k)
      let f (k : Fin 2) (L : ℝ) := packet7C3WardPeriodizedFourier D L
        (packet8ProfileFourier (if k = 0 then J₁ else J₂))
      ∃ (A : ℝ) (B : Fin 2 → ℝ), 0 ≤ A ∧ (∀ k, 0 ≤ B k) ∧
        ∀ᶠ L : Ici (1 : ℝ) in atTop, ∃ S : Fin 2 → Finset (ℤ × ℤ),
          letI : Fact (0 < c*L.val) :=
            ⟨mul_pos (packet7C3PositionScale_pos D) (zero_lt_one.trans_le L.property)⟩
          let J k := packet7C3WardSpatialProfile (c*L.val) (S k) (f k L.val)
          (∀ k p, p ∉ S k → f k L.val p = 0) ∧
          ∃ Q : ℝ≥0∞, (∀ z, ‖J 1 z‖ₑ ≤ Q) ∧
          ∀ g ∈ ball (0 : ℂ) d,
            (∀ k, ‖cal k g‖ₑ * (∫⁻ z, ‖J k z‖ₑ) ≤ ENNReal.ofReal (B k)) ∧
            ‖(2 : ℂ) * cal 0 g * cal 1 g‖ₑ * ((∫⁻ z, ‖J 0 z‖ₑ)*Q) ≤ ENNReal.ofReal A := by
  obtain ⟨d, hd, hCalibration⟩ := selectedNativeInitialCalibration_analyticOnNhd_on_disc P
  refine ⟨d/2, half_pos hd, ?_⟩
  intro i D c w₁ w₂ J₁ J₂ hc₁ hc₂ ω cal f
  have hρ : closedBall (0 : ℂ) (d/2) ⊆ ball 0 d := closedBall_subset_ball (half_lt_self hd)
  have hCalAnalytic (k : Fin 2) : AnalyticOnNhd ℂ (cal k) (ball 0 d) := by
    have h := (hCalibration i (ω k)).1
    have hCal : AnalyticOnNhd ℂ (fun g => packet7C3WardLabelCalibration D g (ω k)) (ball 0 d) :=
      (analyticOnNhd_const.mul h).inv
        (fun g hg => mul_ne_zero (Complex.ofReal_ne_zero.mpr (packet7C3Parameters D).sqrtDisc_pos.ne')
          ((hCalibration i (ω k)).2 g hg))
    exact analyticOnNhd_const.mul hCal
  have hNormBound (k : Fin 2) :
      ∃ M : ℝ, ∀ g ∈ closedBall (0 : ℂ) (d/2), ‖cal k g‖ ≤ M :=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn ((hCalAnalytic k).continuousOn.mono hρ)
  choose M hM using hNormBound
  obtain ⟨B₀,P₀,h₀⟩ := supportedProfileNorms D J₁ hc₁
  obtain ⟨B₁,P₁,h₁⟩ := supportedProfileNorms D J₂ hc₂
  let N : Fin 2 → ℝ := ![B₀,B₁]
  let mass (k : Fin 2) := ENNReal.ofReal (M k) * ENNReal.ofReal (N k)
  let pair := 2 * ENNReal.ofReal (M 0) * ENNReal.ofReal (M 1) *
    (ENNReal.ofReal B₀ * ENNReal.ofReal P₁)
  have hMass (k : Fin 2) : mass k ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hPair : pair ≠ ⊤ := by
    dsimp only [pair]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  refine ⟨pair.toReal, fun k => (mass k).toReal, ENNReal.toReal_nonneg, fun _ => ENNReal.toReal_nonneg, ?_⟩
  have hc : 0 < c := packet7C3PositionScale_pos D
  filter_upwards [eventually_ge_atTop (⟨max 1 (1/c), le_max_left ..⟩ : Ici (1 : ℝ))] with L hL
  have hLp := zero_lt_one.trans_le L.property
  have hSide : 1 ≤ c*L.val := by
    have he := (le_max_right (1 : ℝ) (1/c)).trans hL
    simpa [mul_comm] using (div_le_iff₀ hc).mp he
  let _ : Fact (0 < c*L.val) := ⟨mul_pos hc hLp⟩
  obtain ⟨S₀,hS₀,hB₀,_⟩ := h₀ L.val hLp hSide
  obtain ⟨S₁,hS₁,hB₁,hP₁⟩ := h₁ L.val hLp hSide
  let S : Fin 2 → Finset (ℤ × ℤ) := ![S₀,S₁]
  let J (k : Fin 2) := packet7C3WardSpatialProfile (c*L.val) (S k) (f k L.val)
  have hS : ∀ k p, p ∉ S k → f k L.val p = 0 := by
    intro k
    fin_cases k
    · exact hS₀
    · exact hS₁
  have hJ (k : Fin 2) : (∫⁻ z, ‖J k z‖ₑ) ≤ ENNReal.ofReal (N k) := by
    fin_cases k
    · exact hB₀
    · exact hB₁
  have hn (g : ℂ) (hg : g ∈ ball (0 : ℂ) (d/2)) (k : Fin 2) :
      ‖cal k g‖ₑ ≤ ENNReal.ofReal (M k) := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hM k g (ball_subset_closedBall hg))
  refine ⟨S, hS, ENNReal.ofReal P₁, hP₁, fun g hg => ⟨?_, ?_⟩⟩
  · intro k
    rw [ENNReal.ofReal_toReal (hMass k)]
    exact mul_le_mul' (hn g hg k) (hJ k)
  · rw [ENNReal.ofReal_toReal hPair, enorm_mul, enorm_mul, show ‖(2 : ℂ)‖ₑ = 2 by rw [← ofReal_norm, Complex.norm_two]; norm_num]
    exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (hn g hg 0)) (hn g hg 1))
      (mul_le_mul' (hJ 0) le_rfl)

/-- The tested profiles have uniform calibrated endpoint budgets on one
complex disc. Both source labels use their own native density calibration,
and the profile norm constants precede the torus period and coupling. -/
theorem selectedWardComplexProfileMass_of_supportedProfiles
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b),
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D / 2
    ∀ (r : ℝ) (a b : Bool) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
      Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
      let ω : Fin 2 → ℤˣ := ![packet8ChiralitySign a,packet8ChiralitySign b]
      let cal (k : Fin 2) (g : ℂ) := (c : ℂ)⁻¹ * packet7C3WardLabelCalibration D g (ω k)
      let f (k : Fin 2) (L : ℝ) := packet7C3WardPeriodizedFourier D L
        (packet8ProfileFourier (if k = 0 then J₁ else J₂))
      ∃ (A : ℝ) (B : Fin 2 → ℝ), 0 ≤ A ∧ (∀ k, 0 ≤ B k) ∧
        ∀ᶠ L : Ici (1 : ℝ) in atTop, ∃ S : Fin 2 → Finset (ℤ × ℤ),
          letI : Fact (0 < c*L.val) :=
            ⟨mul_pos (packet7C3PositionScale_pos D) (zero_lt_one.trans_le L.property)⟩
          let J k := packet7C3WardSpatialProfile (c*L.val) (S k) (f k L.val)
          (∀ k p, p ∉ S k → f k L.val p = 0) ∧
          ∃ Q : ℝ≥0∞, (∀ z, ‖J 1 z‖ₑ ≤ Q) ∧
          ∀ g ∈ ball (0 : ℂ) d,
            (∀ k, ‖cal k g‖ₑ * (∫⁻ z, ‖J k z‖ₑ) ≤ ENNReal.ofReal (B k)) ∧
            ‖(2 : ℂ) * cal 0 g * cal 1 g‖ₑ * ((∫⁻ z, ‖J 0 z‖ₑ)*Q) ≤ ENNReal.ofReal A := by
  obtain ⟨d, hd, h⟩ := selectedWardComplexProfileMass_of_compactFourier P
  refine ⟨d, hd, ?_⟩
  intro i D c r a b ψ J₁ J₂ hTest
  have hc₁ : HasCompactSupport (packet8ProfileFourier J₁) := by
    apply HasCompactSupport.of_support_subset_isCompact (hTest.2.1.image continuous_neg)
    intro p hp
    refine ⟨-p, subset_closure ?_, neg_neg p⟩
    intro hz
    apply hp
    simpa [hz] using hTest.2.2.2.1 (-p)
  exact h i (packet8ChiralitySign a) (packet8ChiralitySign b) J₁ J₂ hc₁ hTest.2.2.2.2.2.1

end TiltedIsing.Impl.RG.Weak51.WardMerger
