-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRowsAtKinetic
import TiltedIsing.Impl.RG.SelectedFiniteWindowMovingKineticEnvelope
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRowsAtVacuum
import TiltedIsing.Impl.RG.FiniteWindowTwoSourceSignedDictionary

/-! # Auxiliary kinetic and vacuum budgets from one prepared ordinary envelope -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- At each positive depth the same auxiliary tables provide the absolute
kinetic price and the vacuum logarithm. The smallness radius and the minimum
degree weight are chosen independently of the window and depth. -/
theorem selected_p267AuxiliaryBudgets_of_rowsAt_wordEnvelope
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∃ ρmin > 0, ∀ κ ρ C : ℝ, 0 < κ → κ ≤ κ₀ → ρmin ≤ ρ → 0 ≤ C →
    ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g L : ℝ)
      (hL : 0 < L) (M j : ℕ), |g| < d →
      let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
      let t := ENNReal.ofReal (C*|g|)
      ‖zAt w g j‖ ≤ 1/2 →
      (∀ᶠ S : ℝ in atTop, scalarPart (ordinary w g j S) = 0) →
      ∀ (V : ℝ → ∀ y : SectorWord 0, VM y.1 0) (e : PlaneInputIndex → ℝ≥0∞),
        (∀ p, e p < ⊤) →
        (∑' p, envelopeActivity ρ 1 j e p) ≤ t →
        (∀ᶠ S : ℝ in atTop, ∃ hS : 0 < S,
          RowsAt w g κ ρ j S hS t t (V S) ∧ ∀ p, WordMassAt w κ j S hS (V S) p ≤ e p) →
        VacLog w g j ∧
        ∃ E : (Σ r, FiniteWindowGroupedCutIndex r) → ℝ≥0∞,
          (∑' p, E p) ≤ ENNReal.ofReal ((packet7C3Parameters w.D).sqrtDisc / 201) ∧
          ∀ᶠ S : ℝ in atTop, ∃ hS : 0 < S, ∀ p,
            ‖finiteWindowGroupedKineticTerm ⟨w.D,S,hS,w.M⟩ (zAt w g j) j
              (finiteWindowOrdinaryAsPlaneWords (V S)) p‖ₑ ≤ E p := by
  obtain ⟨B, Γ, κ₀, K, hB, hΓ, hκ₀, hK, hPrice⟩ :=
    finiteWindowGroupedKineticEnvelope_of_preStop_wordPrice P
  obtain ⟨Γv, θ, hΓv, hθ, hVac⟩ := rowsAt_vacuumLog_of_small_mass P
  have hΓs : 0 ≤ Real.sqrt Γ := Real.sqrt_nonneg _
  let ρmin := max (2 + 4 * Real.sqrt Γ) (16 * Real.sqrt Γv)
  have hρmin : 0 < ρmin := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨κ₀, hκ₀, ρmin, hρmin, ?_⟩
  intro κ ρ C hκ hκmax hρmin' hC
  have hρ : 0 < ρ := hρmin.trans_le hρmin'
  have hρ₁ : 2 + 4*Real.sqrt Γ ≤ ρ := (le_max_left _ _).trans hρmin'
  have hΓ' : Γ ≤ (ρ/2)^2 := by
    have hSq := Real.sq_sqrt (zero_le_one.trans hΓ)
    nlinarith only [hSq, sq_nonneg (ρ/2-Real.sqrt Γ),
      mul_nonneg hΓs (show 0 ≤ ρ/2-Real.sqrt Γ by linarith)]
  let k := 32 * nativePositionTorusTrimCost κ + 96
  have hk : 0 ≤ k := by unfold k nativePositionTorusTrimCost; positivity
  have hBΓ : 0 ≤ 2*(B/Γ) := by positivity [zero_lt_one.trans_le hΓ]
  let A := 1 + 4*(B/Γ)*C + k*(1+K.toReal)*C + θ*(2*C)
  have h₁ : 0 ≤ 4*(B/Γ)*C := by positivity [zero_lt_one.trans_le hΓ]
  have h₂ : 0 ≤ k*(1+K.toReal)*C := by positivity
  have h₃ : 0 ≤ θ*(2*C) := by positivity
  have hA : 0 < A := by dsimp only [A]; linarith only [h₁,h₂,h₃]
  refine ⟨(1/201)/A, div_pos (by norm_num) hA, ?_⟩
  intro i g L hL M j hg w t hz hScalar V e he hActivity hRows
  have hSmall : A*|g| ≤ 1/201 := by
    have h := (lt_div_iff₀ hA).mp hg
    simpa only [mul_comm A] using h.le
  have hG₁ : 4*(B/Γ)*C*|g| ≤ 1/201 := by
    refine (mul_le_mul_of_nonneg_right ?_ (abs_nonneg g)).trans hSmall
    dsimp only [A]
    linarith only [h₂,h₃]
  have hG₂ : k*(1+K.toReal)*C*|g| ≤ 1/201 := by
    refine (mul_le_mul_of_nonneg_right ?_ (abs_nonneg g)).trans hSmall
    dsimp only [A]
    linarith only [h₁,h₃]
  have hG₃ : θ*(2*C)*|g| ≤ 1/201 := by
    refine (mul_le_mul_of_nonneg_right ?_ (abs_nonneg g)).trans hSmall
    dsimp only [A]
    linarith only [h₁,h₂]
  have h₂t : 2*t = ENNReal.ofReal (2*(C*|g|)) := by
    change 2 * ENNReal.ofReal (C*|g|) = _
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  have ht : t+t < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
  have hVacSmall : ENNReal.ofReal θ * (t+t) ≤ (2 : ℝ≥0∞)⁻¹ := by
    rw [← two_mul, h₂t, ← ENNReal.ofReal_mul hθ.le, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2)]
    apply ENNReal.ofReal_le_ofReal
    linarith only [hG₃]
  refine ⟨?_, ?_⟩
  · filter_upwards [hRows, hScalar, eventually_ge_atTop ((2:ℝ)^j)]
      with S hS hZero hSize
    obtain ⟨hS, hRows, _⟩ := hS
    have hSide : 1 ≤ ((2:ℝ)^j)⁻¹*S := by
      rw [← div_eq_inv_mul, le_div_iff₀ (by positivity : (0:ℝ) < 2^j), one_mul]
      exact hSize
    exact (hVac i g κ ρ L S hL hS M j t t (V S) hκ.le
      ((le_max_right _ _).trans hρmin') hSide hz ht hVacSmall hRows hZero).1
  · have hSeriesSmall : ENNReal.ofReal (2*(B/Γ)) *
        (2*(∑' p, envelopeActivity ρ 1 j e p)) ≤ (2 : ℝ≥0∞)⁻¹ := by
      refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hActivity)).trans ?_
      rw [h₂t, ← ENNReal.ofReal_mul hBΓ, ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2)]
      apply ENNReal.ofReal_le_ofReal
      linarith only [hG₁]
    have hKReal : ENNReal.ofReal (1+K.toReal) = 1+K := by
      rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
        ENNReal.ofReal_toReal hK.ne]
    have hkReal : ENNReal.ofReal k =
        (32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) + 96) *
          ENNReal.ofReal (((1:ℝ)^2)⁻¹) := by
      have hn : 0 ≤ nativePositionTorusTrimCost κ := by
        unfold nativePositionTorusTrimCost
        positivity
      change ENNReal.ofReal (32 * nativePositionTorusTrimCost κ + 96) = _
      rw [ENNReal.ofReal_add (by positivity) (by norm_num),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 32)]
      norm_num
    have hPriceSmall : (32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) + 96) *
        ENNReal.ofReal (((1:ℝ)^2)⁻¹) *
        ((1+K)*(∑' p, envelopeActivity ρ 1 j e p)) ≤ ENNReal.ofReal (1/201) := by
      rw [← hkReal, ← hKReal]
      refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hActivity)).trans ?_
      change ENNReal.ofReal k * (ENNReal.ofReal (1+K.toReal) * ENNReal.ofReal (C*|g|)) ≤ _
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1+K.toReal),
        ← ENNReal.ofReal_mul hk]
      apply ENNReal.ofReal_le_ofReal
      linarith only [hG₂]
    obtain ⟨E, hSmall, hBound⟩ := hPrice i j κ 1 ρ e hκ hκmax one_pos hρ
      (by linarith only [hρ₁,hΓs]) hΓ' (by linarith only [hρ₁]) he hSeriesSmall hPriceSmall
    refine ⟨E, hSmall, ?_⟩
    filter_upwards [hRows, packet8_fixedShell_eventually_lt_jointStop w.D j]
      with S hS hStop
    obtain ⟨hS, _, hWord⟩ := hS
    exact ⟨hS, hBound S hS M (zAt w g j) (finiteWindowOrdinaryAsPlaneWords (V S))
      (hStop hS M) hz (fun q _ _ _ => hWord q)⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
