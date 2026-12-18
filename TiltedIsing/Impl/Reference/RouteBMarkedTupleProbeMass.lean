-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeColumnBareContact
public import TiltedIsing.Impl.Reference.PositionConnectedContactSeries
public import TiltedIsing.Impl.Reference.PositionTorusTupleMass
import TiltedIsing.Impl.Reference.PositionConnectedContactScale
import all TiltedIsing.Impl.Reference.PositionPlaneConnectedSeries
import TiltedIsing.Impl.Reference.SquareChartConnectedSeries
import Mathlib.Tactic

import TiltedIsing.Impl.Reference.NativeSeedProbeMass

/-! # Period-uniform probe bound for a positive-order untrimmed marked tuple -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock

/-- A positive-order tuple of untrimmed marked rows carries the same
geometric ordinary-order price as its contact. The read uses the actual
native probe on each paired outgoing word. -/
theorem routeB_torusMarkedTupleProbe_enorm_le_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := (packet7InitialRadius D / 2) * L
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)]
        (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L →
      Real.pi / T L ≤ R →
      ∀ {r : ℕ} {f src : Fin (r+1) → ℕ}
        (β : ∀ i, Fin (f i) → Bool × Bool), 0 < r →
      ∀ (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ i l, (dirs i l).length ≤ 2) → (∀ i, Even (f i)) →
      ∀ (keep : Fin 1 ≃ Σ i, Fin (src i))
        (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
        [∀ i, IsFiniteMeasure (U i).variation]
        (d : Fin (r+1) → ℂ) (b₀ : ℂ) (a A : ℝ), 0 < a → a + 4*Real.sqrt Γ ≤ A →
      ∀ (w : ℤˣ) (amp : ℂ),
      let row (K : NativePositionRetainedSubset f β) :=
        K.coefficient (nativePositionShellGeometryT D g j L) root dirs keep U d b₀
      let read (K : NativePositionRetainedSubset f β) :=
        nativeOutgoingProbe D g w L (j+1)
          (nativeSuccessorPairedJetWord (packet7InitialRadius D) L (T L) amp
            K.colors (K.directions dirs) (row K))
      let price := 2 * ‖nativeDivisor D g (j+1)‖⁻¹ *
        (packet7InitialRadius D / 2)⁻¹^2 * ‖amp‖⁻¹^2 / a^2
      (∑' K, ‖read K‖ₑ) ≤ ENNReal.ofReal price * ‖b₀‖ₑ * ENNReal.ofReal θ^r *
        ∏ k, nativeJetMass (T L) κ A R R (dirs k) (d k ^ (f k/2) • U k) := by
  obtain ⟨B, Γ, κ₀, hB, hΓ, hκ₀, hBudget⟩ :=
    selectedPositionTorusConnectedTuple_engineeringMass_of_inputMass P
  let θ := B/Γ
  have hθ : 0 < θ := div_pos hB (zero_lt_one.trans_le hΓ)
  refine ⟨2*θ, Γ, κ₀, by positivity, hΓ, hκ₀, ?_⟩
  intro i g j D R T hz L hL _ _ κ hκ hcap hn hπ r f src β hr root dirs hDirs hEven keep U _
    d b₀ a A ha hReserve w amp row read price
  have hR : 0 < R := by dsimp [R]; positivity
  let Win (k : Fin (r+1)) :=
    ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (R • y) ∂(U k).variation
  let Wout (K : NativePositionRetainedSubset f β) :=
    ENNReal.ofReal ((a*Real.sqrt R)^K.degree * R^ordinaryJetOrder (K.directions dirs)) *
      ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (R • y) ∂(row K).variation
  let C := (‖b₀ * (r.factorial : ℂ)⁻¹ * ∏ k, d k ^ (f k/2)‖ₑ *
      ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r))) *
      ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * θ^r * A^(∑ k, f k))
  obtain ⟨hFinite, hbudget⟩ := ((hBudget i g j hz hL κ hκ hcap β hr root dirs hDirs hEven
    keep d b₀ a A ha.le hReserve).1 U)
  change (∑' K, Wout K) ≤ (∏ k, Win k) * C at hbudget
  have hsrc : 1 = ∑ i, src i := by
    simpa only [Fintype.card_fin, Fintype.card_sigma] using Fintype.card_congr keep
  have hA : 0 ≤ A := (by positivity : 0 ≤ a + 4*Real.sqrt Γ).trans hReserve
  have hScale := nativePositionConnectedContact_engineeringScale_le hr f
    (fun i => ordinaryJetOrder (dirs i)) src hsrc R A θ hR hA hθ.le d b₀ Win
  have hmass (K : NativePositionRetainedSubset f β) :
      nativeJetMass (T L) κ a R R (K.directions dirs) (row K) = ENNReal.ofReal R⁻¹ * Wout K := by
    have hweight :
        a^K.degree * (Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs)+1) / R^2 =
          R⁻¹ * ((a * Real.sqrt R)^K.degree * R^ordinaryJetOrder (K.directions dirs)) := by
      rw [pow_add, pow_one, mul_pow]
      field_simp
    dsimp only [Wout]
    rw [nativeJetMass, ← mul_assoc (ENNReal.ofReal R⁻¹),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ R⁻¹), hweight] <;> rfl
  have hRead (K : NativePositionRetainedSubset f β) :
      ‖read K‖ₑ ≤ ENNReal.ofReal price * (ENNReal.ofReal R⁻¹ * Wout K) := by
    letI : IsFiniteMeasure (row K).variation := hFinite K
    have h := nativeOutgoingProbe_pairedJetWord_enorm_le_mass D g w L (T L) hn (j+1)
      amp K.colors (K.directions dirs) (row K) (T L) κ a R R hκ ha hR hπ
    have hRatio : L / T L = (packet7InitialRadius D / 2)⁻¹ := by
      dsimp only [T]
      rw [div_mul_eq_div_div_swap, div_self hL.ne', one_div]
    rw [hRatio, hmass] at h
    exact h
  calc
    _ ≤ ∑' K, ENNReal.ofReal price * (ENNReal.ofReal R⁻¹ * Wout K) :=
      ENNReal.tsum_le_tsum hRead
    _ ≤ ENNReal.ofReal price * (ENNReal.ofReal R⁻¹ * ((∏ k, Win k) * C)) := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hbudget)
    _ ≤ ENNReal.ofReal price * (ENNReal.ofReal R⁻¹ *
        (‖b₀‖ₑ * ENNReal.ofReal (R^2/R^1) * ENNReal.ofReal (2*θ)^r *
          ∏ k, ENNReal.ofReal (A^(f k) * (Real.sqrt R)^(f k) *
            R^(ordinaryJetOrder (dirs k)+src k) / R^2) *
              (‖d k ^ (f k/2)‖ₑ * Win k))) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hScale)
    _ = _ := by
      have hcancel : ENNReal.ofReal R⁻¹ * ENNReal.ofReal (R^2/R^1) = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
        congr 1
        field_simp
      let E := ∏ k, ENNReal.ofReal (A^(f k) * (Real.sqrt R)^(f k) *
        R^(ordinaryJetOrder (dirs k)+src k) / R^2) * (‖d k ^ (f k/2)‖ₑ * Win k)
      calc
        _ = ENNReal.ofReal price * ‖b₀‖ₑ * ENNReal.ofReal (2*θ)^r *
            (ENNReal.ofReal R⁻¹ * ENNReal.ofReal (R^2/R^1)) * E := by dsimp only [E]; ac_rfl
        _ = _ := by
          rw [hcancel, mul_one]
          simp only [E, nativeJetMass, Win, VectorMeasure.variation_smul, lintegral_smul_measure,
            ENNReal.smul_def, smul_eq_mul, ← enorm_eq_nnnorm] <;> rfl

end TiltedIsing.Impl.Reference.Packet7R1
