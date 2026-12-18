-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinTrim
import all TiltedIsing.Impl.RG.DensityTransferTerminalMasked
import all TiltedIsing.Impl.Reference.PositionTorusConnectedTrim
import all TiltedIsing.Impl.Reference.PositionTorusSmallDiscCarry

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- A connected transfer tuple carrying two source slots is priced at
the next receiving scale after field division. This applies when the
first vertex is an earlier join and the other vertices are ordinary. -/
theorem selectedFiniteWindowTwoSourceConnectedStep_mass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T := packet7InitialRadius D / 2 * L
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
      letI : Fact (0 < (R/2)*T) := ⟨mul_pos (by positivity) Fact.out⟩
      ‖nativeStepRatio D g j‖ ≤ 1/201 → 1 ≤ R*L →
      ∀ (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ → 100 * Real.sqrt Γ ≤ ρ →
      ∀ {r : ℕ} {f src : Fin (r+1) → ℕ} (β : ∀ k, Fin (f k) → Bool × Bool), 0 < r →
        ∀ (root : Fin (r+1)) (dirs : ∀ k, Fin (f k) → List (Fin 2))
          (keep : Fin 2 ≃ Σ k, Fin (src k)) (U : ∀ k, VM (f k) (src k)),
          (∀ k l, (dirs k l).length ≤ 2) → (∀ k, 0 < f k) →
          (∀ k, (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x)
            ∂(U k).variation) < ⊤) →
          let ν (K : NativePositionRetainedSubset f β) := K.coefficient
            (selectedTorusGeometryAtRatio D (nativeStepRatio D g j) j L)
            root dirs keep U (fun _ => 1) 1
          let d := (nativeDivisor D g j)⁻¹
          nativeJetFamilyMass (fun K : NativePositionRetainedSubset f β => K.degree)
            T κ ρ (R/2) (R/2) (fun K => K.directions dirs) (fun K => d^(K.degree/2) • ν K) ≤
              128 * ENNReal.ofReal θ ^ r * ∏ k, nativeJetMass T κ ρ R R (dirs k) (U k) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hPretrim⟩ :=
    selectedFiniteWindowConnectedTuple_pretrimMass_of_inputMass_atRatio P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j L hL D R T hz hSide κ ρ hκ hCap hρΓ r f src β hr root dirs keep U hDirs hf hU ν d
  have hR : 0 < R := by dsimp [R]; positivity
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) Fact.out⟩
  have hρ : 0 ≤ ρ := (by positivity : 0 ≤ 100 * Real.sqrt Γ).trans hρΓ
  let a := ρ * Real.sqrt (‖d‖ / 2)
  have hInv : ‖d‖ ≤ 201/200 := nativeDivisor_inv_norm_le_of_smallStepRatio D g j hz
  have hSqrt : Real.sqrt (‖d‖/2) ≤ 3/4 :=
    (Real.sqrt_le_left (by norm_num)).2 (by linarith)
  have hReserve : a + 4*Real.sqrt Γ ≤ ρ := by
    dsimp [a]
    linarith [mul_le_mul_of_nonneg_left hSqrt hρ, Real.sqrt_nonneg Γ]
  let dOut (K : NativePositionRetainedSubset f β) := K.directions dirs
  have hHalf :
      nativeJetFamilyMass _ T κ ρ (R/2) (R/2) dOut (fun K => d^(K.degree/2) • ν K) ≤
      nativeJetFamilyMass _ T κ ρ (R/2) R dOut (fun K => d^(K.degree/2) • ν K) := by
    apply ENNReal.tsum_le_tsum
    intro K
    unfold nativeJetMass
    apply mul_le_mul' le_rfl
    refine lintegral_mono fun x => ?_
    have h := torusSteinerWeight_half_le ((R/2)*T) (R*T) κ (by ring) hκ ((R/2) • x)
    rw [smul_smul, show (2 : ℝ) ^ (1 : ℕ) * (R/2) = R by ring] at h
    exact h
  refine hHalf.trans ((torusPretrim_family_mass_le _ (fun K => K.degree_even) dOut
    T κ ρ R hρ hR d ν).trans ?_)
  have hFactor : 4/R^2 * R^2 = 4 := by field_simp
  rw [hFactor, show ENNReal.ofReal (4 : ℝ) = 4 by norm_num]
  have hFull := hPretrim i (nativeStepRatio D g j) κ a ρ j L hL hκ hCap (by positivity)
    hReserve (hz.trans (by norm_num)) hSide β hr root dirs keep U 1 hDirs hf hU
  have hWeight (K : NativePositionRetainedSubset f β) :
      nativeJetMass T κ a R R (dOut K) (ν K) =
        ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (dOut K))) *
          ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(ν K).variation := by
    unfold nativeJetMass
    rw [pow_add, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero 2 hR.ne')]
    simp only [mul_pow]
    rfl
  change (∑' K, nativeJetMass T κ a R R (dOut K) (ν K)) ≤ _ at hFull
  simp only [hWeight, enorm_one, mul_one] at hFull
  exact (mul_le_mul' (show (4 : ℝ≥0∞) ≤ 4 from le_rfl) hFull).trans_eq (by ring)

/-- The connected prices sum over the ordered ordinary tuples.
The ordinary mass is shared by every connected order of the same step. -/
theorem twoSourceConnectedStep_tsum_le_of_tupleMass
    {I : Type} (ordinary : I → ℝ≥0∞) (joint θ e : ℝ≥0∞)
    (row : (n : ℕ) → (Fin (n+1) → I) → ℝ≥0∞)
    (hOrdinary : (∑' v, ordinary v) ≤ e)
    (hPrice : ∀ n p, row n p ≤ 128 * joint * θ^(n+1) * ∏ i, ordinary (p i)) :
    (∑' n, ∑' p, row n p) ≤ 128 * joint * (θ*e) * (1-θ*e)⁻¹ := by
  calc
    _ ≤ ∑' n : ℕ, 128 * joint * (θ*e)^(n+1) := by
      apply ENNReal.tsum_le_tsum
      intro n
      refine (ENNReal.tsum_le_tsum (hPrice n)).trans ?_
      rw [ENNReal.tsum_mul_left, tsum_terminalInputProduct (I := fun _ : Fin (n+1) => I) (fun _ => ordinary),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, mul_assoc]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left' hOrdinary _))
    _ = _ := by
      simp_rw [pow_succ', ← mul_assoc]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
