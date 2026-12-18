-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowJointTupleAtRatio
public import TiltedIsing.Impl.RG.SelectedPlaneSeedAndStep
public import TiltedIsing.Impl.Reference.PositionTorusTrimMass
import all TiltedIsing.Impl.Reference.PositionTorusConnectedTrim
import TiltedIsing.Impl.Reference.PositionTorusSmallDiscCarry
public import TiltedIsing.Impl.Reference.NativeColumnCarry

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

private theorem positiveTrim_mass_le_of_incoming
    {I : Type*} {f : I → ℕ} {m : ℕ} {dirs : ∀ i, Fin (f i) → List (Fin 2)}
    (trim : ∀ i, NativePositionTrim (f i) m (dirs i))
    (hf : ∀ i, 0 < f i) (he : ∀ i, Even (f i))
    (T κ ρ R : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hR : 0 < R) (hκ : 0 < κ) (hρ : 0 ≤ ρ) (ζ : ℂ)
    (U : ∀ i, VM (f i) m) (hU : ∀ i, IsFiniteMeasure (U i).variation) :
    let a := ρ * Real.sqrt (‖ζ⁻¹‖ / 2)
    nativeJetFamilyMass (fun l : NativePositionTrimFamilyLabel trim => f l.1)
      T κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2)
      (nativePositionTrimFamily trim (nativePositionTrimGeometryT T R hR) ζ U) ≤
      32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) *
        nativeJetFamilyMass f T κ a R R dirs U := by
  intro a
  have hIncoming := torusPretrim_family_mass_le f he dirs T κ ρ R hρ hR ζ⁻¹ U
  have hWeight (i : I) :
      ENNReal.ofReal (4 / R^2 * R^m) *
        ENNReal.ofReal ((a * Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i))) =
      4 * ENNReal.ofReal (a^(f i) * (Real.sqrt R)^(f i) *
        R^(ordinaryJetOrder (dirs i) + m) / R^2) := by
    have hFour : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
    rw [hFour, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    rw [mul_pow, pow_add]
    ring
  have hPretrim : nativeJetFamilyMass f T κ ρ (R/2) R dirs (fun i => ζ⁻¹^(f i/2) • U i) ≤
      4 * nativeJetFamilyMass f T κ a R R dirs U := by
    refine hIncoming.trans_eq ?_
    unfold nativeJetFamilyMass nativeJetMass
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    congr 1 with i
    rw [← mul_assoc, hWeight, mul_assoc]
  calc
    _ ≤ 8 * ENNReal.ofReal (nativePositionTorusTrimCost κ) *
        nativeJetFamilyMass f T κ ρ (R/2) R dirs (fun i => ζ⁻¹^(f i/2) • U i) :=
      nativePositionTrimFamily_torus_mass_le trim hf T κ ρ R hR hκ hρ ζ U hU
    _ ≤ _ := by
      refine (mul_le_mul' le_rfl hPretrim).trans_eq ?_
      ring

private theorem positiveFamily_mass_le {I : Type*} {f : I → ℕ} {m : ℕ}
    (T κ a R : ℝ) [Fact (0 < R*T)] (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (U : ∀ i, VM (f i) m) :
    nativeJetFamilyMass (fun i : {i // 0 < f i} => f i.val) T κ a R R
      (fun i => dirs i.val) (fun i => U i.val) ≤ nativeJetFamilyMass f T κ a R R dirs U := by
  unfold nativeJetFamilyMass
  exact ENNReal.tsum_comp_le_tsum_of_injective (f := fun i : {i // 0 < f i} => i.val)
    Subtype.val_injective (fun i => nativeJetMass T κ a R R (dirs i) (U i))

/-- The positive-field part of an earlier join has a product mass bound
at the next receiving scale, with both source slots retained. -/
theorem selectedFiniteWindowEarlierJoin_positiveTrim_mass_le_of_inputMass_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (z ζ : ℂ) (κ ρ A : ℝ) (j : ℕ)
      (L : ℝ) (hL : 0 < L),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T := packet7InitialRadius D / 2 * L
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
      letI : Fact (0 < (R/2)*T) := ⟨mul_pos (by positivity) Fact.out⟩
      0 < κ → κ ≤ κ₀ → 0 ≤ ρ → ρ * Real.sqrt (‖ζ⁻¹‖ / 2) + 4*Real.sqrt Γ ≤ A →
      ‖z‖ ≤ 1/2 → 1 ≤ R*L →
      ∀ {r : ℕ} {f src : Fin (r+1) → ℕ} (β : ∀ k, Fin (f k) → Bool × Bool), 0 < r →
        ∀ (root : Fin (r+1)) (dirs : ∀ k, Fin (f k) → List (Fin 2))
          (keep : Fin 2 ≃ Σ k, Fin (src k)) (U : ∀ k, VM (f k) (src k)) (factor : ℂ),
          (∀ k l, (dirs k l).length ≤ 2) → (∀ k, 0 < f k) →
          (∀ k, (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x)
            ∂(U k).variation) < ⊤) →
          let I := {K : NativePositionRetainedSubset f β // 0 < K.degree}
          let ν (K : I) := K.val.coefficient (selectedTorusGeometryAtRatio D z j L)
            root dirs keep U (fun _ => 1) factor
          let trim (K : I) := nativePositionTrimOfPositiveAtMostTwo
            (K.val.directions dirs) K.val.degree_even K.property le_rfl
          nativeJetFamilyMass (fun l : NativePositionTrimFamilyLabel trim => l.1.val.degree)
            T κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2)
            (nativePositionTrimFamily trim (nativePositionTrimGeometryT T R (by positivity)) ζ ν) ≤
              (1024 * ENNReal.ofReal (nativePositionTorusTrimCost κ)) *
                (‖factor‖ₑ * ENNReal.ofReal θ ^ r * ∏ k, nativeJetMass T κ A R R (dirs k) (U k)) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hPretrim⟩ :=
    selectedFiniteWindowConnectedTuple_pretrimMass_of_inputMass_atRatio P
  obtain ⟨B, Γ', κ₀', hB, hΓ', hκ₀', hEngineering⟩ :=
    selectedFiniteWindowJointTuple_engineeringMass_of_inputMass_atRatio P
  refine ⟨θ, Γ, min κ₀ κ₀', hθ, hΓ, lt_min hκ₀ hκ₀', ?_⟩
  intro i z ζ κ ρ A j L hL D R T hκ hCap hρ hReserve hz hPeriod r f src β hr root dirs keep U
    factor hDirs hf hU I ν trim
  let a := ρ * Real.sqrt (‖ζ⁻¹‖ / 2)
  have hR : 0 < R := by dsimp [R]; positivity
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) Fact.out⟩
  have hFinite (K : I) : IsFiniteMeasure (ν K).variation := by
    have h := (hEngineering i z κ j L hL hκ.le (hCap.trans (min_le_right ..)) hz hPeriod
      0 (4 * Real.sqrt Γ') (by norm_num)).1 β hr (by simp) root dirs keep U factor hDirs hf hU
    exact h.1 K.val
  refine (positiveTrim_mass_le_of_incoming trim (fun K => K.property)
    (fun K => K.val.degree_even) T κ ρ R hR hκ hρ ζ ν hFinite).trans ?_
  have hFull := hPretrim i z κ a A j L hL hκ.le (hCap.trans (min_le_left ..)) (by positivity)
    hReserve hz hPeriod β hr root dirs keep U factor hDirs hf hU
  let fullν (K : NativePositionRetainedSubset f β) :=
    K.coefficient (selectedTorusGeometryAtRatio D z j L) root dirs keep U (fun _ => 1) factor
  have hPart := positiveFamily_mass_le T κ a R (fun K : NativePositionRetainedSubset f β =>
    K.directions dirs) fullν
  refine (mul_le_mul' le_rfl (hPart.trans hFull)).trans_eq ?_
  ring

/-- The uncontracted part of a two-source transfer contracts in the
receiving norm at the actual native field divisor. -/
theorem nativeReceivingTwoSourceCarry_mass_le_of_smallStepRatio
    (w : Window) (g : ℂ) (j : ℕ) (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ)
    (hz : ‖nativeStepRatio w.D g j‖ ≤ 1/201)
    {I : Type*} {f : I → ℕ} {dirs : ∀ i, Fin (f i) → List (Fin 2)}
    (hf : ∀ i, 0 < f i) (he : ∀ i, Even (f i)) (U : ∀ i, VM (f i) 2) :
    let T := packet7InitialRadius w.D / 2 * w.L
    let R := ((2 : ℝ)^j)⁻¹
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
    letI : Fact (0 < (R/2)*T) := ⟨mul_pos (by positivity) Fact.out⟩
    let d := (nativeDivisor w.D g j)⁻¹
    nativeJetFamilyMass f T κ ρ (R/2) (R/2) dirs (fun i => d^(f i/2) • U i) ≤
      (51/100 : ℝ≥0∞) * nativeJetFamilyMass f T κ ρ R R dirs U := by
  intro T R
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  have hR : 0 < R := by dsimp [R]; positivity
  letI : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) Fact.out⟩
  intro d
  have hIrr (i : I) : 3 ≤ f i / 2 + (ordinaryJetOrder (dirs i) + 2) := by
    have hi := hf i
    obtain ⟨k, hk⟩ := he i
    omega
  have hDiv : ‖(1 : ℂ)⁻¹ * d‖ ≤ 201/200 := by
    simpa only [inv_one, one_mul, d] using nativeDivisor_inv_norm_le_of_smallStepRatio w.D g j hz
  have h := nativePositionTorusIrrelevantCarry_mass_le_of_smallDisc
    hf he hIrr T κ ρ R hκ hρ hR d 1 hDiv U
  change (∑' l : Sigma (fun _ : I => Unit), nativeJetMass T κ ρ (R/2) (R/2) (dirs l.1)
      ((1 : ℂ)⁻¹^(f l.1/2) • (d^(f l.1/2) • U l.1))) ≤ _ at h
  rw [ENNReal.tsum_sigma'] at h
  unfold nativeJetFamilyMass at h ⊢
  simpa only [tsum_fintype, Fintype.sum_unique, inv_one, one_pow, one_smul] using h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
