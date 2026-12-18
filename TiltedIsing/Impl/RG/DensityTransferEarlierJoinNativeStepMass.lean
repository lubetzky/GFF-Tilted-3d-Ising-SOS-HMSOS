-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinStepOrder
public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinConnected
import TiltedIsing.Impl.Reference.SquareChartSourceDegree
import all TiltedIsing.Impl.Reference.PositionTorusConnectedTrim
import all TiltedIsing.Impl.Reference.PositionTorusSmallDiscCarry

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

private theorem twoSourceFamily_nextScale_mass_le
    {I : Type*} {f : I → ℕ} (he : ∀ k, Even (f k))
    (T κ ρ R : ℝ) [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hR : 0 < R) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ)
    (dirs : ∀ k, Fin (f k) → List (Fin 2)) (U : ∀ k, VM (f k) 2) :
    let a := ρ * Real.sqrt (1/2)
    nativeJetFamilyMass f T κ ρ (R/2) (R/2) dirs U ≤
      4 * nativeJetFamilyMass f T κ a R R dirs U := by
  intro a
  have hHalf : nativeJetFamilyMass _ T κ ρ (R/2) (R/2) dirs U ≤
      nativeJetFamilyMass _ T κ ρ (R/2) R dirs U := by
    apply ENNReal.tsum_le_tsum
    intro k
    unfold nativeJetMass
    apply mul_le_mul' le_rfl
    refine lintegral_mono fun x => ?_
    have h := torusSteinerWeight_half_le ((R/2)*T) (R*T) κ (by ring) hκ ((R/2) • x)
    rw [smul_smul, show (2 : ℝ) ^ (1 : ℕ) * (R/2) = R by ring] at h
    exact h
  have hScale := torusPretrim_family_mass_le f he dirs T κ ρ R hρ hR 1 U
  simp only [one_pow, one_smul, norm_one, show 4 / R^2 * R^2 = 4 by field_simp,
    ENNReal.ofReal_ofNat] at hScale

  have hWeight (k : I) :
      nativeJetMass T κ a R R (dirs k) (U k) =
        ENNReal.ofReal ((a * Real.sqrt R)^(f k) * R^(ordinaryJetOrder (dirs k))) *
          ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(U k).variation := by
    unfold nativeJetMass
    rw [pow_add, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero 2 hR.ne')]
    simp only [mul_pow]
    rfl
  refine hHalf.trans (hScale.trans_eq ?_)
  rw [nativeJetFamilyMass]
  congr 1
  exact tsum_congr fun k => (hWeight k).symm

/-- The positive connected rows of the native transfer are priced with
the divisor on the incoming marked vertex. The degree reserve pays for
that rescaling before the cumulant and the next spatial scale. -/
theorem selectedFiniteWindowTwoSourceConnectedNativeStep_mass_le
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
          let d (k : Fin (r+1)) := if k = 0 then (nativeDivisor D g j)⁻¹ else 1
          let V k := d k^(f k/2) • U k
          let ν (K : NativePositionRetainedSubset f β) := K.coefficient
            (nativePositionShellGeometryT D g j L)
            root dirs keep V (fun _ => 1) 1
          nativeJetFamilyMass (fun K : NativePositionRetainedSubset f β => K.degree)
            T κ ρ (R/2) (R/2) (fun K => K.directions dirs) ν ≤
              128 * ENNReal.ofReal θ ^ r * ∏ k, nativeJetMass T κ ρ R R (dirs k) (U k) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hPretrim⟩ :=
    selectedFiniteWindowConnectedTuple_pretrimMass_of_inputMass_atRatio P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j L hL D R T hz hSide κ ρ hκ hCap hρΓ r f src β hr root dirs keep U hDirs hf hU d V ν
  have hR : 0 < R := by dsimp [R]; positivity
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) Fact.out⟩
  have hρ : 0 ≤ ρ := (by positivity : 0 ≤ 100 * Real.sqrt Γ).trans hρΓ
  let b : ℝ := 201/200
  let A := ρ / Real.sqrt b
  let a := ρ * Real.sqrt (1/2)
  have hb : 1 ≤ b := by norm_num [b]
  have hA : (20/21 : ℝ)*ρ ≤ A := by
    have hSqrt : Real.sqrt b ≤ 21/20 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num [b])
    rw [le_div_iff₀ (Real.sqrt_pos.2 (zero_lt_one.trans_le hb))]
    nlinarith [mul_le_mul_of_nonneg_left hSqrt hρ]
  have hReserve : a + 4*Real.sqrt Γ ≤ A := by
    have hSqrt : Real.sqrt (1/2 : ℝ) ≤ 3/4 :=
      (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    dsimp [a]
    linarith [mul_le_mul_of_nonneg_left hSqrt hρ]
  have hD (k : Fin (r+1)) : ‖d k‖ ≤ b := by
    by_cases hk : k = 0
    · simpa [d, hk, b] using nativeDivisor_inv_norm_le_of_smallStepRatio D g j hz
    · simpa [d, hk] using hb
  have hV (k : Fin (r+1)) :
      (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(V k).variation) < ⊤ := by
    simp only [V, VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_ne_top.lt_top (hU k)
  have hIncoming (k : Fin (r+1)) :
      nativeJetMass T κ A R R (dirs k) (V k) ≤ nativeJetMass T κ ρ R R (dirs k) (U k) :=
    nativeSquareSource_inputDegreeReserve T κ ρ R R b hR.le hρ hb (d k) (hD k) (dirs k) (U k)
  let dOut (K : NativePositionRetainedSubset f β) := K.directions dirs
  refine (twoSourceFamily_nextScale_mass_le (fun K => K.degree_even)
    T κ ρ R hR hκ hρ dOut ν).trans ?_
  have hFull := hPretrim i (nativeStepRatio D g j) κ a A j L hL hκ hCap (by positivity)
    hReserve (hz.trans (by norm_num)) hSide β hr root dirs keep V 1 hDirs hf hV
  rw [selectedTorusGeometryAtRatio_native] at hFull
  change (∑' K, nativeJetMass T κ a R R (dOut K) (ν K)) ≤ _ at hFull
  simp only [enorm_one, mul_one] at hFull
  change 4 * (∑' K, nativeJetMass T κ a R R (dOut K) (ν K)) ≤ _
  calc
    _ ≤ 4 * (32 * ENNReal.ofReal θ ^ r * ∏ k, nativeJetMass T κ A R R (dirs k) (V k)) :=
      mul_le_mul' le_rfl hFull
    _ ≤ 4 * (32 * ENNReal.ofReal θ ^ r * ∏ k, nativeJetMass T κ ρ R R (dirs k) (U k)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl (Finset.prod_le_prod fun k _ => hIncoming k))
    _ = _ := by ring

/-- The native carry and properly contracted unary rows spend at most
52/100 of the two-source mass with the divisor on the incoming word. -/
theorem selectedFiniteWindowTwoSourceUnaryNativeStep_mass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T := packet7InitialRadius D / 2 * L
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
      letI : Fact (0 < (R/2)*T) := ⟨mul_pos (by positivity) Fact.out⟩
      ‖nativeStepRatio D g j‖ ≤ 1/201 → 1 ≤ R*L →
      ∀ (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ → 100 * Real.sqrt Γ ≤ ρ →
      ∀ {f : ℕ} (β : Fin f → Bool × Bool), Even f → 0 < f →
      ∀ (dirs : Fin f → List (Fin 2)) (U : VM f 2), (∀ l, (dirs l).length ≤ 2) →
      (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂U.variation) < ⊤ →
      let d := (nativeDivisor D g j)⁻¹
      let V := d^(f/2) • U
      let ν (K : NativePositionProperUnarySubset β) :=
        K.val.coefficient (nativePositionShellGeometryT D g j L) 0
          (fun _ => dirs) (fun l => ⟨0,l⟩) (fun _ => V) (fun _ => 1) 1
      (∀ K, IsFiniteMeasure (ν K).variation) ∧
      (nativeJetMass T κ ρ (R/2) (R/2) dirs (d^(f/2) • U) +
        nativeJetFamilyMass (fun K : NativePositionProperUnarySubset β => K.val.degree)
          T κ ρ (R/2) (R/2) (fun K => K.val.directions (fun _ => dirs))
          ν) ≤
        (52/100 : ℝ≥0∞) * nativeJetMass T κ ρ R R dirs U := by
  obtain ⟨B, Γ, κ₀, hB, hΓ, hκ₀, hEngineering⟩ :=
    selectedFiniteWindowJointTuple_engineeringMass_of_inputMass_atRatio P
  refine ⟨Γ, κ₀, hΓ, hκ₀, ?_⟩
  intro i g j L hL D R T hz hSide κ ρ hκ hCap hρΓ f β hf hfPos dirs U hDirs hU d V ν
  have hR : 0 < R := by dsimp [R]; positivity
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) Fact.out⟩
  have hΓ₀ : 0 ≤ Γ := zero_le_one.trans hΓ
  have hρ : 0 < ρ := (mul_pos (by norm_num) (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓ))).trans_le hρΓ
  let b : ℝ := 201/200
  let A := ρ / Real.sqrt b
  let a := ρ * Real.sqrt (1/2)
  have hb : 1 ≤ b := by norm_num [b]
  have hA : 0 < A := by positivity
  have hAρ : (20/21 : ℝ)*ρ ≤ A := by
    have hSqrt : Real.sqrt b ≤ 21/20 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num [b])
    rw [le_div_iff₀ (Real.sqrt_pos.2 (zero_lt_one.trans_le hb))]
    nlinarith [mul_le_mul_of_nonneg_left hSqrt hρ.le]
  have hReserve : a + A/4 ≤ A := by
    have hSqrt : Real.sqrt (1/2 : ℝ) ≤ 5/7 :=
      (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    dsimp [a]
    linarith [mul_le_mul_of_nonneg_left hSqrt hρ.le]
  have hAG : 80*Real.sqrt Γ ≤ A := by linarith [Real.sqrt_nonneg Γ]
  have hSquare := pow_le_pow_left₀ (by positivity : 0 ≤ 80 * Real.sqrt Γ) hAG 2
  rw [mul_pow, Real.sq_sqrt hΓ₀] at hSquare
  have hGram : Γ ≤ (A/4)^2 := by nlinarith
  have hDiv : ‖d‖ ≤ b := nativeDivisor_inv_norm_le_of_smallStepRatio D g j hz
  have hV : (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂V.variation) < ⊤ := by
    simp only [V, VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_ne_top.lt_top hU
  have hIncoming : nativeJetMass T κ A R R dirs V ≤ nativeJetMass T κ ρ R R dirs U :=
    nativeSquareSource_inputDegreeReserve T κ ρ R R b hR.le hρ.le hb d hDiv dirs U
  have hz' : ‖nativeStepRatio D g j‖ ≤ 1/2 := hz.trans (by norm_num)
  obtain ⟨hFinite, hMass⟩ :=
    (hEngineering i (nativeStepRatio D g j) κ j L hL hκ hCap hz' hSide a A (by positivity)).2
      β hf hfPos hA hReserve hGram dirs V hDirs hV
  rw [selectedTorusGeometryAtRatio_native] at hFinite hMass
  refine ⟨hFinite, ?_⟩
  let outDirs (K : NativePositionProperUnarySubset β) := K.val.directions (fun _ => dirs)
  have hUnscaled : nativeJetFamilyMass _ T κ a R R outDirs ν ≤
      ENNReal.ofReal (16*Γ/A^2) * nativeJetMass T κ A R R dirs V := by
    have hWeight (K : NativePositionProperUnarySubset β) :
        nativeJetMass T κ a R R (outDirs K) (ν K) =
          ENNReal.ofReal ((a * Real.sqrt R)^K.val.degree * R^(ordinaryJetOrder (outDirs K))) *
            ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(ν K).variation := by
      unfold nativeJetMass
      rw [pow_add, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero 2 hR.ne')]
      simp only [mul_pow]
      rfl
    unfold nativeJetFamilyMass
    simp_rw [hWeight]
    refine hMass.trans_eq ?_
    unfold nativeJetMass
    have hCancel : A^f * (Real.sqrt R)^f * R^(ordinaryJetOrder dirs+2) / R^2 =
        ((Real.sqrt R)^f * R^ordinaryJetOrder dirs) * A^f := by
      rw [pow_add, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ hR.ne')]
      ring
    rw [hCancel, ENNReal.ofReal_mul (by positivity : 0 ≤ 16*Γ/A^2), ENNReal.ofReal_mul (by positivity :
      0 ≤ (Real.sqrt R)^f * R^ordinaryJetOrder dirs)]
    dsimp only [R, T, D]
    ac_rfl
  have hProper := (twoSourceFamily_nextScale_mass_le (fun K => K.val.degree_even)
    T κ ρ R hR hκ hρ.le outDirs ν).trans (mul_le_mul' le_rfl hUnscaled)
  let w : Window := ⟨D, L, hL, 0⟩
  have hCarry := nativeReceivingTwoSourceCarry_mass_le_of_smallStepRatio w g j κ ρ hκ hρ.le hz
    (dirs := fun _ : Unit => dirs) (fun _ => hfPos) (fun _ => hf) (fun _ => U)
  dsimp only at hCarry
  simp only [nativeJetFamilyMass, tsum_fintype, Fintype.sum_unique] at hCarry
  have hReal (n : ℕ) : ENNReal.ofReal ((n : ℝ)/100) = (n : ℝ≥0∞)/100 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : 0 < (100 : ℝ))]
    simp
  have hCost : 4 * ENNReal.ofReal (16*Γ/A^2) ≤ (1/100 : ℝ≥0∞) := by
    calc
      _ = ENNReal.ofReal (4 * (16*Γ/A^2)) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      _ ≤ ENNReal.ofReal (1/100 : ℝ) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← mul_div_assoc, div_le_iff₀ (pow_pos hA 2)]
        nlinarith
      _ = _ := by simpa using hReal 1
  rw [← mul_assoc] at hProper
  have hUnary := hProper.trans (mul_le_mul' hCost hIncoming)
  refine (add_le_add hCarry hUnary).trans_eq ?_
  rw [← add_mul]
  have h51 : ENNReal.ofReal (51/100 : ℝ) = (51/100 : ℝ≥0∞) := by exact_mod_cast hReal 51
  have h1 : ENNReal.ofReal (1/100 : ℝ) = (1/100 : ℝ≥0∞) := by exact_mod_cast hReal 1
  have h52 : ENNReal.ofReal (52/100 : ℝ) = (52/100 : ℝ≥0∞) := by exact_mod_cast hReal 52
  have hAdd : (51/100 : ℝ≥0∞) + 1/100 = 52/100 := by
    rw [← h51, ← h1, ← h52, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  rw [hAdd]

/-- The carry, proper unary branches and all positive ordinary orders
fit one contraction factor for the same incoming joint mass. -/
theorem twoSourceNativeStep_mass_le_of_orderBounds
    {I : Type} (ordinary : I → ℝ≥0∞) (joint θ e unary : ℝ≥0∞)
    (row : (r : ℕ) → (Fin (r+1) → I) → ℝ≥0∞)
    (hOrdinary : (∑' v, ordinary v) ≤ e)
    (hSmall : θ*e ≤ ENNReal.ofReal (1/4096 : ℝ))
    (hUnary : unary ≤ (52/100 : ℝ≥0∞) * joint)
    (hPrice : ∀ r p, row r p ≤ 128 * joint * θ^(r+1) * ∏ i, ordinary (p i)) :
    unary + (∑' r, ∑' p, row r p) ≤ ENNReal.ofReal (9/16 : ℝ) * joint := by
  let x := ENNReal.ofReal (1/4096 : ℝ)
  have hSub : (1 : ℝ≥0∞) - x ≤ 1 - θ*e := tsub_le_tsub_left hSmall _
  have hInv : (1 - θ*e)⁻¹ ≤ (1 - x)⁻¹ := ENNReal.inv_le_inv.mpr hSub
  have hSeries := twoSourceConnectedStep_tsum_le_of_tupleMass ordinary joint θ e row hOrdinary hPrice
  have hConnected : (∑' r, ∑' p, row r p) ≤ (128 * x * (1-x)⁻¹) * joint := by
    refine hSeries.trans ((mul_le_mul' (mul_le_mul' le_rfl hSmall) hInv).trans_eq ?_)
    ac_rfl
  have hUnaryCast : (52/100 : ℝ≥0∞) = ENNReal.ofReal (52/100 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have hCost : 128 * x * (1-x)⁻¹ = ENNReal.ofReal (128/4095 : ℝ) := by
    have hRest : 1 - x = ENNReal.ofReal (1 - 1/4096 : ℝ) := calc
      _ = ENNReal.ofReal 1 - ENNReal.ofReal (1/4096 : ℝ) := by rw [ENNReal.ofReal_one]
      _ = _ := (ENNReal.ofReal_sub 1 (by norm_num : (0 : ℝ) ≤ 1/4096)).symm
    rw [hRest, ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_ofNat]
    dsimp [x]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  refine (add_le_add hUnary hConnected).trans ?_
  rw [← add_mul, hUnaryCast, hCost, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by norm_num)) le_rfl

/-- The carry, proper unary branches and connected rows at every positive
ordinary order have one next-scale price on the same two-source word. -/
theorem selectedFiniteWindowTwoSourceNativeStep_mass_le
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
      ∀ {f : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2)) (U : VM f 2),
        Even f → 0 < f → (∀ l, (dirs l).length ≤ 2) →
        (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂U.variation) < ⊤ →
      ∀ {I : Type} (fOrd : I → ℕ) (βOrd : ∀ v, Fin (fOrd v) → Bool × Bool)
        (dirsOrd : ∀ v, Fin (fOrd v) → List (Fin 2)) (ordinary : ∀ v, VM (fOrd v) 0),
        (∀ v, 0 < fOrd v) → (∀ v l, (dirsOrd v l).length ≤ 2) →
        (∀ v, (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(ordinary v).variation) < ⊤) →
      ∀ e : ℝ≥0∞, (∑' v, nativeJetMass T κ ρ R R (dirsOrd v) (ordinary v)) ≤ e →
        ENNReal.ofReal θ * e ≤ ENNReal.ofReal (1/4096 : ℝ) →
      let d := (nativeDivisor D g j)⁻¹
      let V := d^(f/2) • U
      let C := nativePositionShellGeometryT D g j L
      let unary (K : NativePositionProperUnarySubset β) :=
        K.val.coefficient C 0 (fun _ => dirs) (fun l => ⟨0,l⟩) (fun _ => V) (fun _ => 1) 1
      let positive (n : ℕ) (p : Fin (n+1) → I) :=
        let degree : Fin (n+2) → ℕ := Fin.cases f (fun k => fOrd (p k))
        let src : Fin (n+2) → ℕ := Fin.cases 2 (fun _ => 0)
        let labels := Fin.cases (motive := fun k => Fin (degree k) → Bool × Bool)
          (by simpa only [degree, Fin.cases_zero] using β)
          (fun k => by simpa only [degree, Fin.cases_succ] using βOrd (p k))
        let jet := Fin.cases (motive := fun k => Fin (degree k) → List (Fin 2))
          (by simpa only [degree, Fin.cases_zero] using dirs)
          (fun k => by simpa only [degree, Fin.cases_succ] using dirsOrd (p k))
        let words := Fin.cases (motive := fun k => VM (degree k) (src k))
          (by simpa only [degree, src, Fin.cases_zero] using V)
          (fun k => by simpa only [degree, src, Fin.cases_succ] using ordinary (p k))
        nativeJetFamilyMass (fun K : NativePositionRetainedSubset degree labels => K.degree)
          T κ ρ (R/2) (R/2) (fun K => K.directions jet)
          (fun K => K.coefficient C 0 jet (twoSourceTransferRootSlots (n+1)) words (fun _ => 1) 1)
      nativeJetMass T κ ρ (R/2) (R/2) dirs V +
        nativeJetFamilyMass (fun K : NativePositionProperUnarySubset β => K.val.degree)
          T κ ρ (R/2) (R/2) (fun K => K.val.directions (fun _ => dirs)) unary +
        (∑' n, ∑' p, positive n p) ≤ ENNReal.ofReal (9/16 : ℝ) * nativeJetMass T κ ρ R R dirs U := by
  obtain ⟨Γu, κu, hΓu, hκu, hUnary⟩ := selectedFiniteWindowTwoSourceUnaryNativeStep_mass_le P
  obtain ⟨θ, Γc, κc, hθ, hΓc, hκc, hConnected⟩ :=
    selectedFiniteWindowTwoSourceConnectedNativeStep_mass_le P
  refine ⟨θ, max Γu Γc, min κu κc, hθ, hΓu.trans (le_max_left ..), lt_min hκu hκc, ?_⟩
  intro i g j L hL D R T hz hSide κ ρ hκ hκ₀ hρ f β dirs U hf hfPos hDirs hU
    I fOrd βOrd dirsOrd ordinary hfOrd hDirsOrd hOrd e hMass hSmall d V C unary positive
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  have hR : 0 < R := by dsimp [R]; positivity
  letI : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) Fact.out⟩
  have hρu := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left Γu Γc))
    (by norm_num : (0 : ℝ) ≤ 100)).trans hρ
  have hρc := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right Γu Γc))
    (by norm_num : (0 : ℝ) ≤ 100)).trans hρ
  have hu := (hUnary i g j L hL hz hSide κ ρ hκ (hκ₀.trans (min_le_left ..)) hρu
    β hf hfPos dirs U hDirs hU).2
  refine twoSourceNativeStep_mass_le_of_orderBounds _ _ _ _ _ positive hMass hSmall hu ?_
  intro n p
  let degree : Fin (n+2) → ℕ := Fin.cases f (fun k => fOrd (p k))
  let src : Fin (n+2) → ℕ := Fin.cases 2 (fun _ => 0)
  let labels := Fin.cases (motive := fun k => Fin (degree k) → Bool × Bool)
    (by simpa only [degree, Fin.cases_zero] using β)
    (fun k => by simpa only [degree, Fin.cases_succ] using βOrd (p k))
  let jet := Fin.cases (motive := fun k => Fin (degree k) → List (Fin 2))
    (by simpa only [degree, Fin.cases_zero] using dirs)
    (fun k => by simpa only [degree, Fin.cases_succ] using dirsOrd (p k))
  let words := Fin.cases (motive := fun k => VM (degree k) (src k))
    (by simpa only [degree, src, Fin.cases_zero] using U)
    (fun k => by simpa only [degree, src, Fin.cases_succ] using ordinary (p k))
  have hJet (k) : ∀ l, (jet k l).length ≤ 2 := by
    refine Fin.cases ?_ (fun l => ?_) k
    · exact hDirs
    · exact hDirsOrd (p l)
  have hField (k) : 0 < degree k := by
    refine Fin.cases ?_ (fun l => ?_) k
    · simpa only [degree, Fin.cases_zero] using hfPos
    · simpa only [degree, Fin.cases_succ] using hfOrd (p l)
  have hVar (k) : (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(words k).variation) < ⊤ := by
    refine Fin.cases ?_ (fun l => ?_) k
    · exact hU
    · exact hOrd (p l)
  have hDiv : (fun k : Fin (n+2) =>
      (if k = 0 then d else 1)^(degree k/2) • words k) =
      Fin.cases (motive := fun k => VM (degree k) (src k))
        (by simpa only [degree, src, Fin.cases_zero] using V)
        (fun k => by simpa only [degree, src, Fin.cases_succ] using ordinary (p k)) := by
    funext k
    refine Fin.cases ?_ (fun l => ?_) k
    · change d^(f/2) • U = V
      rfl
    · simp only [Fin.succ_ne_zero, ite_false, one_pow, one_smul] <;> rfl
  have h := hConnected i g j L hL hz hSide κ ρ hκ (hκ₀.trans (min_le_right ..)) hρc
    labels n.succ_pos 0 jet (twoSourceTransferRootSlots (n+1)) words hJet hField hVar
  dsimp only at h
  rw [hDiv, Fin.prod_univ_succ] at h
  change positive n p ≤
    128 * ENNReal.ofReal θ ^ (n+1) * (nativeJetMass T κ ρ R R dirs U *
      ∏ k : Fin (n+1), nativeJetMass T κ ρ R R (dirsOrd (p k)) (ordinary (p k))) at h
  exact h.trans_eq (by ac_rfl)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
