-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinTerminalPrice
import TiltedIsing.Impl.RG.DensityTransferJointTerminalOrders
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.Reference.W4DepthZeroRemaining
import all TiltedIsing.Impl.RG.DensityTransferHistoryRouting
import TiltedIsing.Impl.Reference.NativeTransferRepresentation

/-! # Terminal control at every guarded lag of the earlier-join track -/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- At the end of a propagated joint track each signed terminal
order has a geometric majorant uniform in volume. The rate in the lag
is inherited from the mass estimate on the same track. -/
theorem selectedEarlierJoinTrack_terminal_orders_le_of_receivingRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ δ Θ ρ₀ κ₀ : ℝ, 0 < δ ∧ 0 < Θ ∧ 0 < ρ₀ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < δ →
    ∀ (L : ℝ) (hL : 0 < L),
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
    let w : Window := ⟨D, L, hL, 0⟩
    let Q := nativeReceivingLowModeProjection c L
    let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
    let V := p8Exponent D g L
    1 ≤ T →
    (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) →
    ∀ {H : Type} (birth : H → NativeEarlierJoinWord 2) (start lag : ℕ)
      {I : ℕ → Type} (ordinary : ∀ j, I j → NativeEarlierJoinWord 0)
      (n : ℤ × ℤ) (x : Alg (irDim c L)) (κ ρ : ℝ) (e M : ℝ≥0∞),
    let stop := start+lag
    let q (l : Fin 2) := if l = 0 then -n else n
    0 ≤ κ → κ ≤ κ₀ → ρ₀ ≤ ρ → (∀ z, ∏ l, finiteWindowTransferCharacter T z (q l) = 1) →
    parityMap _ x = x → (∀ z, nativeOrdinaryTranslate c L T z x = x) →
    (∀ k ≤ stop, nativeReceivingVacuum D g L k ≠ 0) →
    M < ⊤ → nativeEarlierJoinFamilyMass birth T κ ρ (R start) ≤ M →
    ENNReal.ofReal Θ * e ≤ ENNReal.ofReal (1/4096 : ℝ) →
    (∀ k ≤ lag, let j := start+k
      ‖nativeStepRatio D g j‖ ≤ 1/201 ∧ 1 ≤ R j * L ∧
      nativeEarlierJoinFamilyMass (ordinary j) T κ ρ (R j) ≤ e ∧
      (∀ u, HasSum (fun a => (basis _).coord u (Q j (earlierJoinEval w Fin.elim0 (ordinary j a))))
        ((basis _).coord u (Q j (V j))))) →
    (∀ k < lag, Summable (fun r => ‖scalarPart
      (stepLogCoefficient (nativeReceivingCovariance D g L (start+k)) (substitute (V (start+k))) r)‖)) →
    (∀ u, HasSum (fun a => (basis _).coord u (Q start (earlierJoinEval w q (birth a))))
      ((basis _).coord u (Q start x))) →
    let J := sourceRemainderEvolution (nativeReceivingTransfer D g L) start stop x
    ∀ r, ‖((L : ℂ)^2)⁻¹ * p8Graph c L (nativeReceivingCovariance D g L stop) r
      (Fin.lastCases (rescaleEven (nativeDivisor D g stop)⁻¹ J)
        (fun _ : Fin r => V stop)) scalarPart‖ₑ ≤
      (ENNReal.ofReal (9/16 : ℝ)^lag * M * (4 : ℝ≥0∞)⁻¹) * ((2 : ℝ≥0∞)⁻¹)^r := by
  obtain ⟨δ, hδ, hTrack⟩ := selectedEarlierJoinTrack_masked_hasSum P
  obtain ⟨θ, Γ, κm, hθ, hΓ, hκm, hMass⟩ := selectedNativeEarlierJoinTrack_mass_le P
  obtain ⟨B, κt, hB, hκt, hTerminal⟩ := selectedEarlierJoinTerminalOrder_enorm_le_of_receivingRows P
  let G := 384 / Real.pi^2
  let Θ := max θ ((4 : ℝ)⁻¹ * (B/G))
  let ρ₀ := max (100 * Real.sqrt Γ) (32 * Real.sqrt G)
  have hΘ : 0 < Θ := hθ.trans_le (le_max_left ..)
  have hρ₀ : 0 < ρ₀ := (mul_pos (by norm_num)
    (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓ))).trans_le (le_max_left ..)
  refine ⟨δ, Θ, ρ₀, min κm κt, hδ, hΘ, hρ₀, lt_min hκm hκt, ?_⟩
  intro i g hg L hL D c T w Q R V hSide hUV H birth start lag I ordinary n x κ ρ e M
    stop q hκ hcap hρ hq hx hxChar hVac hM hBirthMass hSmall hSteps hStepLog hBirth J r
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  have hθSmall : ENNReal.ofReal θ * e ≤ ENNReal.ofReal (1/4096 : ℝ) :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left ..)) le_rfl).trans hSmall
  have he : e < ⊤ := ENNReal.lt_top_of_mul_ne_top_right
    (hSmall.trans_lt ENNReal.ofReal_lt_top).ne (ENNReal.ofReal_pos.mpr hΘ).ne'
  have hTrackMass k (hk : k ≤ lag) :
      nativeEarlierJoinFamilyMass (nativeEarlierJoinTrack birth D g L start ordinary k).2
        T κ ρ (R (start+k)) ≤ ENNReal.ofReal (9/16 : ℝ)^k * M := by
    refine (hMass i g L hL κ ρ hκ (hcap.trans (min_le_left ..))
      ((le_max_left ..).trans hρ) birth start k ordinary e (hBirthMass.trans_lt hM) hθSmall ?_).trans
      (mul_le_mul' le_rfl hBirthMass)
    intro l hl
    obtain ⟨hz, hSide, hm, _⟩ := hSteps l (hl.le.trans hk)
    exact ⟨hz, hSide, hm⟩
  have hFinite k : ENNReal.ofReal (9/16 : ℝ)^k * M < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hM
  have hTrackRead := hTrack i g hg L hL hSide hUV birth start lag ordinary q x κ ρ hκ
    (hρ₀.trans_le hρ) hq hx hxChar (fun k hk => hVac k hk.le) (fun k hk => by
      obtain ⟨hz, _, hm, hr⟩ := hSteps k hk.le
      exact ⟨hz.trans (by norm_num), hStepLog k hk, hm.trans_lt he, hr⟩)
    (fun k hk => (hTrackMass k hk).trans_lt (hFinite k)) hBirth
  obtain ⟨hz, _, hOrdMass, hOrdRead⟩ := hSteps lag le_rfl
  have hρpos := hρ₀.trans_le hρ
  have hDegree : 16 * Real.sqrt G ≤ ρ/2 := by
    have h := (le_max_right (100 * Real.sqrt Γ) (32 * Real.sqrt G)).trans hρ
    linarith
  have hDiv : ρ/2 * Real.sqrt ‖(nativeDivisor D g stop)⁻¹‖ ≤ ρ := by
    have h := nativeDivisor_inv_norm_le_of_smallStepRatio D g stop hz
    have hS : Real.sqrt ‖(nativeDivisor D g stop)⁻¹‖ ≤ 2 := by
      exact (Real.sqrt_le_iff.mpr ⟨by norm_num, h.trans (by norm_num)⟩)
    calc
      _ ≤ ρ / 2 * 2 := mul_le_mul_of_nonneg_left hS (half_pos hρpos).le
      _ = ρ := by ring
  have hOrdHalf : nativeEarlierJoinFamilyMass (ordinary stop) T κ (ρ/2) (R stop) ≤ e :=
    (nativeJetFamilyMassAt_mono_degreeWeight _ T κ _ _ _ _ (half_pos hρpos).le
      (half_le_self hρpos.le) (by dsimp [R]; positivity) _ _).trans hOrdMass
  have hTwo : ENNReal.ofReal ((2 : ℝ)⁻¹) = (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp
  have hSmallTerminal : ENNReal.ofReal ((4 : ℝ)⁻¹ * (B/G)) * e ≤ (2 : ℝ≥0∞)⁻¹ := by
    rw [← hTwo]
    exact (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right ..)) (le_refl e)).trans
      (hSmall.trans (ENNReal.ofReal_le_ofReal (by norm_num)))
  refine (hTerminal i g stop L hL κ (ρ/2) ρ hκ (hcap.trans (min_le_right ..)) hDegree hDiv
    (hz.trans (by norm_num)) (ordinary stop) (nativeEarlierJoinTrack birth D g L start ordinary lag).2
    J n e _ (p8Evolution _ (fun j _ => parityMap_nativeReceivingTransfer D g L j) _ _ _ hx)
    he (hFinite lag) hOrdHalf (hTrackMass lag le_rfl) hOrdRead hTrackRead r).trans ?_
  exact mul_le_mul' le_rfl (pow_le_pow_left' hSmallTerminal r)

/-- The terminal scalar on the iterated track inherits the geometric
birth price at every guarded receiving lag. All choices of bounds
precede the chart, coupling, period, birth shell and lag. -/
theorem selectedEarlierJoinTrack_terminal_enorm_le_of_receivingRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ δ Θ ρ₀ κ₀ : ℝ, 0 < δ ∧ 0 < Θ ∧ 0 < ρ₀ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < δ →
    ∀ (L : ℝ) (hL : 0 < L),
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
    let w : Window := ⟨D, L, hL, 0⟩
    let Q := nativeReceivingLowModeProjection c L
    let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
    let V := p8Exponent D g L
    1 ≤ T →
    (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) →
    ∀ {H : Type} (birth : H → NativeEarlierJoinWord 2) (start lag : ℕ)
      {I : ℕ → Type} (ordinary : ∀ j, I j → NativeEarlierJoinWord 0)
      (n : ℤ × ℤ) (x Y : Alg (irDim c L)) (κ ρ : ℝ) (e M : ℝ≥0∞),
    let stop := start+lag
    let q (l : Fin 2) := if l = 0 then -n else n
    0 ≤ κ → κ ≤ κ₀ → ρ₀ ≤ ρ → (∀ z, ∏ l, finiteWindowTransferCharacter T z (q l) = 1) →
    parityMap _ x = x → (∀ z, nativeOrdinaryTranslate c L T z x = x) →
    (∀ k ≤ stop, nativeReceivingVacuum D g L k ≠ 0) →
    M < ⊤ → nativeEarlierJoinFamilyMass birth T κ ρ (R start) ≤ M →
    ENNReal.ofReal Θ * e ≤ ENNReal.ofReal (1/4096 : ℝ) →
    (∀ k ≤ lag, let j := start+k
      ‖nativeStepRatio D g j‖ ≤ 1/201 ∧ 1 ≤ R j * L ∧
      nativeEarlierJoinFamilyMass (ordinary j) T κ ρ (R j) ≤ e ∧
      (∀ u, HasSum (fun a => (basis _).coord u (Q j (earlierJoinEval w Fin.elim0 (ordinary j a))))
        ((basis _).coord u (Q j (V j))))) →
    (∀ k < lag, Summable (fun r => ‖scalarPart
      (stepLogCoefficient (nativeReceivingCovariance D g L (start+k)) (substitute (V (start+k))) r)‖)) →
    (∀ u, HasSum (fun a => (basis _).coord u (Q start (earlierJoinEval w q (birth a))))
      ((basis _).coord u (Q start x))) →
    scalarPart (substitute (V stop)) = 0 →
    Summable (fun t => ‖firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick (nativeReceivingCovariance D g L stop))
        (substitute (V stop))) t‖) →
    ‖earlierJoinTerminalRead D g L stop Y
      (sourceRemainderEvolution (nativeReceivingTransfer D g L) start stop x)‖ ≤
      (M.toReal / 2) * (9/16 : ℝ)^lag := by
  obtain ⟨δ, Θ, ρ₀, κ₀, hδ, hΘ, hρ₀, hκ₀, hOrder⟩ :=
    selectedEarlierJoinTrack_terminal_orders_le_of_receivingRows P
  refine ⟨δ, Θ, ρ₀, κ₀, hδ, hΘ, hρ₀, hκ₀, ?_⟩
  intro i g hg L hL D c T w Q R V hSide hUV H birth start lag I ordinary n x Y κ ρ e M
    stop q hκ hcap hρ hq hx hxChar hVac hM hBirthMass hSmall hSteps hStepLog hBirth hZero hLog
  let J := sourceRemainderEvolution (nativeReceivingTransfer D g L) start stop x
  have hEven : parityMap _ J = J :=
    p8Evolution _ (fun j _ => parityMap_nativeReceivingTransfer D g L j) _ _ _ hx
  let N := ENNReal.ofReal (9/16 : ℝ)^lag * M
  have h := nativeReceivingJointTerminal_enorm_le_of_orderBounds D g L stop Y J hEven
    (hVac stop le_rfl) (N * (4 : ℝ≥0∞)⁻¹) hZero hLog
    (hOrder i g hg L hL hSide hUV birth start lag ordinary n x κ ρ e M hκ hcap hρ hq hx
      hxChar hVac hM hBirthMass hSmall hSteps hStepLog hBirth)
  have hN : N < ⊤ := ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hM
  have hFinite : 2 * (N * (4 : ℝ≥0∞)⁻¹) < ⊤ := by
    exact ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top hN (by norm_num))
  have hReal := ENNReal.toReal_mono hFinite.ne h
  rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv] at hReal
  dsimp only [N] at hReal
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 9/16)] at hReal
  simp only [ENNReal.toReal_ofNat] at hReal
  rw [earlierJoinTerminalRead_apply]
  convert hReal using 1 <;> ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
