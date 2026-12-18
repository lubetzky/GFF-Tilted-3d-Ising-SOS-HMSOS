-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardScaledRootedShell
public import TiltedIsing.Impl.RG.WardMixedShellFromRows
public import TiltedIsing.Impl.RG.WardUnaryShellOrdinary
import TiltedIsing.Impl.RG.WardVacuumLogFromRows
import TiltedIsing.Impl.RG.WardHorizonVacuumLogs
import Mathlib.Tactic

public section

open Filter MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- Positive masked ordinary rows supply the vacuum logarithms and the
three point-shell responses through a volume-scale prefix. The field
reserve is selected before the period and the UV words. -/
theorem selectedWardPointShell_of_positiveMaskedRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ κ₀ ρ ε : ℝ, 0 < θ ∧ 0 < κ₀ ∧ 0 < ρ ∧ 0 < ε ∧ Real.sqrt 1000 * ε ≤ 1/64 ∧
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g L : ℝ) (hL : 0 < L),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let T := c/2*L
        ∀ [Fact (0 < T)] (H N : ℕ), H ≤ N →
        L / (2 : ℝ)^N ≤ Real.pi / (2*c) →
        (∀ j < N, 1 ≤ ((2 : ℝ)^j)⁻¹ * L) →
        (∀ j < N, ‖nativeStepRatio D (g : ℂ) j‖ ≤ 1/201) →
        (∀ᶠ M : ℤ in Filter.atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
          packet7C3UVProfile c packet7Gaussian (g : ℂ) L M) ≠ 0) →
        scalarPart (packet7C3IntegrateMarks (packet7C3RetainedCovariance D L 0)
          (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian (g : ℂ) 0 L)
          (0,0,0)).ordinary ≠ 0 →
        let A := (99/100)*ρ
        (∀ j < N,
          let R := ((2 : ℝ)^j)⁻¹
          let V := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian (g : ℂ)
          let O := gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D (g : ℂ) j) (V j L)
          let Q := nativeReceivingLowModeProjection c L j
          letI : Fact (0 < R*T) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
          scalarPart (substitute O) = 0 ∧
          ∃ (I : Type) (_ : Countable I) (f : I → ℕ) (_ : ∀ l, 0 < f l) (_ : ∀ l, Even (f l))
            (β : ∀ l, Fin (f l) → Bool × Bool) (dirs : ∀ l, Fin (f l) → List (Fin 2))
            (_ : ∀ l k, (dirs l k).length ≤ 2)
            (U : ∀ l, VectorMeasure (Slots (f l) 0) ℂ) (_ : ∀ l, IsFiniteMeasure (U l).variation),
            let Y l := rootedJetWord D L (β l) (dirs l) (referenceUV_restoreCoefficient T (U l))
            let E := ∑' l, ENNReal.ofReal (A^(f l) * (Real.sqrt R)^(f l) *
              R^(ordinaryJetOrder (dirs l)) / R^2) *
                ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun k => R • y k) ∂(U l).variation
            ENNReal.ofReal θ * E ≤ ENNReal.ofReal (1/800) ∧
            (∀ u, Summable (fun l => ‖(basis _).coord u (Q (Y l))‖)) ∧
            (∀ u, HasSum (fun l => (basis _).coord u (Q (Y l))) ((basis _).coord u (Q O)))) →
        PointShellDecay D g L κ ε H := by
  obtain ⟨θu, Γu, κu, hθu, hΓu, hκu, hUnary⟩ := selectedWardUnaryShell_of_ordinaryRows P
  obtain ⟨θm, Γm, κm, hθm, _, hκm, hMixed⟩ := selectedWardMixed_bounded_of_ordinaryRows P
  obtain ⟨Γv, θv, hΓv, hθv, hVacLog⟩ := selectedWardVacuumLog_of_maskedOrdinaryRows P
  let θ := max (max θu θm) θv
  let Γ := max (max Γu Γm) (16*Γv)
  have hθu' : θu ≤ θ := (le_max_left _ _).trans (le_max_left _ _)
  have hθm' : θm ≤ θ := (le_max_right _ _).trans (le_max_left _ _)
  have hΓu' : Γu ≤ Γ := (le_max_left _ _).trans (le_max_left _ _)
  have hΓm' : Γm ≤ Γ := (le_max_right _ _).trans (le_max_left _ _)
  let κ₀ := min κu κm
  have hΓ : 1 ≤ Γ := hΓu.trans hΓu'
  have hκ₀ := lt_min hκu hκm
  obtain ⟨ρ, hρ, hRes, hGram, hPrice, hScalar⟩ := wardUnaryShell_exists_reserve Γ hΓ
  let M := max 1 (16*θm)
  let F := max (M*ρ) (64 * (1 + Real.sqrt 1000))
  let ε := F⁻¹
  let Cₘ := 4 * ENNReal.ofReal θm
  have hM : 1 ≤ M := le_max_left _ _
  have hF : 0 < F := (mul_pos (zero_lt_one.trans_le hM) hρ).trans_le (le_max_left _ _)
  have hε : 0 < ε := inv_pos.mpr hF
  have hεsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
    change _ * F⁻¹ ≤ _
    rw [mul_inv_le_iff₀ hF]
    have h := le_max_right (M*ρ) (64 * (1 + Real.sqrt 1000))
    change 64 * (1 + Real.sqrt 1000) ≤ F at h
    linarith
  have hCₘ : Cₘ < ⊤ := ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top
  have hCM : 4*Cₘ ≤ ENNReal.ofReal M := by
    change 4*(4*ENNReal.ofReal θm) ≤ _
    rw [← mul_assoc, show (4 : ℝ≥0∞)*4 = 16 by norm_num,
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  refine ⟨θ, κ₀, ρ, ε, hθu.trans_le hθu', hκ₀, hρ, hε, hεsmall, ?_⟩
  intro κ hκ hCap i g L hL D c T hT H N hHN hCut hVolume hRatio hUV hInitial A hRows
  have hAV : 16 * Real.sqrt Γv ≤ A := by
    have hg : 16*Γv ≤ (A/4)^2 := (le_max_right _ _ : 16*Γv ≤ Γ).trans hGram
    have hs := Real.sqrt_le_sqrt hg
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), show Real.sqrt 16 = 4 by norm_num,
      Real.sqrt_sq (by positivity : 0 ≤ A/4)] at hs
    linarith
  have hHalf : ENNReal.ofReal (1/800 : ℝ) ≤ (1/2 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_div_of_pos (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hLogs (j : ℕ) (hj : j < N) :
      let C := nativeReceivingCovariance D (g : ℂ) L j
      let V := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian (g : ℂ)
      let O := gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D (g : ℂ) j) (V j L)
      Summable (fun n => ‖scalarPart (stepLogCoefficient C (substitute O) n)‖) ∧
      Summable (fun n => ‖firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick C) (substitute O)) n‖) := by
    let R := ((2 : ℝ)^j)⁻¹
    letI : Fact (0 < R*T) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) hT.out⟩
    obtain ⟨_, I, _, f, hPos, hf, β, dirs, hDirs, U, hFin, hE, hYs, hY⟩ := hRows j hj
    letI := hFin
    have hSmall := (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _ : θv ≤ θ)) le_rfl).trans
      (hE.trans hHalf)
    have hSmall' : ENNReal.ofReal θv * (∑' l, ordinaryJetMass T κ A R R (dirs l) (U l)) ≤
        (2 : ℝ≥0∞)⁻¹ := by
      simpa only [ordinaryJetMass, one_div] using hSmall
    exact hVacLog i (g : ℂ) j hL ((hRatio j hj).trans (by norm_num)) κ A hκ hAV f hPos hf β dirs hDirs U
      hSmall' hYs hY
  have hGuard : ∀ j < N, RootedWardShellGuards D g L j :=
    rootedWardShellGuards_of_vacuumLogs D g L hL N hRatio hUV hInitial
      (fun j hj => (hLogs j hj).1)
  refine pointShellDecay_of_boundedRootedMergers D g L hL κ ρ ε M hκ hρ hM
    (by dsimp only [ε]; rw [inv_inv]; exact le_max_left _ _) Cₘ hCM hCₘ H N hHN hCut hGuard ?_ ?_
  · intro j hj
    let R := ((2 : ℝ)^j)⁻¹
    have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    letI : Fact (0 < R*T) := ⟨mul_pos hR hT.out⟩
    obtain ⟨hz, _, _, hW, _⟩ := hGuard j hj
    obtain ⟨hO, I, hI, f, _, hf, β, dirs, hDirs, U, hFin, hE, hYs, hY⟩ := hRows j hj
    letI : Countable I := hI
    letI := hFin
    have hResU : ρ*Real.sqrt (1/2) + 4*Real.sqrt Γu ≤ A :=
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hΓu') (by norm_num))).trans hRes
    exact hUnary i g j hz L hL hT.out κ ρ hκ (hCap.trans (min_le_left _ _)) hρ hResU
      (hΓu'.trans hGram) (le_trans (by gcongr) hPrice) hScalar
      f hf β dirs hDirs U ((mul_le_mul' (ENNReal.ofReal_le_ofReal hθu') le_rfl).trans hE)
      hO hW hYs hY
  · intro j hj
    let R := ((2 : ℝ)^j)⁻¹
    have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    letI : Fact (0 < R*T) := ⟨mul_pos hR hT.out⟩
    letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT.out⟩
    obtain ⟨hz, _, _, hW, _⟩ := hGuard j hj
    obtain ⟨hO, I, hI, f, _, hf, β, dirs, hDirs, U, hFin, hE, hYs, hY⟩ := hRows j hj
    letI : Countable I := hI
    letI := hFin
    have hResM : ρ*Real.sqrt (1/2) + 4*Real.sqrt Γm ≤ A :=
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hΓm') (by norm_num))).trans hRes
    exact hMixed i g j hz L (hVolume j hj) hT.out κ ρ hκ (hCap.trans (min_le_right _ _)) hρ hResM
      f hf β dirs hDirs U (((mul_le_mul' (ENNReal.ofReal_le_ofReal hθm') le_rfl).trans hE).trans hHalf)
      hO hW (hLogs j hj).2 hYs hY

end TiltedIsing.Impl.RG.Weak51.WardMerger
