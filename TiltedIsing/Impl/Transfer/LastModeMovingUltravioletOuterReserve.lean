-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCompensatedOuter
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # A common bare-shell radius after the ultraviolet comparison -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Filter
open scoped Classical ENNReal Topology

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem lastMode_uvThreeRates_eventually_le
    (B₁ B₂ B₃ a₁ a₂ a₃ H sMin ε : ℝ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hH : 0 < H) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (sMin ^ 2)⁻¹ * (B₁ * Real.exp (-a₁ * Real.sqrt ((N : ℝ) / H)) +
        B₂ * Real.exp (-a₂ * Real.sqrt ((N : ℝ) / H)) +
        B₃ * Real.exp (-a₃ * (N : ℝ))) ≤ ε := by
  let f (a x : ℝ) := Real.exp (-a * Real.sqrt (x / H))
  have hf (a : ℝ) (ha : 0 < a) : Tendsto (f a) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos ha)).comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const hH)))
  have hg : Tendsto (fun x : ℝ => Real.exp (-a₃ * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos ha₃))
  have hlim : Tendsto (fun x : ℝ => (sMin ^ 2)⁻¹ *
      (B₁ * f a₁ x + B₂ * f a₂ x + B₃ * Real.exp (-a₃ * x))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (((hf a₁ ha₁).const_mul B₁).add ((hf a₂ ha₂).const_mul B₂) |>.add
        (hg.const_mul B₃)).const_mul (sMin ^ 2)⁻¹
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((hlim.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hε))
  exact ⟨N₀, fun N hN => (hN₀ N hN).le⟩

set_option backward.isDefEq.respectTransparency false in
/-- At a fixed temperature, the three ultraviolet error rates fit any
positive margin in the bare Gaussian input radius. The threshold is
chosen before the matched dispersion, grid, and periodization phases.
The error is measured against the matched bulk initial interaction
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_compensatedOuter_inputRadius_of_threeRates
    (B₁ B₂ B₃ a₁ a₂ a₃ H sMin η δ rate : ℝ)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hH : 0 < H) (hsMin : 0 < sMin) (hη : 0 < η) (hδ : 0 < δ)
    (hrate : 0 < rate) (hr₁ : rate < a₁) (hr₂ : rate < a₂) (hr₃ : rate / Real.sqrt H < a₃) :
    ∃ N₀ : ℕ, ∀ {β : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ),
    let s := infraredScale M.infrared.shell 0
    let V := M.bulk.initialInteraction
    sMin ≤ s →
    ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
      (phase : (n : ℕ) → (Fin (n + 2) → JetLeg) → Fin (n + 1) → AddChar Γ ℂ)
      (hphase : ∀ n a i z, ‖phase n a i z‖ = 1)
      (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hV : V.FiniteAt κ ρ s),
    let bulk := V.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hV
    ∀ (N : ℕ), N₀ ≤ N →
    ∀ (X : FiniteVolumeJetChart Γ),
    ENNReal.ofReal ‖X - bulk‖ ≤ ENNReal.ofReal ((s ^ 2)⁻¹ *
      (B₁ * Real.exp (-a₁ * Real.sqrt ((N : ℝ) / H)) +
        B₂ * Real.exp (-a₂ * Real.sqrt ((N : ℝ) / H)) +
        B₃ * Real.exp (-a₃ * (N : ℝ)))) →
    ∀ (C : ℝ), (V.normAt κ ρ s).toReal ≤ C * δ →
    ‖X - bulk‖ ≤ η * δ * Real.exp (-rate * Real.sqrt ((N : ℝ) / H)) ∧
      ‖X‖ ≤ (C + η) * δ := by
  obtain ⟨N₀, hN₀⟩ := lastMode_uvThreeRates_eventually_le B₁ B₂ B₃
    (a₁ - rate) (a₂ - rate) (a₃ - rate / Real.sqrt H) H sMin (η * δ)
    (sub_pos.mpr hr₁) (sub_pos.mpr hr₂) (sub_pos.mpr hr₃) hH (mul_pos hη hδ)
  refine ⟨max 1 N₀, ?_⟩
  intro β w Dk M s V hscale Γ _ phase hphase κ ρ hκ hρ hs hV bulk N hN X herror C hC
  let x := Real.sqrt ((N : ℝ) / H)
  let r := Real.exp (-rate * x)
  let old := B₁ * Real.exp (-a₁ * x) + B₂ * Real.exp (-a₂ * x) + B₃ * Real.exp (-a₃ * (N : ℝ))
  let new := B₁ * Real.exp (-(a₁ - rate) * x) + B₂ * Real.exp (-(a₂ - rate) * x) +
    B₃ * Real.exp (-(a₃ - rate / Real.sqrt H) * (N : ℝ))
  have hN₁ : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_left 1 N₀).trans hN
  have hx : x ≤ (N : ℝ) / Real.sqrt H := by
    rw [show x = Real.sqrt (N : ℝ) / Real.sqrt H from Real.sqrt_div (by positivity) _]
    exact div_le_div_of_nonneg_right ((Real.sqrt_le_left (by positivity)).mpr (by nlinarith)) (Real.sqrt_nonneg _)
  have hthird : Real.exp (-a₃ * (N : ℝ)) ≤
      Real.exp (-(a₃ - rate / Real.sqrt H) * (N : ℝ)) * r := by
    rw [show r = Real.exp (-rate * x) from rfl, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hm : rate * x ≤ (rate / Real.sqrt H) * (N : ℝ) := calc
      _ ≤ rate * ((N : ℝ) / Real.sqrt H) := mul_le_mul_of_nonneg_left hx hrate.le
      _ = _ := by ring
    linarith
  have hfact (a : ℝ) : Real.exp (-a * x) = Real.exp (-(a - rate) * x) * r := by
    rw [show r = Real.exp (-rate * x) from rfl, ← Real.exp_add]
    congr 1
    ring
  have hsplit : old ≤ new * r := by
    dsimp only [old, new]
    rw [hfact a₁, hfact a₂, add_mul, add_mul, mul_assoc, mul_assoc, mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hthird hB₃)
  have hold : 0 ≤ old := by dsimp only [old]; positivity
  have hnew : 0 ≤ new := by dsimp only [new]; positivity
  have hscale' : (s ^ 2)⁻¹ ≤ (sMin ^ 2)⁻¹ := by
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_left₀ hsMin.le hscale 2
  have hE : ‖X - bulk‖ ≤ η * δ * r := by
    calc
      _ ≤ (s ^ 2)⁻¹ * old :=
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hold)).mp herror
      _ ≤ ((s ^ 2)⁻¹ * new) * r := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hsplit (by positivity)
      _ ≤ ((sMin ^ 2)⁻¹ * new) * r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hscale' hnew) (by positivity [r])
      _ ≤ _ := mul_le_mul_of_nonneg_right (hN₀ N ((le_max_right _ _).trans hN)) (by positivity [r])
  have hsmall : ‖X - bulk‖ ≤ η * δ := by
    apply hE.trans
    apply mul_le_of_le_one_right (mul_nonneg hη.le hδ.le)
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrate.le) (by positivity [x]))
  have hbulk : ‖bulk‖ ≤ (V.normAt κ ρ s).toReal := by
    have h := (V.periodizedChart_norm_le Γ phase hphase κ ρ s hκ hρ hs hV).2
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.toReal_mono hV.ne h
  refine ⟨hE, ?_⟩
  calc
    ‖X‖ = ‖(X - bulk) + bulk‖ := by rw [sub_add_cancel]
    _ ≤ ‖X - bulk‖ + ‖bulk‖ := norm_add_le _ _
    _ ≤ (C + η) * δ := by
      rw [add_mul, add_comm (C * δ)]
      exact add_le_add hsmall (hbulk.trans hC)

end TiltedIsing.Impl.Transfer
