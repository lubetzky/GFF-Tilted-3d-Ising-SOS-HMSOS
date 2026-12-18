-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardComplexPointCutoff

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology
open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

/-- Uniform point-shell bounds give the complex tested terminal half-rate
after the UV cutoff is removed. The profiles and their budgets are fixed
on the whole coupling disc. -/
theorem testedWardComplexTerminal_halfRate_of_pointShell_and_UVBudgets
    (D : AdaptedInfraredCutoffData) (r κ ε : ℝ) (G Z : ℝ≥0∞) (hZ : 0 < Z)
    (ω : Fin 2 → ℤˣ) (a : Fin 2 → ℝ → (ℤ × ℤ) → ℂ)
    (S : Fin 2 → ℝ → Finset (ℤ × ℤ))
    (A C : ℝ) (B : Fin 2 → ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hB : ∀ i, 0 ≤ B i) :
    let s := packet7InitialRadius D / 2
    let UV L (g : ℂ) N :=
      (packet7C3WardUVWeight D g L N (ω 0) (ω 1) (a 0 L) (a 1 L)).normalizedMarks
    (∀ H : ℕ, ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) r, ∀ hT : 0 < s*L,
      @ComplexWardPointShellDecay D g L ⟨hT⟩ κ ε H) →
    (∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) r, ∀ hT : 0 < s*L,
      haveI : Fact (0 < s*L) := ⟨hT⟩
      let J i := packet7C3WardSpatialProfile (s*L) (S i L) (a i L)
      1 ≤ s*L ∧ (∀ i p, p ∉ S i L → a i L p = 0) ∧
      ‖g / ((packet7C3Parameters D).discriminant : ℂ)‖ₑ ≤ G ∧
      (∀ i, ‖complexWardWordFactor D g L (fun _ : Fin 1 => ω i) 0‖ₑ *
        (∫⁻ z, ‖J i z‖ₑ) ≤ ENNReal.ofReal (B i) * Z^1) ∧
      (∃ P : ℝ≥0∞, (∀ z, ‖J 1 z‖ₑ ≤ P) ∧
        ‖complexWardWordFactor D g L ω 0‖ₑ * ((∫⁻ z, ‖J 0 z‖ₑ)*P) ≤ ENNReal.ofReal A * Z^2) ∧
      (∀ᶠ N : ℤ in atTop, ∃ (k : ℤ) (M : ℕ) (top : NativeUVC3TopDilation),
        N = (M : ℤ)+k+1 ∧ (2 : ℝ)^k ≤ s ∧ 1 ≤ M ∧
        (∀ n, (packet7C3Parameters D).uvCutoff L N n = nativeUVC3TopCutoff (s*L) top M n) ∧
        (∀ x ∈ closedBall (0 : ℂ) (3/2 : ℝ), scalarPart (gmt20NativeUVWeight
          (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
          packet7Gaussian (x*g) L N) ≠ 0) ∧
        referenceUV_uvJointMass G Z
          (nativeUVC3TopSteinerInputMass (s*L) s hT (packet7C3PositionScale_pos D) top M 0 κ ε⁻¹) ≤
            ENNReal.ofReal C)) →
    (∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) r,
      (∀ u, ∃ v, Tendsto (fun N => (basis _).coord u (UV L g N).2.2) atTop (𝓝 v)) ∧
      (∀ u, ∃ v, Tendsto (fun N => (basis _).coord u (UV L g N).1) atTop (𝓝 v)) ∧
      (∀ u, ∃ v, Tendsto (fun N => (basis _).coord u (UV L g N).2.1) atTop (𝓝 v))) →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ H, ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) r,
      ‖packet7C3WardTestedTerminalScalar D g L (ω 0) (ω 1) (a 0 L) (a 1 L) H‖ ≤ K * q ^ H := by
  intro s UV hLocal hData hCoord
  let K := max (A*C) (B 0*B 1*C^2)
  have hK : 0 ≤ K := (mul_nonneg hA hC).trans (le_max_left _ _)
  have hq : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hs : 0 < s := packet7C3PositionScale_pos D
  apply testedWardComplexTerminal_halfRate_of_cutoffMergers D (ω 0) (ω 1) (a 0) (a 1) r K hK
  intro H
  filter_upwards [eventually_gt_atTop (0 : ℝ), hLocal H, hData, hCoord] with L hL hLocalL hDataL hCoordL
  intro g hg
  have hTL : 0 < s*L := mul_pos hs hL
  letI : Fact (0 < s*L) := ⟨hTL⟩
  obtain ⟨hSide, hSupp, hActivity, hProfile, ⟨P, hP, hMixedProfile⟩, hCutoff⟩ := hDataL g hg hTL
  obtain ⟨hMixed, hFirst, hSecond⟩ := hCoordL g hg
  refine ⟨hMixed, hFirst, hSecond, ?_, ?_, ?_⟩
  · filter_upwards [hCutoff] with N hN
    obtain ⟨k, M, top, rfl, hk, hM, hTop, hVac, hMass⟩ := hN
    have hStem := complexCutoff_stem_bound_of_pointShellDecay D g L hL k hs hk hSide top M hM hTop
      ω (fun i => S i L) (fun i => a i L) hSupp hVac G Z hZ κ ε A C hA hC H (hLocalL g hg hTL)
      hActivity P hP hMixedProfile hMass
    exact hStem.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hq _))
  · intro j n hH
    filter_upwards [hCutoff] with N hN
    obtain ⟨k, M, top, rfl, hk, hM, hTop, hVac, hMass⟩ := hN
    have hJoin := complexCutoff_merger_bound_of_pointShellDecay D g L hL k hs hk hSide top M hM hTop
      ω (fun i => S i L) (fun i => a i L) hSupp hVac G Z hZ κ ε B hB C hC j (some n)
      (by change ComplexWardPointShellDecay D g L κ ε (j+1+n); rw [hH]; exact hLocalL g hg hTL) hActivity hProfile hMass
    exact hJoin.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hq _)) (pow_nonneg hq _))
  · filter_upwards [hCutoff] with N hN
    obtain ⟨k, M, top, rfl, hk, hM, hTop, hVac, hMass⟩ := hN
    have hNow := complexCutoff_merger_bound_of_pointShellDecay D g L hL k hs hk hSide top M hM hTop
      ω (fun i => S i L) (fun i => a i L) hSupp hVac G Z hZ κ ε B hB C hC H none
      (hLocalL g hg hTL) hActivity hProfile hMass
    simp only [Option.getD_none, pow_zero, mul_one] at hNow
    exact hNow.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hq _))

end TiltedIsing.Impl.RG.Weak51.WardMerger
