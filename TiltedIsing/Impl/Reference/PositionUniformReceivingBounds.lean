-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionFiniteKineticRows
import Mathlib.Tactic

/-! # Uniform kinetic and vacuum estimates from the same receiving rows -/

public section

open Filter MeasureTheory Set Metric
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Uniform small finite receiving representatives give both finite-period
premises of the kinetic holomorphy induction. -/
theorem selectedPositionKinetic_bounds_and_vacua_of_uniformReceivingRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ d : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < d ∧
    ∀ d' : ℝ, 0 < d' → d' ≤ d →
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ →
    ∀ i : W.weights × DressedSourceParameter s.val b,
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      let Q := packet7C3Parameters D
      let V (g : ℂ) := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g
      let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
      (∀ j g, g ∈ ball (0 : ℂ) d' → ‖nativeStepRatio D g j‖ ≤ 1/2) →
      (∀ j, ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) d',
        ∀ (hT : 0 < T L),
        let R := ((2 : ℝ)^j)⁻¹
        let : Fact (0 < R*T L) := ⟨mul_pos (by positivity) hT⟩
        let : Fact (0 < T L) := ⟨hT⟩
        let X := gmt20NativeShellInput Q c L (nativeStepRatio D g j) (V g j L)
        let mask := nativeReceivingLowModeProjection c L j
        ∃ (p : Σ I : Fin 2 → Type, NativePositionWordLabels I) (U : NativePositionWords p.2),
          (∀ m l k, (p.2.directions m l k).length ≤ 2) ∧
          (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ X', read (mask X') = read X') →
            HasSum (fun l : p.1 0 => read (nativeSuccessorPairedJetWord c L (T L) a
              (p.2.colors 0 l) (p.2.directions 0 l) (U 0 l))) (read (mask X))) ∧
          ENNReal.ofReal θ * nativeJetFamilyMass (p.2.degree 0) (T L) κ ρ R R
            (p.2.directions 0) (U 0) ≤ (2 : ℝ≥0∞)⁻¹) →
      ∀ j, ∃ M ≥ 0, ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) d',
        ‖nativeKineticTestTwo c L (V g (j+1) L)‖ ≤ M ∧
        ∀ k ≤ j, nativeReceivingVacuum D g L k ≠ 0 := by
  obtain ⟨θ, Γ, κ₀, d, hθ, hΓ, hκ₀, hd, hK⟩ :=
    selectedPositionOrdinaryKineticTest_le_of_finiteReceivingRows P
  refine ⟨θ, Γ, κ₀, d, hθ, hΓ, hκ₀, hd, ?_⟩
  intro d' _ hd' κ ρ hκ hcap hρ i D c T Q V a hRatio hRows
  have hStep j (hVac : ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) d',
      ∀ k < j, nativeReceivingVacuum D g L k ≠ 0) :
      ∃ M ≥ 0, ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) d',
        ‖nativeKineticTestTwo c L (V g (j+1) L)‖ ≤ M ∧
        ∀ k ≤ j, nativeReceivingVacuum D g L k ≠ 0 := by
    obtain ⟨M, hM, L₀, hBound⟩ := hK i j κ ρ hκ hcap hρ
    refine ⟨M, hM, ?_⟩
    filter_upwards [hRows j, hVac, eventually_ge_atTop L₀, eventually_gt_atTop 0]
      with L hRL hVL hL₀ hL g hg
    let R := ((2 : ℝ)^j)⁻¹
    have hR : 0 < R := by dsimp [R]; positivity
    have hT : 0 < T L := mul_pos ((packet7C3_selectedTopCarrier D).1) hL
    let : Fact (0 < T L) := ⟨hT⟩
    let : Fact (0 < R*T L) := ⟨mul_pos hR hT⟩
    let : Fact (0 < (R/2)*T L) := ⟨mul_pos (half_pos hR) hT⟩
    obtain ⟨p, U, hDirs, hRead, hMass⟩ := hRL g hg hT
    have h := hBound g L hL₀ hL ((mem_ball_zero_iff.mp hg).trans_le hd') (hRatio j g hg)
      p.2 U hDirs hRead (hVL g hg) hMass
    exact ⟨h.1, fun k hk => (lt_or_eq_of_le hk).elim (hVL g hg k) (fun he => he ▸ h.2)⟩
  intro j
  induction j with
  | zero =>
    exact hStep 0 (Eventually.of_forall fun _ _ _ k hk => (Nat.not_lt_zero k hk).elim)
  | succ j ih =>
    obtain ⟨_, _, hev⟩ := ih
    exact hStep (j+1) (hev.mono fun L hL g hg k hk => (hL g hg).2 k (Nat.le_of_lt_succ hk))

end TiltedIsing.Impl.Reference.Packet7R1
