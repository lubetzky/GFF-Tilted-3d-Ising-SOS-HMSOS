-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticGeometric
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryVacuumLog
public import TiltedIsing.Impl.RG.SelectedFiniteWindowFirstNativeDivisorGuard
public import TiltedIsing.Impl.RG.FiniteWindowSeedBaseCase
public import TiltedIsing.Impl.RG.SelectedFiniteWindowFirstKineticComparison
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticSeries
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryPreparedCutoff
import Mathlib.Tactic

set_option autoImplicit false
open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT20Parameters
open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference.Packet7R1 TwoBlock
open scoped Topology ENNReal
public section
namespace TiltedIsing.Impl.RG.Weak51
open FiniteWindow

/-- The step `j = 0 → 1` of the slope target on the selected disc, assembled from the
three exports (`Geometric`, `AuxiliaryVacuumLog`, `FirstNativeDivisorGuard`). -/
theorem slope_one_on_selectedDisc
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
        let w : Window := ⟨D,L,hL,N⟩
        (∃ x : ℂ, Tendsto (fun B : ℝ => ((finiteLocalValues (packet7InitialRadius D) B
          (ordinary w g 1 B)).grad 1).2) atTop (𝓝 x)) ∧ ‖zAt w g 1‖ ≤ 1/201 := by
  classical
  obtain ⟨d₁, hd₁, H₁⟩ := selectedFiniteWindowFirstKineticOrders_commonEnvelope P
  obtain ⟨d₂, hd₂, H₂⟩ := selectedFiniteWindowFirstAuxiliaryVacuumLog_summable P
  obtain ⟨d₃, hd₃, H₃⟩ := selectedFiniteWindow_zAt_one_eventually_divisorGuard P
  refine ⟨min d₁ (min d₂ d₃), lt_min hd₁ (lt_min hd₂ hd₃), ?_⟩
  intro i g hg D
  obtain ⟨price, hE, hOrders⟩ := H₁ i g (hg.trans_le (min_le_left _ _))
  have h₂ := H₂ i g (hg.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have h₃ := H₃ i g (hg.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  filter_upwards [hOrders, h₂, h₃] with L hL₁ hL₂ hL₃
  intro hLp
  filter_upwards [hL₁ hLp, hL₂ hLp, hL₃ hLp] with N hN hV hG
  intro w
  obtain ⟨_, hBounds, hLimits⟩ := hN
  choose v hv using hLimits
  let c := packet7InitialRadius D
  let E : ℕ → ℝ≥0∞ := fun r => ∑' p, price r p
  have hBound : ∀ᶠ B : ℝ in atTop, ∀ r, ‖finiteWindowFirstKineticOrder w g B r‖ₑ ≤ E r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 * Real.pi / c)]
      with B hB hSize
    exact fun r => (hBounds ⟨B, zero_lt_one.trans_le hB⟩ hB hSize r).2.2
  have h := tendsto_tsum_of_enorm_le_envelope (fun B => finiteWindowFirstKineticOrder w g B) v E
    hE.ne hBound hv
  have hh : Tendsto (fun B : ℝ => nativeKineticTestTwo (packet7InitialRadius w.D) B
      (ordinary w g 1 B)) atTop (𝓝 (∑' r, v r)) := by
    refine h.congr' ?_
    filter_upwards [hV] with B hB
    exact (finiteWindowOrdinary_kinetic_hasSum_of_vacuumLog w g B 0
      (finiteWindowOrdinary_zero_scalarPart w g B) hB).2.tsum_eq
  refine ⟨⟨∑' r, v r, ?_⟩, hG.1⟩
  simpa only [nativeKineticTestTwo_eq_grad] using hh

/-- Level-`j` connected order of the auxiliary kinetic test (for `j = 0` this is
`finiteWindowFirstKineticOrder`, `SelectedFiniteWindowFirstKineticComparison.lean`). -/
@[expose] noncomputable def levelOrder (w : Window) (g : ℝ) (j : ℕ) (B : ℝ) (r : ℕ) : ℂ :=
  let c := packet7InitialRadius w.D
  let P := packet7C3Parameters w.D
  let z := zAt w g j
  nativeKineticTestTwo c B (stepLogCoefficient (P.shellCovariance c B j z)
    (substitute (gmt20NativeShellInput P c B z (ordinary w g j B))) (r+1))

/-- The vacuum clause, verbatim `hVac` of `finiteWindow_zAt_one_eq_of_kineticOrderLimits`
(`SelectedFiniteWindowFirstKineticComparison.lean`) at level `j`. -/
@[expose] def VacLog (w : Window) (g : ℝ) (j : ℕ) : Prop :=
  ∀ᶠ B : ℝ in atTop, Summable (fun r => ‖scalarPart
    (stepLogCoefficient ((packet7C3Parameters w.D).shellCovariance (packet7InitialRadius w.D)
      B j (zAt w g j)) (substitute (gmt20NativeShellInput (packet7C3Parameters w.D)
        (packet7InitialRadius w.D) B (zAt w g j) (ordinary w g j B))) r)‖)

/-- **E2 at level `j` (sufficiency of the three estimates).** Consumers:
`finiteWindow_zAt_succ_eq_of_tendsto_kinetic` (`SelectedFiniteWindowSuccessorKinetic.lean`) and
`finiteWindow_zAt_succ_guard_of_kinetic_limit` (`SelectedFiniteWindowAuxiliaryKineticSeries.lean`). -/
theorem slope_succ_of_orders (w : Window) (g : ℝ) (j : ℕ)
    (hScalar : ∀ᶠ B : ℝ in atTop, scalarPart (ordinary w g j B) = 0)
    (v : ℕ → ℂ) (E : ℕ → ℝ≥0∞) (hE : (∑' r, E r) ≠ ⊤)
    (hsmall : (∑' r, E r) ≤ ENNReal.ofReal ((packet7C3Parameters w.D).sqrtDisc / 201))
    (hVac : VacLog w g j)
    (hBound : ∀ᶠ B : ℝ in atTop, ∀ r, ‖levelOrder w g j B r‖ₑ ≤ E r)
    (hLim : ∀ r, Tendsto (fun B => levelOrder w g j B r) atTop (𝓝 (v r))) :
    Tendsto (fun B : ℝ => nativeKineticTestTwo (packet7InitialRadius w.D) B
      (ordinary w g (j+1) B)) atTop (𝓝 (∑' r, v r)) ∧
    ‖zAt w g (j+1)‖ ≤ 1/201 ∧ ‖(1 + zAt w g (j+1))⁻¹‖ ≤ 201/200 := by
  have h := tendsto_tsum_of_enorm_le_envelope (fun B => levelOrder w g j B) v E hE hBound hLim
  have hh : Tendsto (fun B : ℝ => nativeKineticTestTwo (packet7InitialRadius w.D) B
      (ordinary w g (j+1) B)) atTop (𝓝 (∑' r, v r)) := by
    refine h.congr' ?_
    filter_upwards [hVac, hScalar] with B hB hS
    exact (finiteWindowOrdinary_kinetic_hasSum_of_vacuumLog w g B j hS hB).2.tsum_eq
  refine ⟨hh, ?_⟩
  have hz (r : ℕ) : ‖v r‖ₑ ≤ E r :=
    le_of_tendsto ((hLim r).enorm) (hBound.mono fun B hB => hB r)
  have hnorm : ‖∑' r, v r‖ₑ ≤ ∑' r, E r :=
    enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum hz)
  have hb : ‖∑' r, v r‖ ≤ (packet7C3Parameters w.D).sqrtDisc / 201 := by
    have h1 := hnorm.trans hsmall
    rw [← ofReal_norm_eq_enorm] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by
      have := (packet7C3Parameters w.D).sqrtDisc_pos; positivity)).mp h1
  exact finiteWindow_zAt_succ_guard_of_kinetic_limit w g j hh hb

/-- **Open level-`j` input (the E2 step `j → j+1`), selected-chart form; a statement only.** Quantifiers: `P` (selected packet); then `d`
(depends on `P` only, not on `H`); then `i`, `g` with `|g| < d` (the `u`); then `H`; then the
`L`-threshold (depends on `P, i, g, H`); then `h`; then the `N`-threshold (depends on `L`); then
`j < H` with the induction hypothesis at levels `≤ j`. Hypotheses: `hVac`, `hBound`, `hLim` of
`finiteWindow_zAt_one_eq_of_kineticOrderLimits` (`SelectedFiniteWindowFirstKineticComparison.lean`), at level `j`;
`E`, `v` may depend on `(L, N, j)`; `∑ E ≤ √disc/201` is what the guard consumer
(`SelectedFiniteWindowAuxiliaryKineticSeries.lean`) needs. For `j = 0` all three clauses are proved (`SelectedFiniteWindowAuxiliaryKineticGeometric.lean`, `SelectedFiniteWindowAuxiliaryVacuumLog.lean`). -/
@[expose] def FiniteWindowLevelOrderInput {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) : Prop :=
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      ∀ H : ℕ, ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ N : ℕ in atTop,
        ∀ j < H,
          (∀ k ≤ j, ‖zAt ⟨D, L, h, N⟩ g k‖ ≤ 1/8) →
          (∀ k ≤ j, ∃ x : ℂ, Tendsto (fun B : ℝ => ((finiteLocalValues (packet7InitialRadius D) B
            (ordinary ⟨D, L, h, N⟩ g k B)).grad 1).2) atTop (𝓝 x)) →
          ∃ (v : ℕ → ℂ) (E : ℕ → ℝ≥0∞),
            (∑' r, E r) ≤ ENNReal.ofReal ((packet7C3Parameters D).sqrtDisc / 201) ∧
            VacLog ⟨D, L, h, N⟩ g j ∧
            (∀ᶠ B : ℝ in atTop, ∀ r, ‖levelOrder ⟨D, L, h, N⟩ g j B r‖ₑ ≤ E r) ∧
            ∀ r, Tendsto (fun B => levelOrder ⟨D, L, h, N⟩ g j B r) atTop (𝓝 (v r))


end TiltedIsing.Impl.RG.Weak51

