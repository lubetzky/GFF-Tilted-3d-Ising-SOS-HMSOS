-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartAdapter
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopChargedSelection
import TiltedIsing.Impl.Reference.GMT17NativeChartCutoffChecks
public import TiltedIsing.Impl.Reference.GMT17NativeChartReadouts
public import TiltedIsing.Impl.Reference.GMT17NativePlaneConnected
import Mathlib.Tactic

/-! # Oriented cell lines and the native skew covariance

The common tree determinant stores a black-to-white entry only. Its
skew completion agrees with all undifferentiated native charge rows.
The real-space covariance identity includes the full product top.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 GMT17NativeShell

private theorem chartChargeCovariance_skew_of_norm_lt_one (j : ℕ) {z : ℂ}
    (hz : ‖z‖ < 1) (α β : Fin 4) (x y : Position) :
    chartChargeCovariance j z α β x y = -chartChargeCovariance j z β α y x := by
  unfold chartChargeCovariance
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun γ _ => ?_
  rw [planeCovariance_skew_of_norm_lt_one j hz (x, γ) (y, δ)]
  ring

/-- Folding a line joined to two bare site vectors preserves its
signed coefficient after the finite Majorana/color sum. -/
theorem chartBareLine_eq_charge (j : ℕ) (z : ℂ) (x y : Position) :
    (∑ γ : Fin 4, ∑ δ : Fin 4, constantSiteVector x γ * constantSiteVector y δ *
      planeCovariance j z (x, γ) (y, δ)) =
    ∑ α : Fin 4, ∑ β : Fin 4, chartConstantSiteVector x α * chartConstantSiteVector y β *
      chartChargeCovariance j z α β x y := by
  let F (α β γ δ : Fin 4) :=
    chartConstantSiteVector x α * chartConstantSiteVector y β *
      (chartMajoranaEntry α γ * chartMajoranaEntry β δ * planeCovariance j z (x, γ) (y, δ))
  calc
    _ = ∑ γ : Fin 4, ∑ δ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, F α β γ δ := by
      apply Finset.sum_congr rfl
      intro γ _
      apply Finset.sum_congr rfl
      intro δ _
      rw [← chartConstantSiteVector_reconstruct x γ, ← chartConstantSiteVector_reconstruct y δ]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro α _
      apply Finset.sum_congr rfl
      intro β _
      dsimp only [F]
      ring
    _ = ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, F α β γ δ := by
      calc
        _ = ∑ γ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ δ : Fin 4, F α β γ δ := by
          apply Finset.sum_congr rfl
          intro γ _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro α _
          exact Finset.sum_comm
        _ = ∑ α : Fin 4, ∑ γ : Fin 4, ∑ β : Fin 4, ∑ δ : Fin 4, F α β γ δ :=
          Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro α _
          exact Finset.sum_comm
    _ = _ := by
      simp only [chartChargeCovariance, F, Finset.mul_sum]

/-- A cell occurrence with no derivatives on its field. -/
@[expose] def chartZeroJetSite (α : Fin 4) (x : Position) : JetLeg × Position :=
  ((α, JetMultiIndex.zero), x)

/-- The full charge pairing is the oriented line minus its transpose on
every undifferentiated pair of cell labels. At the top the incoming
ratio is zero, so this includes the two aliased modes with their
original weights already in the position-space line. -/
theorem chartCellCandidate_skew_pair_eq_plane_of_norm_lt_one (D : InfraredShellData)
    {j : ℕ} (h : Hist j) (hz : ‖KernelChart.z h‖ < 1)
    (α β : Fin 4) (x y : Position) :
    let g := ((chartCellCandidate D).pair h).value
    g (chartZeroJetSite α x) (chartZeroJetSite β y) -
      g (chartZeroJetSite β y) (chartZeroJetSite α x) =
        chartChargeCovariance j (KernelChart.z h) α β
          (chartCellSite α x) (chartCellSite β y) := by
  let g := ((chartCellCandidate D).pair h).value
  let z := KernelChart.z h
  have hzero (α β : Fin 4) (x y : Position)
      (hc : ¬ (α.val % 2 = 0 ∧ β.val % 2 = 1 ∧
        infraredLabelFlavor α = infraredLabelFlavor β)) :
      g (chartZeroJetSite α x) (chartZeroJetSite β y) = 0 := by
    change jetKernelOneStepShellPairing _ (chartZeroJetSite α x) (chartZeroJetSite β y) = 0
    exact ite_eq_right hc
  have hcov (α β : Fin 4) (x y : Position)
      (hc : ¬ (infraredLabelFlavor α = infraredLabelFlavor β ∧ α.val % 2 ≠ β.val % 2)) :
      chartChargeCovariance j z α β (chartCellSite α x) (chartCellSite β y) = 0 := by
    rw [chartChargeCovariance_eq, ite_eq_right hc]
  have horiented (ω : Fin 2) (x y : Position) :
      g (chartZeroJetSite (jetBlackLabel ω) x) (chartZeroJetSite (jetWhiteLabel ω) y) =
        chartChargeCovariance j z (jetBlackLabel ω) (jetWhiteLabel ω)
          (chartCellSite (jetBlackLabel ω) x) (chartCellSite (jetWhiteLabel ω) y) := by
    fin_cases ω <;> exact chartCellCandidate_pair_eq_plane D h _ x y
  have hbw (ω : Fin 2) (u v : Position) :
      g (chartZeroJetSite (jetBlackLabel ω) u) (chartZeroJetSite (jetWhiteLabel ω) v) -
        g (chartZeroJetSite (jetWhiteLabel ω) v) (chartZeroJetSite (jetBlackLabel ω) u) =
      chartChargeCovariance j z (jetBlackLabel ω) (jetWhiteLabel ω)
        (chartCellSite (jetBlackLabel ω) u) (chartCellSite (jetWhiteLabel ω) v) := by
    rw [horiented ω u v, hzero _ _ v u (by fin_cases ω <;> decide), sub_zero]
  have hwb (ω : Fin 2) (u v : Position) :
      g (chartZeroJetSite (jetWhiteLabel ω) u) (chartZeroJetSite (jetBlackLabel ω) v) -
        g (chartZeroJetSite (jetBlackLabel ω) v) (chartZeroJetSite (jetWhiteLabel ω) u) =
      chartChargeCovariance j z (jetWhiteLabel ω) (jetBlackLabel ω)
        (chartCellSite (jetWhiteLabel ω) u) (chartCellSite (jetBlackLabel ω) v) := by
    rw [← neg_sub, hbw ω v u]
    exact (chartChargeCovariance_skew_of_norm_lt_one j hz _ _ _ _).symm
  change g (chartZeroJetSite α x) (chartZeroJetSite β y) -
    g (chartZeroJetSite β y) (chartZeroJetSite α x) = _
  fin_cases α <;> fin_cases β <;> first
    | exact hbw 0 x y
    | exact hbw 1 x y
    | exact hwb 0 x y
    | exact hwb 1 x y
    | rw [hzero _ _ x y (by decide), hzero _ _ y x (by decide),
        hcov _ _ x y (by decide), sub_self]

/-- The equality of the full charge lines is preserved by each fixed
partition mask and its full Pfaffian, before taking any absolute
values or summing over positions. -/
theorem chartCellCandidate_maskedPfaffian_eq_plane_of_norm_lt_one (D : InfraredShellData)
    {j : ℕ} (h : Hist j) (hz : ‖KernelChart.z h‖ < 1)
    {ι : Type*} (color : ι → Fin 4) (x : ι → Position) (part : ι → ι → Prop)
    [DecidableRel part] (fast : List ι) :
    let g := ((chartCellCandidate D).pair h).value
    planePfaffian (fun a b => if part a b then
      g (chartZeroJetSite (color a) (x a)) (chartZeroJetSite (color b) (x b)) -
        g (chartZeroJetSite (color b) (x b)) (chartZeroJetSite (color a) (x a)) else 0)
      fast.length fast =
    planePfaffian (fun a b => if part a b then
      chartChargeCovariance j (KernelChart.z h) (color a) (color b)
        (chartCellSite (color a) (x a)) (chartCellSite (color b) (x b)) else 0)
      fast.length fast := by
  congr 1
  funext a b
  by_cases hp : part a b
  · simpa only [ite_eq_left hp] using
      chartCellCandidate_skew_pair_eq_plane_of_norm_lt_one D h hz (color a) (color b) (x a) (x b)
  · simp only [ite_eq_right hp]

/-- The two aliased top modes have the same folded black–white
multiplier and each contributes the same nonzero term. -/
theorem chartTopAlias_multiplier (ω : Fin 2) :
    chartCellMultiplier 0 0 ω (Real.pi, 0) =
      chartCellMultiplier 0 0 ω (-Real.pi, 0) ∧
    chartCellMultiplier 0 0 ω (Real.pi, 0) ≠ 0 := by
  let p : ℝ × ℝ := (Real.pi / 2, Real.pi / 2)
  have hp : chartCellMomentum (Real.pi, 0) = p := by simp [chartCellMomentum, p]
  have hm : chartCellMomentum (-Real.pi, 0) = -p := by
    simp [chartCellMomentum, p, neg_div]
  have ha := chartTopShell_mode_alias
  change shellLift 0 p = 1 / 4 ∧ shellLift 0 (-p) = 1 / 4 ∧ _ at ha
  have hsin : sineMomentum p = (1, 1) := by simp [sineMomentum, p]
  have hsin' : sineMomentum (-p) = (-1, -1) := by simp [sineMomentum, p, Real.sin_neg]
  have he : Complex.exp (↑p.1 * Complex.I) = Complex.I := by
    simp [p, Complex.exp_ofReal_mul_I]
  have he' : Complex.exp (↑(-p).1 * Complex.I) = -Complex.I := by
    have hf : ((-p).1 : ℂ) * Complex.I = -((p.1 : ℂ) * Complex.I) := by simp
    rw [hf, Complex.exp_neg, he, Complex.inv_I]
  have hd : dirac (plusChirality (chartFirstMajorana ω)) (1, 1) ≠ 0 := by
    intro h
    have hii := congrArg Complex.im h
    fin_cases ω <;> norm_num [dirac, chartFirstMajorana, plusChirality] at hii
  have hd' : dirac (plusChirality (chartFirstMajorana ω)) (-1, -1) =
      -dirac (plusChirality (chartFirstMajorana ω)) (1, 1) := by
    cases h : plusChirality (chartFirstMajorana ω) <;>
      apply Complex.ext <;> norm_num [dirac, h]
  simp only [chartCellMultiplier_eq, hp, hm, neg_neg, hsin, hsin', he, he', hd',
    ha.1, ha.2.1, zero_add, zero_mul, add_zero, mul_one, div_one, mul_neg, div_neg, neg_mul,
    neg_neg]
  push_cast
  constructor
  · trivial
  · exact mul_ne_zero Complex.I_ne_zero
      (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hd))

end TiltedIsing.Impl.Reference.GMT17Native
