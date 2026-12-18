-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceFirstShellChart
public import TiltedIsing.Impl.RG.O4ReferenceAbsorbedShellResidualGram
public import TiltedIsing.Impl.RG.O4ReferenceAbsorbedShellLimits

/-! # Unit coordinates for the actual later S5 shells -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

/-- The chart at the selected S5 output scale, obtained by halving the
matching radius at each step. The bare interaction stays in the
original chart. -/
@[expose] noncomputable def o4MatchingChartAt (D : AdaptedInfraredCutoffData) :
    ℕ → AdaptedInfraredCutoffData
  | 0 => D
  | j+1 => o4HalfMatchingChart (o4MatchingChartAt D j)

/-- The matching scale of the iterated chart is the physical dyadic scale. -/
theorem o4MatchingChartAt_scale (D : AdaptedInfraredCutoffData) (j : ℕ) :
    (o4MatchingChartAt D j).shell.dStar.val = D.shell.dStar.val / (2 : ℝ)^j := by
  induction j with
  | zero => simp only [o4MatchingChartAt, pow_zero, div_one]
  | succ j ih =>
    change (o4MatchingChartAt D j).shell.dStar.val / 2 = _
    rw [ih, pow_succ, div_div]

/-- The iterated chart retains the physical determinant and coupling units. -/
theorem o4MatchingChartAt_det (D : AdaptedInfraredCutoffData) (j : ℕ) :
    o4Det (o4MatchingChartAt D j) = o4Det D := by
  induction j with
  | zero => rfl
  | succ j ih => exact (o4Det_halfMatchingChart _).trans ih

/-- Each scale uses the same cutoff profile as the original chart. -/
theorem o4MatchingChartAt_profile (D : AdaptedInfraredCutoffData) (j : ℕ) :
    (o4MatchingChartAt D j).shell.chi = D.shell.chi := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih

/-- The isotropic reference parameters stay fixed along the chart sequence. -/
theorem o4MatchingChartAt_parameters (D : AdaptedInfraredCutoffData) (j : ℕ) :
    gmt20MatchingParameters (o4MatchingChartAt D j) = gmt20MatchingParameters D := by
  induction j with
  | zero => rfl
  | succ j ih => exact (gmt20MatchingParameters_halfMatchingChart _).trans ih

/-- Increasing the UV index by the number of halvings restores the
original finite momentum carrier exactly. -/
theorem o4MatchingChartAt_uvRadius (D : AdaptedInfraredCutoffData) (N j : ℕ) :
    o4UVRadius (o4MatchingChartAt D j) (N+j) = o4UVRadius D N := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [o4MatchingChartAt, Nat.add_succ, o4UVRadius_halfMatchingChart_succ]
    exact ih

private theorem laterShellCovariance_radius_cast (P : GMT20Parameters)
    {b c : ℝ} (h : b = c) (L : ℝ) (M : ℕ) (z : ℂ) (i : Fin (irDim b L)) :
    P.shellCovariance b L M z i =
      P.shellCovariance c L M z (Fin.cast (congrArg (fun b => irDim b L) h) i) := by
  subst c
  rfl

/-- The actual later S5 shell, with its original absorption scalar,
is the unit shell in the iterated chart on the same UV mode carrier. -/
theorem o4MatchingChartAt_shellCovariance (D : AdaptedInfraredCutoffData)
    (N j : ℕ) (L : ℝ) (z : ℂ) :
    let D' := o4MatchingChartAt D j
    let b := o4UVRadius D N
    let c := o4UVRadius D' (N+j)
    let castMode := Fin.cast (congrArg (fun R => irDim R L) (o4MatchingChartAt_uvRadius D N j))
    ∀ i, (gmt20MatchingParameters D').shellCovariance c L (N+j) z i =
      (gmt20MatchingParameters D).shellCovariance b L (N+j) z (castMode i) := by
  intro D' b c castMode i
  have hP : gmt20MatchingParameters D' = gmt20MatchingParameters D := o4MatchingChartAt_parameters D j
  rw [hP]
  exact laterShellCovariance_radius_cast _ (o4MatchingChartAt_uvRadius D N j) L (N+j) z i

/-- In unit coordinates the signed position probe of the actual later
S5 covariance is the absorbed shell-zero occurrence matrix. This
transports the covariance in the BBF integrand on the original
finite-mode carrier. -/
theorem o4MatchingChartAt_shellCovariance_positionProbe
    {m : ℕ} (D : AdaptedInfraredCutoffData) (hχ : D.shell.chi = honeycombShellCutoff)
    (N j : ℕ) (L : ℝ) (hL : 0 < L) (z : ℂ) (χ ψ : Fin m → Bool)
    (x y : Fin m → ℝ × ℝ) :
    let D' := o4MatchingChartAt D j
    let M := N+j
    let S := D'.shell.dStar.val * L
    let hS := mul_pos D'.shell.dStar.property hL
    let c := fun i => (gmt20MatchingParameters D).shellCovariance (o4UVRadius D N) L M z
      (Fin.cast (congrArg (fun R => irDim R L) (o4MatchingChartAt_uvRadius D N j)) i)
    let C := o4SpatialModeCovariance D' M L hL c
    o4SpatialAbsorbedOccurrenceCovariance S hS M 0 z χ ψ x y =
      Matrix.of (fun i k => ∑ b, ∑ w,
        referenceUV_positionProbe S hS M (χ i) (x i) b * C b w *
          referenceUV_positionProbe S hS M (ψ k) (-(y k)) w) := by
  intro D' M S hS c C
  have hχ' : D'.shell.chi = honeycombShellCutoff := (o4MatchingChartAt_profile D j).trans hχ
  have hc : (gmt20MatchingParameters D').shellCovariance (o4UVRadius D' M) L M z = c :=
    funext (o4MatchingChartAt_shellCovariance D N j L z)
  have h := o4SpatialAbsorbedOccurrenceCovariance_eq_positionProbe D' hχ' M 0 L hL z χ ψ x y
  dsimp only [Nat.add_zero, Nat.cast_zero, neg_zero] at h
  rw [hc] at h
  exact h

/-- At every positive shell, the rescaled torus lines have the nested
period and UV limits on the actual S5 absorption history. The band
index uses the original UV depth plus the number of chart halvings. -/
theorem o4MatchingChartAt_absorbedLine_limits_of_ordinaryCutoffControl
    {D : AdaptedInfraredCutoffData} (hχ : D.shell.chi = honeycombShellCutoff)
    {g : ℝ} (H : O4ReferenceOrdinaryCutoffControl D g) (j : ℕ) (hj : j ≠ 0) :
    let D' := o4MatchingChartAt D j
    let s := D'.shell.dStar.val
    let z N := (gmt20MatchingParameters D).scalarRatio (o4GaussianJets D g N j)
    ∃ Z : ℂ, ‖Z‖ ≤ 1/2 ∧ Tendsto z atTop (𝓝 Z) ∧
      ∀ (ω : Bool) (x : ℝ × ℝ),
        (∀ N, Tendsto (fun L : ℝ => if hL : 0 < L then
          o4SpatialWeightedShellKernel (s*L) (mul_pos D'.shell.dStar.property hL)
            (N+j) 0 ω (o4SpatialAbsorptionFactor 0 (z N)) x else 0) atTop
          (𝓝 (o4SpatialAbsorbedPlanarKernel D' 0 (z N) ω x))) ∧
        Tendsto (fun N => o4SpatialAbsorbedPlanarKernel D' 0 (z N) ω x) atTop
          (𝓝 (o4SpatialAbsorbedPlanarKernel D' 0 Z ω x)) := by
  intro D' s z
  have hχ' : D'.shell.chi = honeycombShellCutoff := (o4MatchingChartAt_profile D j).trans hχ
  obtain ⟨Z, hZ, hlim, _⟩ :=
    o4GaussianAbsorbedShell_cutoffTendsto_of_ordinaryCutoffControl H j hj
  have hz (N : ℕ) : ‖z N‖ ≤ 1/2 := (H.scalarReserve N j hj).le
  refine ⟨Z, hZ, hlim, fun ω x => ⟨fun N => ?_, ?_⟩⟩
  · simpa only [Nat.cast_zero, neg_zero, s, o4SpatialAbsorbedPlanarKernel] using
      o4SpatialAbsorbedShell_period_tendsto D' hχ' (N+j) 0 (z N) (hz N) ω x
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N =>
      o4SpatialAbsorbedPlanarKernel_sub_le D' hχ' 0 (z N) Z (hz N) hZ ω x) ?_
    simpa only [sub_self, norm_zero, mul_zero, zero_mul, Nat.cast_zero, neg_zero, zpow_zero, mul_one]
      using (((hlim.sub_const Z).norm.const_mul 4).mul_const (1000 : ℝ))

end TiltedIsing.Impl.RG
