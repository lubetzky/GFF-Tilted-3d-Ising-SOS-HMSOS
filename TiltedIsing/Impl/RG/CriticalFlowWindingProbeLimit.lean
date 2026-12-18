-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCausalPrefix
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # Finite-size reserves in the critical normalization probes -/

public section
open Filter
open scoped Topology
namespace TiltedIsing.Impl.RG

/-- At any fixed positive infrared scale the winding factor pays the
inverse spacing of torus momentum probes. -/
theorem criticalWinding_rate_mul_size_tendsto_zero
    {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    Tendsto (fun N : ℕ => ((N : ℝ)+1) *
      Real.exp (-c * Real.sqrt (((N : ℝ)+1)*s))) atTop (𝓝 0) := by
  have hN : Tendsto (fun N : ℕ => (N : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2
    (c * Real.sqrt s) (by positivity)).comp (Real.tendsto_sqrt_atTop.comp hN)
  apply h.congr
  intro N
  dsimp only [Function.comp_apply]
  rw [Real.rpow_two, Real.sq_sqrt (by positivity), Real.sqrt_mul (by positivity)]
  congr 2
  ring

/-- A fixed-scale quotient row winding estimate implies little-o of the
momentum spacing in the coefficient error. This is the quantitative
limit needed for the actual finite-volume scalar comparison. -/
theorem criticalFiniteProbe_tendsto_normalizedError_of_winding
    (u : ℕ → ℝ) (p finite : ℕ → ℂ)
    {b c s B : ℝ} (hb : 0 < b) (hc : 0 < c) (hs : 0 < s)
    (hspace : ∀ᶠ N : ℕ in atTop, b / ((N : ℝ)+1) ≤ |u N|)
    (herr : ∀ᶠ N : ℕ in atTop,
      ‖p N - finite N‖ ≤ B * Real.exp (-c * Real.sqrt (((N : ℝ)+1)*s))) :
    Tendsto (fun N => ‖p N - finite N‖ / |u N|) atTop (𝓝 0) := by
  have hlim : Tendsto (fun N : ℕ => (B/b) *
      (((N : ℝ)+1) * Real.exp (-c * Real.sqrt (((N : ℝ)+1)*s)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (criticalWinding_rate_mul_size_tendsto_zero hs hc).const_mul (B/b)
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ hlim
  filter_upwards [hspace, herr] with N hN he
  let x : ℝ := (N : ℝ)+1
  have hx : 0 < x := by positivity
  calc
    _ ≤ ‖p N - finite N‖ / (b/x) :=
      div_le_div_of_nonneg_left (norm_nonneg _) (div_pos hb hx) hN
    _ ≤ (B * Real.exp (-c * Real.sqrt (x*s))) / (b/x) :=
      div_le_div_of_nonneg_right he (div_nonneg hb.le hx.le)
    _ = _ := by
      change (B * Real.exp (-c * Real.sqrt (x*s))) / (b/x) =
        (B/b) * (x * Real.exp (-c * Real.sqrt (x*s)))
      rw [div_div_eq_mul_div]
      ring

/-- Comparing the same two quadratic symbols at momenta with spacing
at least of order 1/N suffices to identify their scalar readouts when
their difference carries the fixed-scale winding reserve. -/
theorem criticalReferenceScalarReadout_eq_of_windingProbes
    (D : AdaptedInfraredCutoffData) (j : ℕ) (U V : JetKernel D.shell.p)
    (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝[≠] 0))
    {b c s B : ℝ} (hb : 0 < b) (hc : 0 < c) (hs : 0 < s)
    (hspace : ∀ᶠ N : ℕ in atTop, b / ((N : ℝ)+1) ≤ |u N|) :
    let f := fun t : ℝ =>
      U.symbol 1 (jetQuadraticLabels 0) (fun _ => t • jetMomentumBasis 0)
    let g := fun t : ℝ =>
      V.symbol 1 (jetQuadraticLabels 0) (fun _ => t • jetMomentumBasis 0)
    DifferentiableAt ℝ f 0 → DifferentiableAt ℝ g 0 → f 0 = g 0 →
    (∀ᶠ N : ℕ in atTop,
      ‖f (u N) - g (u N)‖ ≤ B * Real.exp (-c * Real.sqrt (((N : ℝ)+1)*s))) →
    criticalReferenceScalarReadout (criticalHalfCutoff D) j U =
      criticalReferenceScalarReadout D j V := by
  intro f g hf hg hzero herr
  apply criticalReferenceScalarReadout_eq_of_approximateProbes D j U V u hu hf hg hzero
  exact criticalFiniteProbe_tendsto_normalizedError_of_winding u
    (fun N => f (u N)) (fun N => g (u N)) hb hc hs hspace herr

/-- A fixed-root limit alone supplies no stretched-exponential rate:
a scalar error of order 1/N has the required limit and violates every
such eventual bound. This is a numerical implication check. -/
theorem criticalWinding_rate_not_implied_by_convergence
    {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (B : ℝ) :
    Tendsto (fun N : ℕ => ((N : ℝ)+1)⁻¹) atTop (𝓝 0) ∧
      ¬ (∀ᶠ N : ℕ in atTop, ((N : ℝ)+1)⁻¹ ≤
        B * Real.exp (-c * Real.sqrt (((N : ℝ)+1)*s))) := by
  have hN : Tendsto (fun N : ℕ => (N : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  refine ⟨tendsto_inv_atTop_zero.comp hN, ?_⟩
  intro he
  have he' : ∀ᶠ N : ℕ in atTop, 1 ≤
      B * (((N : ℝ)+1) * Real.exp (-c * Real.sqrt (((N : ℝ)+1)*s))) := by
    filter_upwards [he] with N hN
    let x : ℝ := (N : ℝ)+1
    have hx : 0 < x := by positivity
    change x⁻¹ ≤ B * Real.exp (-c * Real.sqrt (x*s)) at hN
    calc
      1 = x * x⁻¹ := (mul_inv_cancel₀ hx.ne').symm
      _ ≤ x * (B * Real.exp (-c * Real.sqrt (x*s))) := mul_le_mul_of_nonneg_left hN hx.le
      _ = _ := by change _ = B * (x * Real.exp (-c * Real.sqrt (x*s))); ring
  have hlim := (criticalWinding_rate_mul_size_tendsto_zero hs hc).const_mul B
  have hzero : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds
    (by simpa only [mul_zero] using hlim) he'
  norm_num at hzero

end TiltedIsing.Impl.RG
