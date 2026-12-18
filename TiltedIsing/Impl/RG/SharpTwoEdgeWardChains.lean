-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityTorusChainWeights
public import TiltedIsing.Impl.RG.ReferenceDensityBubbleRadialIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # The mixed density multiplier on the ordered two-source chains

§5.7.2 [`sec:height-covariance`]. The computed free bubbles determine the mixed
Neumann sum at nonzero transfer. The zero-transfer bubble vanishes
already at finite cutoff.
-/

public section

open Filter
open scoped Topology
namespace TiltedIsing.Impl.RG

/-- Passing to the UV limit in each free bubble passes to the limit in
each fixed-length ordered chain. -/
theorem referenceDensityAlternatingChain_tendsto
    {ι : Type*} {f : Filter ι} (B : ι → Bool → ℂ) (B₀ : Bool → ℂ) (v : ℂ)
    (hB : ∀ ω, Tendsto (fun n => B n ω) f (𝓝 (B₀ ω))) :
    ∀ r ω ω', Tendsto (fun n => referenceDensityAlternatingChain (B n) v r ω ω')
      f (𝓝 (referenceDensityAlternatingChain B₀ v r ω ω')) := by
  intro r
  induction r with
  | zero =>
    intro ω ω'
    by_cases h : ω = ω'
    · simpa [referenceDensityAlternatingChain, h] using hB ω
    · simpa [referenceDensityAlternatingChain, h] using
        (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℂ)) f (𝓝 0))
  | succ r ih =>
    intro ω ω'
    simp only [referenceDensityAlternatingChain]
    exact ((hB ω).mul tendsto_const_nhds).mul (ih (!ω) ω')

/-- At nonzero transfer the actual fixed-cutoff D3 bubbles converge
in every fixed-length ordered two-source chain. -/
theorem referenceDensityCutoffOrderedChain_tendsto_explicit
    (L : ℝ) (hL : 0 < L) (p : ℤ × ℤ) (hp : p ≠ 0)
    (scale v : ℂ) (r : ℕ) (ω ω' : Bool) :
    Tendsto (fun N => referenceDensityAlternatingChain
      (fun a => -scale * referenceDensityTorusBubble L hL N a p) v r ω ω')
      atTop (𝓝 (referenceDensityAlternatingChain
        (fun a => -scale * referenceDensityExplicitBubble L a p) v r ω ω')) :=
  referenceDensityAlternatingChain_tendsto _ _ v
    (fun a => (referenceDensityTorusBubble_tendsto_explicit L hL a p hp).const_mul (-scale))
    r ω ω'

/-- The ordered two-source chain has no finite-cutoff zero-transfer
component, in either diagonal or mixed chirality. -/
theorem referenceDensityAlternatingChain_zeroTransfer
    (L : ℝ) (hL : 0 < L) (N : ℕ) (scale v : ℂ) (r : ℕ) (ω ω' : Bool) :
    referenceDensityAlternatingChain
      (fun a => scale * referenceDensityTorusBubble L hL N a (0, 0)) v r ω ω' = 0 := by
  cases r <;> simp [referenceDensityAlternatingChain, referenceDensityTorusBubble_zero]

private theorem referenceDensityAlternatingChain_add_two (B : Bool → ℂ) (v : ℂ)
    (r : ℕ) (a b : Bool) :
    referenceDensityAlternatingChain B v (r + 2) a b =
      (B a * B (!a) * v ^ 2) * referenceDensityAlternatingChain B v r a b := by
  rw [show r + 2 = (r + 1) + 1 by omega, referenceDensityAlternatingChain,
    referenceDensityAlternatingChain, Bool.not_not]
  ring

private theorem referenceDensityAlternatingChain_mixed_even (B : Bool → ℂ) (v : ℂ) (a : Bool)
    (n : ℕ) : referenceDensityAlternatingChain B v (2 * n) a (!a) = 0 := by
  induction n with
  | zero => cases a <;> simp [referenceDensityAlternatingChain]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, referenceDensityAlternatingChain_add_two, ih, mul_zero]

private theorem referenceDensityAlternatingChain_mixed_odd (B : Bool → ℂ) (v : ℂ) (a : Bool)
    (n : ℕ) : referenceDensityAlternatingChain B v (2 * n + 1) a (!a) =
      (B a * B (!a) * v) * (B a * B (!a) * v ^ 2) ^ n := by
  induction n with
  | zero =>
    change referenceDensityAlternatingChain B v 1 a (!a) = _
    rw [referenceDensityAlternatingChain, referenceDensityAlternatingChain, if_pos rfl, pow_zero, mul_one]
    ring
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega,
      referenceDensityAlternatingChain_add_two, ih, pow_succ]
    ring

/-- Sum the odd chains in the mixed channel. Each extra two interactions
gives the same geometric factor. -/
theorem referenceDensityAlternatingChain_mixed_hasSum
    (B : Bool → ℂ) (v : ℂ) (a : Bool) (h : ‖B a * B (!a) * v ^ 2‖ < 1) :
    HasSum (fun r => referenceDensityAlternatingChain B v r a (!a))
      (B a * B (!a) * v / (1 - B a * B (!a) * v ^ 2)) := by
  let q := B a * B (!a) * v ^ 2
  let f r := referenceDensityAlternatingChain B v r a (!a)
  have hE : HasSum (fun n => f (2 * n)) 0 :=
    (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0).congr_fun
      (fun n => referenceDensityAlternatingChain_mixed_even B v a n)
  have hO : HasSum (fun n => f (2 * n + 1)) ((B a * B (!a) * v) * (1 - q)⁻¹) :=
    ((hasSum_geometric_of_norm_lt_one h).mul_left (B a * B (!a) * v)).congr_fun
      (fun n => referenceDensityAlternatingChain_mixed_odd B v a n)
  have hSum := HasSum.even_add_odd (f := f) hE hO
  rw [zero_add] at hSum
  exact hSum

/-- The mixed Neumann sum of the UV-removed free bubbles has exactly
the Ward denominator and sign from GMTH17 (5.11). The factor `scale`
allows for the common normalization of the two free covariances. -/
theorem referenceDensityExplicitBubble_mixedChain_hasSum_ward
    (L : ℝ) (hL : 0 < L) (p : ℤ × ℤ) (hp : p ≠ 0)
    (scale v : ℂ) (a : Bool)
    (h : ‖(scale / ((4 * Real.pi : ℝ) : ℂ)) * v‖ < 1) :
    let c := scale / ((4 * Real.pi : ℝ) : ℂ)
    let B ω := -scale * referenceDensityExplicitBubble L ω p
    let τv := -(c * v)
    HasSum (fun r => referenceDensityAlternatingChain B v r a (!a))
      (-(c * τv) / (1 - τv ^ 2)) := by
  intro c B τv
  have hπ : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hD (ω : Bool) := referenceDensityPeriodicDiracDispersion_ne_zero L hL ω hp
  have hProd : B a * B (!a) = c ^ 2 := by
    simp only [B, c, referenceDensityExplicitBubble_eq_formula, Bool.not_not]
    field_simp [hπ, hD]
  have hFactor : B a * B (!a) * v ^ 2 = τv ^ 2 := by
    rw [hProd]
    dsimp only [τv]
    ring
  have hq : ‖B a * B (!a) * v ^ 2‖ < 1 := by
    rw [hFactor, norm_pow]
    change ‖-(c * v)‖ ^ 2 < 1
    rw [norm_neg]
    exact pow_lt_one₀ (norm_nonneg _) h (by decide)
  have hh := referenceDensityAlternatingChain_mixed_hasSum B v a hq
  rw [hFactor, hProd, show c ^ 2 * v = -(c * τv) by dsimp only [τv]; ring] at hh
  exact hh

/-- At a fixed nonzero transfer the sum of the finite-cutoff ordered
mixed chains converges to the Ward multiplier. The eventual cutoff
domain is obtained from the limiting denominator. -/
theorem referenceDensityCutoffMixedChain_tendsto_ward
    (L : ℝ) (hL : 0 < L) (p : ℤ × ℤ) (hp : p ≠ 0)
    (scale v : ℂ) (a : Bool)
    (h : ‖(scale / ((4 * Real.pi : ℝ) : ℂ)) * v‖ < 1) :
    let c := scale / ((4 * Real.pi : ℝ) : ℂ)
    let τv := -(c * v)
    Tendsto (fun N => ∑' r, referenceDensityAlternatingChain
      (fun ω => -scale * referenceDensityTorusBubble L hL N ω p) v r a (!a))
      atTop (𝓝 (-(c * τv) / (1 - τv ^ 2))) := by
  intro c τv
  let B (N : ℕ) (ω : Bool) := -scale * referenceDensityTorusBubble L hL N ω p
  let B₀ (ω : Bool) := -scale * referenceDensityExplicitBubble L ω p
  have hπ : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hD (ω : Bool) := referenceDensityPeriodicDiracDispersion_ne_zero L hL ω hp
  have hProd : B₀ a * B₀ (!a) = c ^ 2 := by
    simp only [B₀, c, referenceDensityExplicitBubble_eq_formula, Bool.not_not]
    field_simp [hπ, hD]
  have hProduct : Tendsto (fun N => B N a * B N (!a)) atTop (𝓝 (c ^ 2)) := by
    rw [← hProd]
    exact ((referenceDensityTorusBubble_tendsto_explicit L hL a p hp).const_mul (-scale)).mul
      ((referenceDensityTorusBubble_tendsto_explicit L hL (!a) p hp).const_mul (-scale))
  have hDenFactor : c ^ 2 * v ^ 2 = τv ^ 2 := by dsimp only [τv]; ring
  have hNum : c ^ 2 * v = -(c * τv) := by dsimp only [τv]; ring
  have hFactor : Tendsto (fun N => B N a * B N (!a) * v ^ 2) atTop (𝓝 (τv ^ 2)) := by
    rw [← hDenFactor]
    exact hProduct.mul_const _
  have ht : ‖τv ^ 2‖ < 1 := by
    rw [norm_pow]
    change ‖-(c * v)‖ ^ 2 < 1
    rw [norm_neg]
    exact pow_lt_one₀ (norm_nonneg _) h (by decide)
  have hne : 1 - τv ^ 2 ≠ 0 := by
    intro he
    have hh : τv ^ 2 = 1 := (sub_eq_zero.mp he).symm
    rw [hh, norm_one] at ht
    exact (lt_irrefl _ ht)
  have hR : Tendsto (fun N =>
      B N a * B N (!a) * v / (1 - B N a * B N (!a) * v ^ 2))
      atTop (𝓝 (-(c * τv) / (1 - τv ^ 2))) := by
    rw [← hNum]
    exact (hProduct.mul_const _).div (tendsto_const_nhds.sub hFactor) hne
  apply hR.congr'
  filter_upwards [hFactor.norm.eventually_lt_const ht] with N hN
  exact (referenceDensityAlternatingChain_mixed_hasSum (B N) v a hN).tsum_eq.symm

end TiltedIsing.Impl.RG
