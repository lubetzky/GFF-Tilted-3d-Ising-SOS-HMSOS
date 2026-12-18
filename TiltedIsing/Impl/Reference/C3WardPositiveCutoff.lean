-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardCompactProfiles
import TiltedIsing.Impl.Reference.NativeUVInputC3TopTestedCoefficientLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Removing the upper cutoff in the marked positive-field series -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

/-- The restored positive-field series has a geometric upper cutoff
estimate beginning at any order for which the total number of vertices
is positive. The radius is common to the compact set of transported Gaussian widths. -/
theorem packet7C3WardUVOrder_shiftedPositiveSeries_cutoff_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ γ > 0, ∀ (G : AdaptedInfraredCutoffData), packet7InitialRadius G / 2 ∈ K →
        let s := packet7InitialRadius G / 2
        let P := packet7C3Parameters G
        ∀ (L : ℝ) (_hL : 0 < L), 1 ≤ s*L →
          ∀ {q : ℕ} (shift : ℕ) (_ : 0 < shift+q)
            (ω : Fin q → ℤˣ) (Jhat : Fin q → (ℝ × ℝ) → ℂ)
            (_hJhat : ∀ i, HasCompactSupport (Jhat i))
            (u : Finset (Fin (4*irDim (packet7InitialRadius G) L))) (_ : 2 ≤ u.card)
            (g : ℂ), ‖g / (P.discriminant : ℂ)‖ < γ →
          let a (i : Fin q) := packet7C3WardPeriodizedFourier G L (Jhat i)
          let C N r := packet7C3WardUVOrder G g L N (r+shift) ω a u
          ∃ B : ℕ → ℝ, Summable B ∧ (∀ᶠ N : ℤ in atTop, ∀ r, ‖C N r‖ ≤ B r) ∧
            ∃ b : ℕ → ℂ, ∀ r, Tendsto (fun N : ℤ => C N r) atTop (𝓝 (b r)) := by
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
    unfold ε
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  obtain ⟨γ, hγ, H⟩ := nativeUVC3TopFullPairing_geometric_of_positive_vertices_on_compact K hK hpos ε hε hsmall
  refine ⟨γ, hγ, ?_⟩
  intro G hWidth s P L hL hside q shift hshift ω Jhat hJhat u hu g hg a C
  let T := s*L
  obtain ⟨hs', k, top, S, hC⟩ := packet7C3WardUVOrder_periodized_eq_restoredPairings G L hL Jhat hJhat
  let hT : 0 < T := mul_pos hs' hL
  letI periodPositive : Fact (0 < T) := ⟨hT⟩
  let w : K := ⟨s, hWidth⟩
  let v := nativeUVTorusPotential T s hT hs'
  let d : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
  let J i := packet7C3WardSpatialProfile T (S i) (a i)
  let A i := (s : ℂ) * (L : ℂ)^2 /
      ((P.sqrtDisc : ℂ) * (T : ℂ)^2 * packet7C3WardInitialDensity G g (ω i))
  let z := g / (P.discriminant : ℂ)
  let F := (∏ i, A i) * (q.factorial : ℂ)
  let j : Fin u.card ⊕ Fin q := .inl ⟨0, by omega⟩
  let X (M r : ℕ) (β : Fin u.card → Bool × Bool) :=
    ∫ᵛ y, packet7C3WardRetainedTest (packet7InitialRadius G) L T d u β J y
      ∂[ContinuousLinearMap.mul ℝ ℂ;
        nativeUVC3TopFullCoefficient (r := r) T hT v top 0 M
          (fun i => decide (ω i = 1)) β j]
  have hJ (i : Fin q) : Continuous (J i) :=
    packet7C3WardSpatialProfile_continuous T (S i) (a i)
  have hX (β : Fin u.card → Bool × Bool) :
      ∃ D ≥ 0, ∃ b : ℕ → ℂ, ∀ M r,
        ‖X M (r+shift) β‖ * γ^(r+shift) ≤ D ∧
          ‖X M (r+shift) β - b (r+shift)‖ * γ^(r+shift) ≤ D * (3/4 : ℝ)^M := by
    obtain ⟨hm, D, hD⟩ :=
      packet7C3WardRetainedTest_measurable_bounded (packet7InitialRadius G) L T d u β J hJ
    obtain ⟨E, hE, b, hb⟩ := H w T hT hside hu (fun i => decide (ω i = 1)) β j _ hm D hD
    exact ⟨E, hE, b, fun M r => hb top M (r+shift) (by omega)⟩
  choose D hD b hb using hX
  let B r := (‖F‖ * ∑ β, D β) * (‖z‖ / γ)^(r+shift)
  have hB : Summable B :=
    ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) hγ.le)
      ((div_lt_one hγ).mpr hg)).comp_injective (fun a b h => Nat.add_right_cancel h)).mul_left _
  have hread (M r : ℕ) (hM : 1 ≤ M) :
      C ((M : ℤ)+k+1) r = (z^(r+shift) * F) * ∑ β, X M (r+shift) β := by
    have labelsNonempty : Nonempty (Fin (r+shift+q)) := ⟨⟨0, by omega⟩⟩
    have h := hC hside g ω (r+shift) M hM u j
    change C ((M : ℤ)+k+1) r =
      ((z^(r+shift) * ∏ i, A i) * (q.factorial : ℂ)) * ∑ β, X M (r+shift) β at h
    rw [mul_assoc (z^(r+shift))] at h
    exact h
  have hweighted (N : ℤ) (hN : k+2 ≤ N) (r : ℕ) :
      ‖C N r‖ ≤ B r ∧
        ‖C N r - (z^(r+shift) * F) * ∑ β, b β (r+shift)‖ ≤ B r * (3/4 : ℝ)^(N-k-1).toNat := by
    let M := (N-k-1).toNat
    have hM : 1 ≤ M := by dsimp [M]; omega
    have hindex : (M : ℤ)+k+1 = N := by dsimp [M]; omega
    have hn : ‖z^(r+shift) * F‖ = (‖F‖ * (‖z‖/γ)^(r+shift)) * γ^(r+shift) := by
      rw [norm_mul, norm_pow, div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hγ.ne'), mul_comm]
    have hsum (Y : (Fin u.card → Bool × Bool) → ℂ) (K : ℝ)
        (hY : ∀ β, ‖Y β‖ * γ^(r+shift) ≤ D β * K) :
        ‖(z^(r+shift) * F) * ∑ β, Y β‖ ≤ B r * K := by
      rw [norm_mul, hn, mul_assoc, mul_comm (γ^(r+shift))]
      calc
        _ ≤ (‖F‖ * (‖z‖/γ)^(r+shift)) * ((∑ β, ‖Y β‖) * γ^(r+shift)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)) (by positivity)
        _ ≤ (‖F‖ * (‖z‖/γ)^(r+shift)) * ∑ β, D β * K := by
          rw [Finset.sum_mul]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β _ => hY β) (by positivity)
        _ = B r * K := by rw [← Finset.sum_mul]; unfold B; ring
    rw [← hindex, hread M r hM]
    rw [show ((M : ℤ) + k + 1 - k - 1).toNat = M by omega]
    refine ⟨?_, ?_⟩
    · simpa only [mul_one] using hsum (X M (r+shift)) 1 (fun β => by simpa only [mul_one] using (hb β M r).1)
    · rw [← mul_sub, ← Finset.sum_sub_distrib]
      exact hsum (fun β => X M (r+shift) β - b β (r+shift)) ((3/4 : ℝ)^M) (fun β => (hb β M r).2)
  refine ⟨B, hB, (eventually_ge_atTop (k+2)).mono fun N hN r => (hweighted N hN r).1,
    fun r => (z^(r+shift) * F) * ∑ β, b β (r+shift), fun r => ?_⟩
  have hM : Tendsto (fun N : ℤ => (N-k-1).toNat) atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_ge_atTop ((m : ℤ)+k+1)] with N hN
    omega
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hG := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (3/4 : ℝ))
    (by norm_num)).comp hM).const_mul (B r)
  simp only [mul_zero] at hG
  exact squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _)
    ((eventually_ge_atTop (k+2)).mono fun N hN => (hweighted N hN r).2) hG

/-- The restored positive-field series has a geometric upper cutoff
estimate beginning at any order for which the total number of vertices
is positive. The shift permits the ordinary series to start at order one. -/
theorem packet7C3WardUVOrder_shiftedPositiveSeries_cutoff
    (G : AdaptedInfraredCutoffData) :
    let s := packet7InitialRadius G / 2
    let P := packet7C3Parameters G
    ∃ γ > 0, ∀ (L : ℝ) (_hL : 0 < L), 1 ≤ s*L →
      ∀ {q : ℕ} (shift : ℕ) (_ : 0 < shift+q)
        (ω : Fin q → ℤˣ) (Jhat : Fin q → (ℝ × ℝ) → ℂ)
        (_hJhat : ∀ i, HasCompactSupport (Jhat i))
        (u : Finset (Fin (4*irDim (packet7InitialRadius G) L))) (_ : 2 ≤ u.card)
        (g : ℂ), ‖g / (P.discriminant : ℂ)‖ < γ →
      let a (i : Fin q) := packet7C3WardPeriodizedFourier G L (Jhat i)
      let C N r := packet7C3WardUVOrder G g L N (r+shift) ω a u
      ∃ B : ℕ → ℝ, Summable B ∧ (∀ᶠ N : ℤ in atTop, ∀ r, ‖C N r‖ ≤ B r) ∧
        ∃ b : ℕ → ℂ, ∀ r, Tendsto (fun N : ℤ => C N r) atTop (𝓝 (b r)) := by
  intro s P
  have hs : 0 < s := (packet7C3_selectedTopCarrier G).1
  obtain ⟨γ, hγ, H⟩ := packet7C3WardUVOrder_shiftedPositiveSeries_cutoff_on_compact
    {s} isCompact_singleton (singleton_subset_iff.mpr hs)
  exact ⟨γ, hγ, H G rfl⟩

/-- The restored Ward series for a positive retained word has a summable
majorant through UV cutoff removal. The bare coupling radius is chosen
before the period, labels, profiles and retained word. Source calibration
is kept at the supplied coupling throughout the cutoff limit. -/
theorem packet7C3WardUVOrder_positiveSeries_cutoff
    (G : AdaptedInfraredCutoffData) :
    let s := packet7InitialRadius G / 2
    let P := packet7C3Parameters G
    ∃ γ > 0, ∀ (L : ℝ) (_hL : 0 < L), 1 ≤ s*L →
      ∀ {q : ℕ} [Nonempty (Fin q)]
        (ω : Fin q → ℤˣ) (Jhat : Fin q → (ℝ × ℝ) → ℂ)
        (_hJhat : ∀ i, HasCompactSupport (Jhat i))
        (u : Finset (Fin (4*irDim (packet7InitialRadius G) L))) (_ : 2 ≤ u.card)
        (g : ℂ), ‖g / (P.discriminant : ℂ)‖ < γ →
      let a (i : Fin q) := packet7C3WardPeriodizedFourier G L (Jhat i)
      let C N r := packet7C3WardUVOrder G g L N r ω a u
      ∃ B : ℕ → ℝ, Summable B ∧ (∀ᶠ N : ℤ in atTop, ∀ r, ‖C N r‖ ≤ B r) ∧
        ∃ b : ℕ → ℂ, ∀ r, Tendsto (fun N : ℤ => C N r) atTop (𝓝 (b r)) := by
  obtain ⟨γ, hγ, H⟩ := packet7C3WardUVOrder_shiftedPositiveSeries_cutoff G
  refine ⟨γ, hγ, ?_⟩
  intro L hL hside q _ ω Jhat hJhat u hu g hg
  obtain ⟨i⟩ := (inferInstance : Nonempty (Fin q))
  exact H L hL hside 0 (by simpa only [zero_add] using Nat.zero_lt_of_lt i.isLt)
    ω Jhat hJhat u hu g hg

/-- Summing the signed positive-field coefficients commutes with taking
the fixed-period UV limit. The assertion applies to each one-label
subword and to the full two-label word with independent chiralities. -/
theorem packet7C3WardUVOrder_positiveSeries_tendsto
    (G : AdaptedInfraredCutoffData) :
    let s := packet7InitialRadius G / 2
    let P := packet7C3Parameters G
    ∃ γ > 0, ∀ (L : ℝ) (_hL : 0 < L), 1 ≤ s*L →
      ∀ {q : ℕ} [Nonempty (Fin q)]
        (ω : Fin q → ℤˣ) (Jhat : Fin q → (ℝ × ℝ) → ℂ)
        (_hJhat : ∀ i, HasCompactSupport (Jhat i))
        (u : Finset (Fin (4*irDim (packet7InitialRadius G) L))) (_ : 2 ≤ u.card)
        (g : ℂ), ‖g / (P.discriminant : ℂ)‖ < γ →
      let a (i : Fin q) := packet7C3WardPeriodizedFourier G L (Jhat i)
      let C N r := packet7C3WardUVOrder G g L N r ω a u
      (∀ᶠ N : ℤ in atTop, Summable fun r => ‖C N r‖) ∧
        ∃ c : ℂ, Tendsto (fun N : ℤ => ∑' r, C N r) atTop (𝓝 c) := by
  intro s P
  obtain ⟨γ, hγ, H⟩ := packet7C3WardUVOrder_positiveSeries_cutoff G
  refine ⟨γ, hγ, ?_⟩
  intro L hL hside q _ ω Jhat hJhat u hu g hg a C
  obtain ⟨B, hB, hdom, b, hb⟩ := H L hL hside ω Jhat hJhat u hu g hg
  exact ⟨hdom.mono fun N hN => hB.of_nonneg_of_le (fun _ => norm_nonneg _) hN,
    ∑' r, b r, tendsto_tsum_of_dominated_convergence hB hb hdom⟩

end TiltedIsing.Impl.Reference
