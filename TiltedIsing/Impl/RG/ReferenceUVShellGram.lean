-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityTorusGreen
public import TiltedIsing.Impl.RG.InfraredTorusDiscreteGram
import Mathlib.Tactic

/-! # Gram vectors for the normalized continuum UV shells

The Hilbert norm uses the same reciprocal-grid mass
(L^{-2}) as the spatial covariance.
-/

public section
open Classical MeasureTheory
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- The active finite Fourier carrier of an individual reference shell. -/
@[expose] noncomputable def referenceUV_shellActive (L : ℝ) (hL : 0 < L) (M : ℕ) (j : ℤ) :
    Finset (ReferenceDensityRetainedMode L hL M) :=
  Finset.univ.filter (fun k => referenceDensityShellCutoff L j k.1 ≠ 0)

/-- The physical UV shell has a normalized Gram representation with
squared vector norms bounded by (1000,2^j). It holds pointwise for
every pair of positions on the covering plane. -/
theorem referenceUV_finiteShell_gram (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (j : ℤ) (hj : 0 ≤ j) (ω : Bool) :
    let μ := infraredDiscreteMomentumMeasure (referenceUV_shellActive L hL M j)
      (fun k => referenceDensityShellMomentum L k.1) (L^2)⁻¹
    ∃ A B : (ℝ × ℝ) → Lp ℂ 2 μ,
      (∀ x y, referenceDensityFiniteTorusShellKernel L hL M j ω (x-y) = ⟪A x, B y⟫_ℂ) ∧
      (∀ x, ‖A x‖^2 ≤ 1000 * (2 : ℝ)^j) ∧
      (∀ y, ‖B y‖^2 ≤ 1000 * (2 : ℝ)^j) := by
  dsimp only
  let S := referenceUV_shellActive L hL M j
  let p := fun k : ReferenceDensityRetainedMode L hL M => referenceDensityShellMomentum L k.1
  let m := referenceDensityShellProfilePropagator j ω
  let s : ℝ := (2 : ℝ)^j
  have hs : 0 < s := by dsimp [s]; positivity
  have hs₁ : 1 ≤ s := one_le_zpow₀ (by norm_num) hj
  have hm (k : ReferenceDensityRetainedMode L hL M) :
      m (p k) = referenceDensityShellPropagator L j ω k.1 := rfl
  have hcap : ∀ k ∈ S, ‖m (p k)‖ ≤ (2 : ℝ) ^ (-(j - 1)) := by
    intro k hk
    rw [hm]
    have hk' := (Finset.mem_filter.mp hk).2
    simpa [hk'] using referenceDensityShellPropagator_norm_le_of_cutoff L hL j ω k.1
  obtain ⟨A, B, hi, hA, hB⟩ := infraredDiscreteGram_bound S p ((L^2)⁻¹)
    ((2 : ℝ)^(-(j-1))) (by positivity) m hcap
  have hcard : (S.card : ℝ) ≤ 100 * ((L * (2*s))^2 + 1) := by
    have hn : S.card ≤ (referenceDensityShiftedLatticeBall L ((2 : ℝ)^(j+1))).ncard := by
      have hz (k : ℤ × ℤ) : k + (0, 0) = k := by ext <;> simp
      simpa [S, referenceUV_shellActive, hz] using
        referenceDensityShellActiveModes_card_le L hL₁ hL M j (0, 0)
    have hn' := referenceDensityShiftedLatticeBall_ncard_le L ((2 : ℝ)^(j+1)) hL₁ (by positivity)
    have he : (2 : ℝ)^(j+1) = 2*s := by
      rw [zpow_add₀ (by norm_num), zpow_one, mul_comm]
    have hcast : (S.card : ℝ) ≤ ((referenceDensityShiftedLatticeBall L ((2 : ℝ)^(j+1))).ncard : ℝ) := by
      exact_mod_cast hn
    exact hcast.trans (by simpa only [he] using hn'.2)
  have hscale : (2 : ℝ)^(-(j-1)) = 2/s := by
    rw [show -(j-1) = 1-j by omega, zpow_sub₀ (by norm_num), zpow_one]
  have hconst : (L^2)⁻¹ * (S.card : ℝ) * (2 : ℝ)^(-(j-1)) ≤ 1000*s := by
    have hLs : 1 ≤ L*s := (by simpa using mul_le_mul hL₁ hs₁ (by norm_num) hL.le)
    have hsq : 1 ≤ (L*s)^2 := one_le_pow₀ hLs
    calc
      _ ≤ (L^2)⁻¹ * (500*(L*s)^2) * (2/s) := by
        rw [hscale]
        gcongr
        nlinarith only [hcard, hsq]
      _ = _ := by field_simp <;> ring
  refine ⟨fun x => A (-x), fun y => B (-y), ?_,
    fun x => (hA (-x)).trans hconst, fun y => (hB (-y)).trans hconst⟩
  intro x y
  rw [← hi]
  have hphase (k : ReferenceDensityRetainedMode L hL M) :
      Complex.I * (momentumPairing (p k) (-x - -y) : ℂ) =
        referenceDensityTorusRawFourierPhase L k.1 (x-y) := by
    unfold referenceDensityTorusRawFourierPhase momentumPairing p
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
    push_cast
    ring
  simp_rw [hphase, hm]
  unfold referenceDensityFiniteTorusShellKernel
  simp only [Complex.ofReal_inv, Complex.ofReal_pow]
  congr 1
  simp only [S, referenceUV_shellActive, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : referenceDensityShellCutoff L j k.1 ≠ 0
  · simp [hk, mul_comm]
  · have hz : referenceDensityShellCutoff L j k.1 = 0 := not_ne_iff.mp hk
    simp [hk, referenceDensityShellPropagator, hz]

end TiltedIsing.Impl.RG
