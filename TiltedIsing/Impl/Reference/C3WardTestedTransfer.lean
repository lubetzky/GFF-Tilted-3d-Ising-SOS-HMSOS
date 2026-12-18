-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeSeparatedPairDensityOuter
import TiltedIsing.Impl.RG.ReferenceDensityShellBubble
import TiltedIsing.Impl.RG.ReferenceDensityTorusGreen
import Mathlib.Tactic

/-! # The tested equal-chirality transfer in canonical length units

The right-hand side of the proof of Proposition 5.50 [`thm:sharp-source-flow`]. A fixed-period
test uses finitely many nonzero Fourier labels. The evaluated multiplier
has the periodic Riemann-sum limit in the original canonical coordinates.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The uncalibrated equal-chirality multiplier, including the free bubble. -/
noncomputable def packet7C3WardSameMultiplier
    (P : GMT20WardTorusParameters) (u : ℂ) (ω : Bool) (p : ℝ × ℝ) : ℂ :=
  let d := referenceDensityShellDispersion ω p
  let b := ((4 * Real.pi : ℝ) : ℂ)
  let τ := ((P.adaptedPotentialFourier p * u) / b) ^ 2
  (star d / (b * d)) / (1 - τ)

private theorem sameDispersion_neg_other (ω : Bool) (p : ℝ × ℝ) :
    -referenceDensityShellDispersion (!ω) p = star (referenceDensityShellDispersion ω p) := by
  rcases p with ⟨p₁,p₂⟩
  cases ω <;> apply Complex.ext <;>
    simp [referenceDensityShellDispersion, referenceDensityDiracDispersion, Complex.mul_re,
      Complex.mul_im]

/-- The fixed-label limit uses the whole bubble on the prescribed Fourier
grid. The cutoffs are those of the supplied profile in canonical units. -/
theorem packet7C3WardSameMultiplier_finiteTransfer
    (P : GMT20WardTorusParameters) {w δ : ℝ}
    (hP : ReferenceLatticeWardHasGaussianWidth P w) (hδ : 0 < δ) (hw : δ ≤ w)
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1) :
    ∃ ε > (0 : ℝ), ∀ S ∈ K, ∀ V ≥ (1 : ℝ), let B := Real.sqrt V • S
      ∀ (hB : B.det ≠ 0) (T : Finset (ℤ × ℤ)), (∀ k ∈ T, k ≠ 0) →
        ∀ (ω : Bool) (u : ℂ), ‖u‖ < ε → ∀ (a : (ℤ × ℤ) → ℂ),
          let D := referenceLatticeDatum χ B hB
          let v p := P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p)
          let J (k : ℤ × ℤ) : Fin 2 → ReferenceDensityTorusSource :=
            fun i => if i = 0 then {⟨ω, k, 1⟩} else {⟨ω, -k, 1⟩}
          let W k N A := referenceLatticeCarrierWardInsertion (D N) u v
            (referenceLatticeCarrierHigherSourceProduct (D N) (J k) A)
          Tendsto (fun N => ∑ k ∈ T, a k * referenceTorus_terminalCoefficient (W k N) (W k N ∅))
            atTop (𝓝 (∑ k ∈ T, a k * ((referenceLatticeVolume B : ℂ)⁻¹ *
              packet7C3WardSameMultiplier P u ω (referenceLatticePeriodicMomentum B k)))) := by
  obtain ⟨ε, hε, H⟩ := referenceLatticeSameDensityTransfer_tendsto_of_gaussianWidth P hP hδ hw χ K hK hvol
  refine ⟨min ε (4 * Real.pi), lt_min hε (by positivity), ?_⟩
  intro S hS V hV B hB T hT ω u hu a D v J W
  apply tendsto_finsetSum
  intro k hk
  let b := ((4 * Real.pi : ℝ) : ℂ)
  let p := referenceLatticePeriodicMomentum B k
  let τ := ((v k * u) / b) ^ 2
  let β := -referenceLatticeExplicitBubble B ω k
  have hb : ‖b‖ = 4 * Real.pi := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hτ : ‖τ‖ < 1 := by
    rw [show τ = ((v k * u) / b)^2 from rfl, norm_pow, norm_div, norm_mul, hb]
    have hv : ‖v k‖ ≤ 1 := hP.norm_le_one p
    have h : ‖v k‖ * ‖u‖ < 4 * Real.pi :=
      (mul_le_of_le_one_left (norm_nonneg _) hv).trans_lt (hu.trans_le (min_le_right _ _))
    exact pow_lt_one₀ (by positivity) ((div_lt_one (by positivity)).mpr h) (by decide)
  have hden : 1 - τ ≠ 0 := by
    intro he
    have heq := sub_eq_zero.mp he
    rw [← heq, norm_one] at hτ
    exact (lt_irrefl _ hτ)
  have hβ : β = star (referenceDensityShellDispersion ω p) / (b * referenceDensityShellDispersion ω p) := by
    change -(referenceDensityShellDispersion (!ω) p / (b * referenceDensityShellDispersion ω p)) = _
    rw [← neg_div, sameDispersion_neg_other]
  have hm : β + β * τ / (1 - τ) = packet7C3WardSameMultiplier P u ω p := by
    change β + β * τ / (1 - τ) = (star (referenceDensityShellDispersion ω p) /
      (b * referenceDensityShellDispersion ω p)) / (1 - τ)
    rw [← hβ]
    field_simp
    ring
  have h := H S hS V hV hB k (hT k hk) ω u (hu.trans_le (min_le_left _ _))
  dsimp only at h
  change Tendsto (fun N => referenceTorus_terminalCoefficient (W k N) (W k N ∅)) atTop
    (𝓝 ((referenceLatticeVolume B : ℂ)⁻¹ * (β + β * τ / (1 - τ)))) at h
  rw [hm] at h
  exact h.const_mul (a k)

private theorem sameMultiplier_continuous_bounded
    (P : GMT20WardTorusParameters) {w : ℝ} (hP : ReferenceLatticeWardHasGaussianWidth P w)
    (u : ℂ) (hu : ‖u / ((4 * Real.pi : ℝ) : ℂ)‖ < 1) (ω : Bool) :
    ∃ C ≥ (0 : ℝ), (∀ p ≠ 0, ContinuousAt (packet7C3WardSameMultiplier P u ω) p) ∧
      ∀ p, ‖packet7C3WardSameMultiplier P u ω p‖ ≤ C := by
  let b := ((4 * Real.pi : ℝ) : ℂ)
  let a := ‖u / b‖ ^ 2
  let d := referenceDensityShellDispersion ω
  let v := P.adaptedPotentialFourier
  let τ p := ((v p * u) / b) ^ 2
  have ha : a < 1 := pow_lt_one₀ (norm_nonneg _) hu (by decide)
  have hb : ‖b‖ = 4 * Real.pi := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hτ (p : ℝ × ℝ) : ‖τ p‖ ≤ a := by
    change ‖((v p * u) / b) ^ 2‖ ≤ a
    rw [show v p * u / b = (u / b) * v p by ring, norm_pow, norm_mul, mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hP.norm_le_one p))
  have hden (p : ℝ × ℝ) : 1 - a ≤ ‖1 - τ p‖ := by
    have ht := norm_sub_norm_le (1 : ℂ) (τ p)
    rw [norm_one] at ht
    exact (sub_le_sub_left (hτ p) 1).trans ht
  refine ⟨(4 * Real.pi)⁻¹ / (1 - a), by positivity, ?_, ?_⟩
  · intro p hp
    have hd : Continuous d := by
      change Continuous (referenceDensityShellDispersion ω)
      rw [referenceDensityShellDispersion_eq_linearMap]
      exact (referenceDensityShellDispersionLinearMap ω).continuous
    have hv : Continuous v := by
      have hEq : v = fun p => (referenceLatticeWardGaussianWidthWeight w 0 p : ℂ) := funext hP
      rw [hEq]
      unfold referenceLatticeWardGaussianWidthWeight
      fun_prop
    have hτc : Continuous τ := ((hv.mul continuous_const).div_const b).pow 2
    have hdn : d p ≠ 0 := by
      rw [← norm_ne_zero_iff, show ‖d p‖ = momentumNorm p from referenceDensityShellDispersion_norm ω p]
      exact ((norm_pos_iff.mpr hp).trans_le (momentumProductNorm_le p)).ne'
    have hbn : b ≠ 0 := norm_pos_iff.mp (by rw [hb]; positivity)
    have hβ := (continuous_star.comp hd).continuousAt.div
      ((continuous_const.mul hd).continuousAt) (mul_ne_zero hbn hdn)
    exact hβ.div ((continuous_const.sub hτc).continuousAt)
      (norm_pos_iff.mp ((sub_pos.mpr ha).trans_le (hden p)))
  · intro p
    change ‖(star (d p) / (b * d p)) / (1 - τ p)‖ ≤ _
    have hβ : ‖star (d p) / (b * d p)‖ ≤ (4 * Real.pi)⁻¹ := by
      rw [norm_div, norm_star, norm_mul, hb, mul_comm (4 * Real.pi), ← div_div]
      by_cases hz : ‖d p‖ = 0
      · simpa only [hz, zero_div] using (inv_nonneg.mpr (show 0 ≤ 4 * Real.pi by positivity))
      · rw [div_self hz, one_div]
    rw [norm_div]
    exact div_le_div₀ (by positivity) hβ (sub_pos.mpr ha) (hden p)

/-- The volume limit of the full evaluated equal-chirality multiplier.
Compact Fourier tests supply the Gaussian envelope for the free bubble too.
The multiplier is evaluated with the zero convention at the origin. -/
theorem packet7C3WardSameMultiplier_periodicRiemannSum
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (S : ι → Matrix (Fin 2) (Fin 2) ℝ) (t : ι → ℝ)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1)
    (hS : ∀ᶠ i in l, S i ∈ K) (ht : Tendsto t l atTop)
    (P : GMT20WardTorusParameters) {w : ℝ} (hP : ReferenceLatticeWardHasGaussianWidth P w)
    (u : ℂ) (hu : ‖u / ((4 * Real.pi : ℝ) : ℂ)‖ < 1) (ω : Bool)
    (φ : (ℝ × ℝ) → ℂ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun i =>
      let B := t i • S i
      (referenceLatticeVolume B : ℂ)⁻¹ * ∑' k : ℤ × ℤ,
        (let p := referenceLatticePeriodicMomentum B k
         φ p * packet7C3WardSameMultiplier P u ω p))
      l (𝓝 ((((4 * Real.pi ^ 2 : ℝ) : ℂ))⁻¹ * ∫ p, φ p * packet7C3WardSameMultiplier P u ω p)) := by
  obtain ⟨C, hC, hcont, hbound⟩ := sameMultiplier_continuous_bounded P hP u hu ω
  let r (p : ℝ × ℝ) := p.1^2 + p.2^2
  have hrc : Continuous r := by unfold r; fun_prop
  obtain ⟨R, hR⟩ := hc.bddAbove_image hrc.continuousOn
  obtain ⟨A, hA⟩ := hc.bddAbove_image hφ.norm.continuousOn
  refine referenceLatticePeriodicRiemannSum_tendsto_of_continuousAt_ne_zero
    S t K hK hvol hS ht (fun p => φ p * packet7C3WardSameMultiplier P u ω p)
    (fun p hp => hφ.continuousAt.mul (hcont p hp))
    (C := max A 0 * C * Real.exp R) (c := 1) (by positivity) (by norm_num) ?_
  intro p
  by_cases hp : p ∈ tsupport φ
  · calc
      _ ≤ max A 0 * C := by
        rw [norm_mul]
        exact mul_le_mul ((hA ⟨p, hp, rfl⟩).trans (le_max_left _ _)) (hbound p)
          (norm_nonneg _) (le_max_right _ _)
      _ ≤ max A 0 * C * Real.exp R * Real.exp (-1 * (p.1 ^ 2 + p.2 ^ 2)) := by
        rw [mul_assoc, ← Real.exp_add]
        refine le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr ?_)
        have hRp : r p ≤ R := hR ⟨p, hp, rfl⟩
        dsimp only [r] at hRp
        linarith
  · have hz : φ p = 0 := by
      by_contra h
      exact hp (subset_closure h)
    rw [hz, zero_mul, norm_zero]
    positivity

end TiltedIsing.Impl.Reference
