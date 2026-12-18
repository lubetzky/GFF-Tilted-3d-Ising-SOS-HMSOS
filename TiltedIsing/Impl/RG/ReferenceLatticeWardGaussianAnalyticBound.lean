-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardGaussianWidth
public import TiltedIsing.Impl.RG.ReferenceLatticeWardPhysicalShift
import TiltedIsing.Impl.RG.ReferenceLatticeWardSourceCauchy
import TiltedIsing.Impl.RG.ReferenceLatticeArbitraryTraceDilation
import TiltedIsing.Impl.RG.ReferenceLatticeGaussianSample
import TiltedIsing.Impl.RG.ReferenceLatticeShellDifference
import Mathlib.Tactic

/-! # Analytic bounds for the two physical Ward readouts -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Physical modulation changes only the linear term of the width-dependent multiplier. -/
theorem referenceLatticeWardModulatedSample_eq_width
    (B : Matrix (Fin 2) (Fin 2) ℝ) (ρ : ℝ) (a : ℝ × ℝ) :
    referenceDensityModulatedSample (referenceLatticeWardLabelShift B a)
        (fun k => (referenceLatticeWardGaussianWidthWeight ρ 0
          (referenceLatticePeriodicMomentum B k) : ℂ)) =
      fun k => (referenceLatticeWardGaussianWidthWeight ρ a
        (referenceLatticePeriodicMomentum B k) : ℂ) := by
  funext k
  rw [referenceDensityModulatedSample, referenceLatticeWardMomentumCharacter_eq,
    referenceLatticeWardPeriodicMomentum_neg, ← Complex.ofReal_mul]
  unfold referenceLatticeWardGaussianWidthWeight
  rw [← Real.exp_add]
  congr 2
  simp [momentumPairing]
  ring

private theorem referenceLatticeWardSourceCost_polarized_eq
    (B : Matrix (Fin 2) (Fin 2) ℝ) (k : ℤ × ℤ) (ω ε : Bool) (z : ℂ) :
    referenceLatticeWardSourceCost B
        {⟨ω, k, z⟩, ⟨!ω, -k, if ε then z else -z⟩} =
      2 * referenceLatticeWardSobolevWeight B k * ‖z‖ ^ 2 / referenceLatticeVolume B := by
  let J : ReferenceDensityTorusSource := {⟨ω, k, z⟩, ⟨!ω, -k, if ε then z else -z⟩}
  have hne : (⟨ω, k, z⟩ : ReferenceDensityTorusSourceTerm) ≠
      ⟨!ω, -k, if ε then z else -z⟩ := by cases ω <;> simp
  have hcoef (c : Bool) (p : ℤ × ℤ) : referenceLatticeWardSourceCoefficient J c p =
      (if ω = c ∧ k = p then z else 0) +
        (if (!ω) = c ∧ -k = p then (if ε then z else -z) else 0) := by
    unfold referenceLatticeWardSourceCoefficient
    dsimp only [J]
    rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton]
  have hF : J.image (fun j => j.momentum) = {k, -k} := by
    simp only [J, Finset.image_insert, Finset.image_singleton]
  change referenceLatticeWardSourceCost B J = _
  unfold referenceLatticeWardSourceCost
  rw [hF]
  simp_rw [hcoef]
  by_cases hk : k = -k
  · rw [← hk, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.sum_singleton]
    cases ω <;> cases ε <;> simp <;> ring
  · have hk' : -k ≠ k := Ne.symm hk
    rw [Finset.sum_insert (by simpa using hk), Finset.sum_singleton]
    cases ω <;> cases ε <;> simp [hk, hk', referenceLatticeWardSobolevWeight_neg] <;> ring

private theorem referenceLatticeWardGaussianSourceCost_onCircle
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hV : 1 ≤ referenceLatticeVolume B)
    (k : ℤ × ℤ) (ω ε : Bool) (z : ℂ)
    (hz : ‖z‖ = (Real.sqrt (referenceLatticeWardSobolevWeight B k))⁻¹) :
    referenceLatticeWardSourceCost B
        {⟨ω, k, z⟩, ⟨!ω, -k, if ε then z else -z⟩} ≤ 2 := by
  have hw : 0 < referenceLatticeWardSobolevWeight B k := by
    unfold referenceLatticeWardSobolevWeight
    positivity
  rw [referenceLatticeWardSourceCost_polarized_eq, hz, inv_pow, Real.sq_sqrt hw.le]
  apply (div_le_iff₀ (by linarith)).2
  rw [mul_assoc, mul_inv_cancel₀ hw.ne', mul_one]
  linarith

/-- Cutoff-uniform vacuum and mixed insertion bounds on the unit carrier. The radius is common
across the compact shape family and all areas (V≥1). The prefactor and the integer-label decay
rate may depend on the torus. -/
theorem referenceLatticeWardUnitFixedVolumeAnalyticBound_gaussianWidth
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ γ > (0 : ℝ), ∀ S ∈ K, ∀ V ≥ (1 : ℝ),
      let B := Real.sqrt V • S
      ∀ hB : B.det ≠ 0, ∃ M b : ℝ, 0 < M ∧ 0 < b ∧
        ∀ ρ ≥ δ,
        ∀ (N : ℕ) (g : ℂ), ‖g‖ < γ →
          let v := fun p => (referenceLatticeWardGaussianWidthWeight ρ 0 (referenceLatticePeriodicMomentum B p) : ℂ)
          ‖referenceLatticeTorusPartition χ B hB N g v ∅‖ ≤ M ∧
          ∀ (k : ℤ × ℤ) (ω : Bool),
            ‖referenceLatticeCarrierWardMixedInsertion (referenceLatticeDatum χ B hB N) g v k ω‖ ≤
              M * Real.exp (-b * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) := by
  obtain ⟨C, γ, hC, hγ, h⟩ :=
    referenceLatticeWardGeneratingPolynomial_norm_le_of_width χ K hK hvol δ hδ
  refine ⟨γ, hγ, ?_⟩
  intro S hS V hV B hB
  have hVB : referenceLatticeVolume B = V :=
    referenceLatticeVolume_sqrt_area S (hvol S hS) V (by linarith)
  obtain ⟨T, hT, hbound⟩ := h S hS V hV hB
  obtain ⟨b, hb, hlabel⟩ := referenceLatticeWard_exists_labelDecay B hB
  let M₀ := Real.exp (4 * C + 2 * C * V + 8 * C * γ * T)
  let M := 65536 * M₀
  have hM₀ : 0 < M₀ := Real.exp_pos _
  refine ⟨M, b, by dsimp [M]; positivity, hb, ?_⟩
  intro ρ hρ N g hg v
  let D := referenceLatticeDatum χ B hB N
  have hscalar (a : ℝ × ℝ) (ha : a.1 ^ 2 + a.2 ^ 2 ≤ 1) (J : ReferenceDensityTorusSource)
      (hJ : referenceLatticeWardSourceCost B J ≤ 2) :
      ‖referenceLatticeTorusPartition χ B hB N g
        (fun p => (referenceLatticeWardGaussianWidthWeight ρ a (referenceLatticePeriodicMomentum B p) : ℂ))
        J‖ ≤ M₀ := by
    exact (hbound ρ hρ a ha N g hg J).trans
      (Real.exp_le_exp.mpr (by
        have h₁ := mul_le_mul_of_nonneg_left hJ (show 0 ≤ 2 * C by positivity)
        linarith))
  constructor
  · exact (hscalar 0 (by norm_num) ∅ (by simp [referenceLatticeWardSourceCost])).trans
      (by dsimp [M]; linarith)
  · intro k ω
    let q := if ω then -k else k
    let H := referenceLatticeWardSobolevWeight B k
    have hH : 0 < H := by dsimp [H, referenceLatticeWardSobolevWeight]; positivity
    let r := (Real.sqrt H)⁻¹
    have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hH)
    obtain ⟨a, ha, ham⟩ := referenceLatticeWard_exists_unitShift_pairing_le
      (referenceLatticePeriodicMomentum B q)
    have hnorm : momentumNorm (referenceLatticePeriodicMomentum B q) =
        momentumNorm (referenceLatticePeriodicMomentum B k) := by
      cases ω <;> simp [q, referenceLatticeWardPeriodicMomentum_neg, momentumNorm]
    rw [hnorm] at ham
    let s := fun p => (referenceLatticeWardGaussianWidthWeight ρ a (referenceLatticePeriodicMomentum B p) : ℂ)
    have hy : ‖referenceLatticeCarrierWardMixedInsertion D g s k ω‖ ≤ M₀ * H := by
      have hh := referenceLatticeCarrierWardMixedInsertion_norm_le_of_sourceCircle D g s k ω r M₀
        hr (fun z hz ε => hscalar a ha _ (referenceLatticeWardGaussianSourceCost_onCircle B
          (hVB.symm ▸ hV) k ω ε z hz))
      convert hh using 1
      dsimp [r]
      rw [inv_pow, Real.sq_sqrt hH.le, div_inv_eq_mul]
    have hm : referenceDensityModulationFactor (referenceLatticeWardLabelShift B a) ω k *
        referenceDensityModulationFactor (referenceLatticeWardLabelShift B a) (!ω) (-k) =
          (Real.exp (momentumPairing (referenceLatticePeriodicMomentum B q) a) : ℂ) := by
      cases ω <;> simp [q, referenceDensityModulationFactor, referenceLatticeWardMomentumCharacter_eq]
    change ‖referenceLatticeCarrierWardMixedInsertion D g v k ω‖ ≤ _
    rw [referenceLatticeCarrierWardMixedInsertion_eq_modulated D g v k ω
      (referenceLatticeWardLabelShift B a), hm, referenceLatticeWardModulatedSample_eq_width,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (-momentumNorm (referenceLatticePeriodicMomentum B k) / 2) * (M₀ * H) :=
        mul_le_mul (Real.exp_le_exp.mpr ham) hy (norm_nonneg _) (Real.exp_pos _).le
      _ = M₀ * (H * Real.exp (-momentumNorm (referenceLatticePeriodicMomentum B k) / 2)) := by ring
      _ ≤ M₀ * (65536 * Real.exp (-momentumNorm (referenceLatticePeriodicMomentum B k) / 4)) :=
        mul_le_mul_of_nonneg_left (referenceLatticeWardSobolevWeight_mul_exp_le B k) hM₀.le
      _ ≤ _ := by
        change M₀ * (65536 * Real.exp _) ≤ 65536 * M₀ * Real.exp _
        rw [← mul_assoc, mul_comm M₀ (65536 : ℝ)]
        gcongr
        linarith [hlabel k]

/-- The unit-width instance of the cutoff-uniform Gaussian bound. -/
theorem referenceLatticeWardUnitFixedVolumeAnalyticBound_gaussian
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1) :
    ∃ γ > (0 : ℝ), ∀ S ∈ K, ∀ V ≥ (1 : ℝ),
      let B := Real.sqrt V • S
      ∀ hB : B.det ≠ 0, ∃ M b : ℝ, 0 < M ∧ 0 < b ∧
        ∀ (N : ℕ) (g : ℂ), ‖g‖ < γ →
          let v := fun p => (referenceLatticeWardGaussianWeight 0 (referenceLatticePeriodicMomentum B p) : ℂ)
          ‖referenceLatticeTorusPartition χ B hB N g v ∅‖ ≤ M ∧
          ∀ (k : ℤ × ℤ) (ω : Bool),
            ‖referenceLatticeCarrierWardMixedInsertion (referenceLatticeDatum χ B hB N) g v k ω‖ ≤
              M * Real.exp (-b * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) := by
  obtain ⟨γ, hγ, h⟩ :=
    referenceLatticeWardUnitFixedVolumeAnalyticBound_gaussianWidth χ K hK hvol 1 zero_lt_one
  refine ⟨γ, hγ, ?_⟩
  intro S hS V hV B hB
  obtain ⟨M, b, hM, hb, hbound⟩ := h S hS V hV hB
  refine ⟨M, b, hM, hb, ?_⟩
  simpa only [referenceLatticeWardGaussianWidthWeight_one] using (hbound 1 le_rfl)

end TiltedIsing.Impl.RG
