-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityTorusFourierIntegration
import TiltedIsing.Impl.RG.ReferenceDensityPositionComparison
import Mathlib.Tactic

/-! # Integrating the complete torus density vertices -/

public section

open MeasureTheory Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The periodic density, expressed directly on the square quotient. -/
@[expose] noncomputable def referenceDensitySpatialDensity
    (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool) (x : ReferenceUVSquareTorus L) :
    Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) :=
  ∑ p ∈ referenceDensityTorusDifferenceSet L hL N,
    referenceDensityTorusCharacter L p x • referenceDensityTorusDensityFourier L hL N ω p

/-- The spatial density is the same finite insertion as the normalized
position probes, independently of the lifts of its position. -/
theorem referenceDensitySpatialDensity_onLift
    (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool) (x : ℝ × ℝ) :
    referenceDensitySpatialDensity L hL N ω (referenceUV_toSquareTorus L x) =
      referenceUV_positionDensity L hL N ω x := by
  rw [← referenceDensityTorusDensity_eq_referenceUVPositionDensity]
  simp only [referenceDensitySpatialDensity, referenceDensityTorusCharacter_onLift]
  rfl

private theorem differenceSet_neg_mem (L : ℝ) (hL : 0 < L) (N : ℕ) {p : ℤ × ℤ}
    (hp : p ∈ referenceDensityTorusDifferenceSet L hL N) :
    -p ∈ referenceDensityTorusDifferenceSet L hL N := by
  obtain ⟨⟨a,b⟩, _, rfl⟩ := Finset.mem_image.mp hp
  apply Finset.mem_image.mpr
  refine ⟨(b,a), Finset.mem_univ _, ?_⟩
  exact (neg_sub a.val b.val).symm

private theorem spatialDensityFourier_eq_zero_of_not_mem
    (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool) (p : ℤ × ℤ)
    (hp : p ∉ referenceDensityTorusDifferenceSet L hL N) :
    referenceDensityTorusDensityFourier L hL N ω p = 0 := by
  unfold referenceDensityTorusDensityFourier bilinearForm
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  have hz : referenceDensityTorusDensityMatrix L hL N ω p i j = 0 := by
    unfold referenceDensityTorusDensityMatrix
    apply ite_eq_right
    intro h
    exact hp (Finset.mem_image.mpr ⟨((referenceDensityTorusDecode L hL N i).2,
      (referenceDensityTorusDecode L hL N j).2), Finset.mem_univ _, h.2.2⟩)
  rw [hz, zero_smul]

/-- Integrating a single Fourier source against the full spatial density
gives precisely its finite Fourier insertion with the torus area. -/
theorem referenceDensitySpatialDensity_integral_character
    (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool) (p : ℤ × ℤ) [Fact (0 < L)]
    (read : Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) →ₗ[ℂ] ℂ) :
    (∫ x, referenceDensityTorusCharacter L (-p) x * read (referenceDensitySpatialDensity L hL N ω x)) =
      (L : ℂ)^2 * read (referenceDensityTorusDensityFourier L hL N ω p) := by
  unfold referenceDensitySpatialDensity
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, ← mul_assoc,
    referenceDensityTorusCharacter_mul]
  have hc (q : ℤ × ℤ) : Continuous (fun x =>
      referenceDensityTorusCharacter L (-p + q) x * read (referenceDensityTorusDensityFourier L hL N ω q)) :=
    (referenceDensityTorusCharacter_continuous L (-p + q)).mul continuous_const
  rw [integral_finsetSum _ (fun q _ =>
    (hc q).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp_rw [integral_mul_const, referenceDensityTorusCharacter_integral]
  by_cases hp : p ∈ referenceDensityTorusDifferenceSet L hL N
  · rw [Finset.sum_eq_single_of_mem p hp]
    · simp
    · intro q _ hq
      have h : -p + q ≠ 0 := fun he => hq (by simpa using (eq_neg_of_add_eq_zero_right he))
      simp [h]
  · rw [spatialDensityFourier_eq_zero_of_not_mem L hL N ω p hp, map_zero, mul_zero]
    apply Finset.sum_eq_zero
    intro q hq
    have h : -p + q ≠ 0 := fun he => hp (by simpa [eq_neg_of_add_eq_zero_right he] using hq)
    simp [h]

/-- Integrating the two chiral densities with the spatial potential
gives the actual finite-cutoff interaction vertex. The potential
multiplier is its unnormalized Fourier integral. -/
theorem referenceDensitySpatialInteraction_eq_fourier
    (L : ℝ) (hL : 0 < L) (N : ℕ) [Fact (0 < L)]
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (read : Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) →ₗ[ℂ] ℂ) :
    (∫ xy : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L,
      (v (xy.1 - xy.2)) *
        read (referenceDensitySpatialDensity L hL N true xy.1 *
          referenceDensitySpatialDensity L hL N false xy.2)) =
      read (referenceDensityTorusInteraction L hL N 1
        (fun p => ∫ z, v z * referenceDensityTorusCharacter L p z)) := by
  let D := referenceDensityTorusDifferenceSet L hL N
  let G := referenceDensityTorusDensityFourier L hL N
  let F (p q : ℤ × ℤ) (xy : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L) :=
    (v (xy.1 - xy.2) * referenceDensityTorusCharacter L p xy.1 *
      referenceDensityTorusCharacter L q xy.2) * read (G true p * G false q)
  have hF (p q : ℤ × ℤ) : Integrable (F p q) volume := by
    have hcont : Continuous (F p q) :=
      ((((hv.comp (continuous_fst.sub continuous_snd)).mul
        ((referenceDensityTorusCharacter_continuous L p).comp continuous_fst)).mul
        ((referenceDensityTorusCharacter_continuous L q).comp continuous_snd)).mul continuous_const)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (xy : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L) :
      v (xy.1 - xy.2) *
        read (referenceDensitySpatialDensity L hL N true xy.1 *
          referenceDensitySpatialDensity L hL N false xy.2) =
        ∑ p ∈ D, ∑ q ∈ D, F p q xy := by
    simp only [referenceDensitySpatialDensity, D, F, G, Finset.sum_mul, Finset.mul_sum,
      map_sum, map_smul, smul_eq_mul, smul_mul_smul_comm, mul_assoc]
    rw [Finset.sum_comm]
  simp_rw [he]
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ fun q _ => hF p q)]
  simp only [referenceDensityTorusInteraction, map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [integral_finsetSum _ (fun q _ => hF p q)]
  simp_rw [F, integral_mul_const, referenceDensityTorusCharacter_interaction_integral L v hv]
  rw [Finset.sum_eq_single_of_mem (-p) (differenceSet_neg_mem L hL N hp)]
  · simp [G]
  · intro q _ hq
    have h : p + q ≠ 0 := fun he => hq (eq_neg_of_add_eq_zero_right he)
    simp [h]

end TiltedIsing.Impl.RG
