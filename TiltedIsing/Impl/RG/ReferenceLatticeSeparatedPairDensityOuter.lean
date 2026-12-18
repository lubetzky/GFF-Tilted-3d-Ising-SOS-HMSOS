-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeSeparatedPairRiemann
public import TiltedIsing.Impl.RG.ReferenceLatticeSeparatedPairDensityTransfer
import TiltedIsing.Impl.RG.ReferenceLatticeWardMixedUV
import Mathlib.Tactic

/-! # The planar limit of the evaluated equal-chirality correction -/

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.RG

/-- On the actual periodic transfer grid the cell area is `(2π)²/V`.
A Gaussian-dominated integrand can have a discontinuity at zero, including
an arbitrary choice of value there within the Gaussian bound. -/
theorem referenceLatticePeriodicRiemannSum_tendsto_of_continuousAt_ne_zero
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (S : ι → Matrix (Fin 2) (Fin 2) ℝ) (t : ι → ℝ)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1)
    (hS : ∀ᶠ i in l, S i ∈ K) (ht : Tendsto t l atTop)
    (G : ℝ × ℝ → ℂ) (hG : ∀ p ≠ 0, ContinuousAt G p) {C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c)
    (hbound : ∀ p, ‖G p‖ ≤ C * Real.exp (-c * (p.1 ^ 2 + p.2 ^ 2))) :
    Tendsto (fun i =>
      let B := t i • S i
      (referenceLatticeVolume B : ℂ)⁻¹ * ∑' k : ℤ × ℤ, G (referenceLatticePeriodicMomentum B k))
      l (𝓝 ((((4 * Real.pi ^ 2 : ℝ) : ℂ))⁻¹ * ∫ p, G p)) := by
  let h i := 2 * Real.pi / t i
  let M i := (S i).transpose⁻¹
  have hh : Tendsto h l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop ht, ?_⟩
    filter_upwards [ht.eventually_gt_atTop 0] with i hi
    exact div_pos (by positivity) hi
  have htrans : Continuous (Matrix.transpose : Matrix (Fin 2) (Fin 2) ℝ → _) := by fun_prop
  let T := Matrix.transpose '' K
  have hT : IsCompact T := hK.image htrans
  have hdet (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A ∈ K) : A.det ≠ 0 := by
    intro hz
    simpa [referenceLatticeVolume, hz] using hvol A hA
  have hTinv : IsCompact ((fun A : Matrix (Fin 2) (Fin 2) ℝ => A⁻¹) '' T) := by
    apply hT.image_of_continuousOn
    rintro _ ⟨A, hA, rfl⟩
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_matrix_inv
    rw [Matrix.det_transpose]
    simpa using NormedRing.inverse_continuousAt (Units.mk0 A.det (hdet A hA))
  obtain ⟨E₀, hE₀, h₀⟩ := referenceLattice_compact_uniform_upper_bound T hT
  obtain ⟨E₁, hE₁, h₁⟩ := referenceLattice_compact_uniform_upper_bound _ hTinv
  let E := max E₀ E₁
  have hE : 0 < E := hE₀.trans_le (le_max_left _ _)
  have hM : ∀ᶠ i in l, |(M i).det| = 1 ∧ ∀ x : ℝ × ℝ,
      momentumNorm (referenceLatticeMatrixApply (M i) x) ≤ E * momentumNorm x ∧
      momentumNorm (referenceLatticeMatrixApply (M i)⁻¹ x) ≤ E * momentumNorm x := by
    filter_upwards [hS] with i hi
    have ht' : (S i).transpose ∈ T := ⟨S i, hi, rfl⟩
    refine ⟨?_, fun x => ⟨?_, ?_⟩⟩
    · simp only [M, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Matrix.det_transpose, abs_inv]
      change (referenceLatticeVolume (S i))⁻¹ = _
      rw [hvol _ hi, inv_one]
    · exact (h₁ _ ⟨_, ht', rfl⟩ x).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (momentumNorm_nonneg x))
    · dsimp only [M]
      rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (by
        rw [Matrix.det_transpose]
        exact hdet _ hi))]
      exact (h₀ _ ht' x).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (momentumNorm_nonneg x))
  have hsum := (referenceLatticePuncturedRiemannSum_tendsto h hh M E hE hM
    G hG hC hc hbound).const_mul ((((4 * Real.pi ^ 2 : ℝ) : ℂ))⁻¹)
  refine hsum.congr' ?_
  filter_upwards [hS, ht.eventually_gt_atTop 0] with i hi hti
  dsimp only
  have hp (k : ℤ × ℤ) : referenceLatticeMatrixApply (M i) (h i * k.1, h i * k.2) =
      referenceLatticePeriodicMomentum (t i • S i) k := by
    rw [referenceLatticePeriodicMomentum_dilate _ (hdet _ hi) _ hti,
      referenceLatticePeriodicMomentum]
    change referenceLatticeMatrixApply (M i) (h i • ((k.1 : ℝ), (k.2 : ℝ))) = _
    rw [referenceLatticeMatrixApply_smul, smul_smul]
    simp only [M, Matrix.transpose_nonsing_inv, h, div_eq_mul_inv, mul_comm]
  simp_rw [hp]
  rw [← mul_assoc, referenceLatticeVolume_dilate, hvol _ hi, mul_one]
  congr 1
  have hti' : (t i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hti.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [h, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  field_simp <;> norm_num

end TiltedIsing.Impl.RG
