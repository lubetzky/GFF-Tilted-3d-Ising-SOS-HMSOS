-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeShellProductScale
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable

@[expose] public section

open MeasureTheory
open scoped SchwartzMap FourierTransform ContDiff

namespace TiltedIsing.Impl.RG

/-- The unit-scale mixed-shell multiplier is a Schwartz function on the sampling plane. -/
theorem referenceLattice_shellProduct_unit_schwartz
    (χ : ReferenceLatticeProfile) (j : ℤ) (chirality : Bool) :
    ∃ f : 𝓢(ReferenceSamplingPlane, ℂ), ∀ q : Fin 2 → ℝ,
      f (WithLp.toLp 2 q) =
        referenceLatticeShellProfilePropagator χ 0 chirality (q 0, q 1) *
        referenceLatticeShellProfilePropagator χ j chirality (q 0, q 1) := by
  obtain ⟨f, R, hf, hz⟩ := referenceLattice_shellProduct_profileSchwartz_matrix χ
    (2 * Real.pi) (by positivity) 0 j chirality 1 (by simp)
  refine ⟨f, ?_⟩
  intro q
  simpa [referenceLatticeMatrixApply, Real.pi_ne_zero] using hf q

/-- The inverse interpolation is the Euclidean Fourier transform with the
source normalization and the corresponding rescaled argument. -/
theorem referenceLattice_shellProduct_inverse_eq_fourier
    (χ : ReferenceLatticeProfile) (j : ℤ) (chirality : Bool)
    (f : 𝓢(ReferenceSamplingPlane, ℂ))
    (hf : ∀ q : Fin 2 → ℝ, f (WithLp.toLp 2 q) =
      referenceLatticeShellProfilePropagator χ 0 chirality (q 0, q 1) *
      referenceLatticeShellProfilePropagator χ j chirality (q 0, q 1))
    (x : ℝ × ℝ) :
    shellInverseFourierInterpolation
      (fun q => referenceLatticeShellProfilePropagator χ 0 chirality q *
        referenceLatticeShellProfilePropagator χ j chirality q) x =
    (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℝ) •
      𝓕 f (WithLp.toLp 2 ![-x.1 / (2 * Real.pi), -x.2 / (2 * Real.pi)]) := by
  unfold shellInverseFourierInterpolation
  congr 1
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding _]
  rw [← (measurePreserving_finTwoArrow (volume : Measure ℝ)).integral_comp
    MeasurableEquiv.finTwoArrow.measurableEmbedding _]
  apply integral_congr_ae
  filter_upwards with q
  simp only [hf, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_two, smul_eq_mul, PiLp.toLp_apply,
    MeasurableEquiv.finTwoArrow_apply, MeasurableEquiv.piFinTwo_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, momentumPairing]
  rw [mul_comm]
  congr 2
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

/-- Every unit-scale mixed shell has rapid inverse-Fourier decay. -/
theorem referenceLattice_shellProduct_unit_fourier_decay
    (χ : ReferenceLatticeProfile) (j : ℤ) (chirality : Bool) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ × ℝ,
      ‖(WithLp.toLp 2 ![-x.1 / (2 * Real.pi), -x.2 / (2 * Real.pi)] :
          ReferenceSamplingPlane)‖ ^ k *
        ‖shellInverseFourierInterpolation
          (fun q => referenceLatticeShellProfilePropagator χ 0 chirality q *
            referenceLatticeShellProfilePropagator χ j chirality q) x‖ ≤ C := by
  obtain ⟨f, hf⟩ := referenceLattice_shellProduct_unit_schwartz χ j chirality
  let c : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  refine ⟨‖c‖ * SchwartzMap.seminorm ℝ k 0 (𝓕 f), mul_nonneg (norm_nonneg _) (by positivity), ?_⟩
  intro x
  rw [referenceLattice_shellProduct_inverse_eq_fourier χ j chirality f hf x, norm_smul]
  calc
    _ = ‖c‖ * (‖(WithLp.toLp 2 ![-x.1 / (2 * Real.pi), -x.2 / (2 * Real.pi)] :
      ReferenceSamplingPlane)‖ ^ k *
        ‖(𝓕 f) (WithLp.toLp 2 ![-x.1 / (2 * Real.pi), -x.2 / (2 * Real.pi)])‖) := by
          dsimp [c]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (SchwartzMap.norm_pow_mul_le_seminorm ℝ (𝓕 f) k _) (norm_nonneg _)

/-- A finite set of relative shell indices has one rapid-decay constant,
uniform in chirality. -/
theorem referenceLattice_shellProduct_finite_fourier_decay
    (χ : ReferenceLatticeProfile) (J : Finset ℤ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ∈ J, ∀ chirality : Bool, ∀ x : ℝ × ℝ,
      ‖(WithLp.toLp 2 ![-x.1 / (2 * Real.pi), -x.2 / (2 * Real.pi)] :
          ReferenceSamplingPlane)‖ ^ k *
        ‖shellInverseFourierInterpolation
          (fun q => referenceLatticeShellProfilePropagator χ 0 chirality q *
            referenceLatticeShellProfilePropagator χ j chirality q) x‖ ≤ C := by
  classical
  let c : ℤ × Bool → ℝ := fun a =>
    Classical.choose (referenceLattice_shellProduct_unit_fourier_decay χ a.1 a.2 k)
  have hc (a : ℤ × Bool) : 0 ≤ c a ∧ ∀ x : ℝ × ℝ,
      ‖(WithLp.toLp 2 ![-x.1 / (2 * Real.pi), -x.2 / (2 * Real.pi)] :
          ReferenceSamplingPlane)‖ ^ k *
        ‖shellInverseFourierInterpolation
          (fun q => referenceLatticeShellProfilePropagator χ 0 a.2 q *
            referenceLatticeShellProfilePropagator χ a.1 a.2 q) x‖ ≤ c a :=
    Classical.choose_spec (referenceLattice_shellProduct_unit_fourier_decay χ a.1 a.2 k)
  refine ⟨∑ a ∈ J.product Finset.univ, c a, Finset.sum_nonneg (fun a _ => (hc a).1), ?_⟩
  intro j hj chirality x
  exact ((hc (j, chirality)).2 x).trans
    (Finset.single_le_sum (fun a _ => (hc a).1) (Finset.mem_product.mpr ⟨hj, Finset.mem_univ _⟩))

/-- The same constant controls mixed shells at every common dyadic scale. -/
theorem referenceLattice_shellProduct_scaled_fourier_decay
    (χ : ReferenceLatticeProfile) (J : Finset ℤ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h j : ℤ, j - h ∈ J → ∀ chirality : Bool, ∀ x : ℝ × ℝ,
      ‖(WithLp.toLp 2 ![-((2 : ℝ) ^ h • x).1 / (2 * Real.pi),
          -((2 : ℝ) ^ h • x).2 / (2 * Real.pi)] : ReferenceSamplingPlane)‖ ^ k *
        ‖shellInverseFourierInterpolation
          (fun q => referenceLatticeShellProfilePropagator χ h chirality q *
            referenceLatticeShellProfilePropagator χ j chirality q) x‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := referenceLattice_shellProduct_finite_fourier_decay χ J k
  refine ⟨C, hC, ?_⟩
  intro h j hj chirality x
  rw [referenceLattice_shellProduct_inverseFourier_rescale]
  exact hbound (j - h) hj chirality ((2 : ℝ) ^ h • x)

/-- The sampling-plane Fourier argument has the source Euclidean norm,
scaled by the Fourier convention. -/
theorem referenceLattice_fourier_argument_norm (x : ℝ × ℝ) :
    ‖(WithLp.toLp 2 ![-x.1 / (2 * Real.pi), -x.2 / (2 * Real.pi)] :
        ReferenceSamplingPlane)‖ = momentumNorm x / (2 * Real.pi) := by
  have hv : ‖(WithLp.toLp 2 ![x.1, x.2] : ReferenceSamplingPlane)‖ = momentumNorm x := by
    rw [EuclideanSpace.norm_eq]
    simp [momentumNorm, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hy : (WithLp.toLp 2 ![-x.1 / (2 * Real.pi), -x.2 / (2 * Real.pi)] :
      ReferenceSamplingPlane) = (-(2 * Real.pi)⁻¹ : ℝ) •
        (WithLp.toLp 2 ![x.1, x.2] : ReferenceSamplingPlane) := by
    ext i
    fin_cases i <;> simp [div_eq_mul_inv, mul_comm]
  rw [hy, norm_smul, hv, Real.norm_eq_abs, abs_neg, abs_inv,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  ring

/-- Uniform rapid decay in the source Euclidean norm, at every shell scale. -/
theorem referenceLattice_shellProduct_scaled_momentum_decay
    (χ : ReferenceLatticeProfile) (J : Finset ℤ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h j : ℤ, j - h ∈ J → ∀ chirality : Bool, ∀ x : ℝ × ℝ,
      momentumNorm ((2 : ℝ) ^ h • x) ^ k *
        ‖shellInverseFourierInterpolation
          (fun q => referenceLatticeShellProfilePropagator χ h chirality q *
            referenceLatticeShellProfilePropagator χ j chirality q) x‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := referenceLattice_shellProduct_scaled_fourier_decay χ J k
  have hp : 0 < (2 * Real.pi) ^ k := pow_pos (by positivity) k
  refine ⟨C * (2 * Real.pi) ^ k, mul_nonneg hC hp.le, ?_⟩
  intro h j hj chirality x
  have hb := hbound h j hj chirality x
  rw [referenceLattice_fourier_argument_norm, div_pow] at hb
  apply (div_le_iff₀ hp).mp
  simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hb

/-- Mixed-shell images decay uniformly for every dilate of a compact
family of invertible lattice shapes. -/
theorem referenceLattice_shellProduct_compact_image_decay
    (χ : ReferenceLatticeProfile) (J : Finset ℤ) (k : ℕ)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ h j : ℤ, j - h ∈ J → ∀ chirality : Bool, ∀ u : ℝ × ℝ,
      ((2 : ℝ) ^ h * (t * a) * momentumNorm u) ^ k *
        ‖shellInverseFourierInterpolation
          (fun q => referenceLatticeShellProfilePropagator χ h chirality q *
            referenceLatticeShellProfilePropagator χ j chirality q)
          (referenceLatticeMatrixApply (t • B) u)‖ ≤ C := by
  obtain ⟨a, ha, hcoerce⟩ := referenceLattice_compact_dilated_coercivity K hK hdet
  obtain ⟨C, hC, hdec⟩ := referenceLattice_shellProduct_scaled_momentum_decay χ J k
  refine ⟨a, C, ha, hC, ?_⟩
  intro B hB t ht h j hj chirality u
  have hs : 0 < (2 : ℝ) ^ h := by positivity
  have hm : (2 : ℝ) ^ h * (t * a) * momentumNorm u ≤
      momentumNorm ((2 : ℝ) ^ h • referenceLatticeMatrixApply (t • B) u) := by
    change _ ≤ momentumNorm ((2 : ℝ) ^ h * (referenceLatticeMatrixApply (t • B) u).1,
      (2 : ℝ) ^ h * (referenceLatticeMatrixApply (t • B) u).2)
    rw [momentumNorm_scale _ _ hs]
    nlinarith [hcoerce B hB t ht u]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg (mul_nonneg hs.le (mul_nonneg ht.le ha.le)) (momentumNorm_nonneg u)) hm k) (norm_nonneg _)).trans
      (hdec h j hj chirality (referenceLatticeMatrixApply (t • B) u))

/-- Inverse powers above the dimension are summable on the image lattice. -/
theorem referenceLattice_momentumNorm_int_inv_pow_summable {k : ℕ} (hk : 2 < k) :
    Summable (fun n : ℤ × ℤ => (momentumNorm ((n.1 : ℝ), (n.2 : ℝ)))⁻¹ ^ k) := by
  have hs := EisensteinSeries.summable_one_div_norm_rpow
    (show (2 : ℝ) < k by exact_mod_cast hk)
  have hs' := (finTwoArrowEquiv ℤ).symm.summable_iff.mpr hs
  apply hs'.of_norm_bounded_eventually
  filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ × ℤ)] with n hn
  have hn0 : 0 < ‖(finTwoArrowEquiv ℤ).symm n‖ :=
    norm_pos_iff.mpr (fun h => hn ((finTwoArrowEquiv ℤ).symm.injective (by simpa using h)))
  have hle : ‖(finTwoArrowEquiv ℤ).symm n‖ ≤ momentumNorm ((n.1 : ℝ), (n.2 : ℝ)) := by
    have h := momentumProductNorm_le ((n.1 : ℝ), (n.2 : ℝ))
    rw [EisensteinSeries.norm_eq_max_natAbs]
    simpa [Prod.norm_def, Real.norm_eq_abs, finTwoArrowEquiv_symm_apply,
      Nat.cast_max, Nat.cast_natAbs, Int.cast_abs] using h
  have hnon : 0 ≤ (momentumNorm ((n.1 : ℝ), (n.2 : ℝ)))⁻¹ ^ k :=
    pow_nonneg (inv_nonneg.mpr (momentumNorm_nonneg _)) _
  rw [Real.norm_of_nonneg hnon, Function.comp_apply,
    Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]
  rw [inv_pow]
  exact inv_anti₀ (pow_pos hn0 k) (pow_le_pow_left₀ (norm_nonneg _) hle k)

/-- A summable inverse-power majorant for each nonzero mixed-shell image. -/
theorem referenceLattice_shellProduct_compact_image_majorant
    (χ : ReferenceLatticeProfile) (J : Finset ℤ) (k : ℕ)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ h j : ℤ, j - h ∈ J → ∀ chirality : Bool, ∀ u : ℝ × ℝ, u ≠ 0 →
      ‖shellInverseFourierInterpolation
        (fun q => referenceLatticeShellProfilePropagator χ h chirality q *
          referenceLatticeShellProfilePropagator χ j chirality q)
        (referenceLatticeMatrixApply (t • B) u)‖ ≤
      (C / ((2 : ℝ) ^ h * (t * a)) ^ k) * (momentumNorm u)⁻¹ ^ k := by
  obtain ⟨a, C, ha, hC, hdec⟩ := referenceLattice_shellProduct_compact_image_decay χ J k K hK hdet
  refine ⟨a, C, ha, hC, ?_⟩
  intro B hB t ht h j hj chirality u hu
  have hu' : 0 < momentumNorm u :=
    lt_of_lt_of_le (norm_pos_iff.mpr hu) (momentumProductNorm_le u)
  have hs : 0 < (2 : ℝ) ^ h * (t * a) := by positivity
  have hb := hdec B hB t ht h j hj chirality u
  have hd : 0 < ((2 : ℝ) ^ h * (t * a) * momentumNorm u) ^ k := pow_pos (mul_pos hs hu') k
  calc
    _ ≤ C / ((2 : ℝ) ^ h * (t * a) * momentumNorm u) ^ k :=
      (le_div_iff₀ hd).2 (by nlinarith [hb])
    _ = _ := by rw [mul_pow, inv_pow]; field_simp

/-- The nonzero mixed-shell images are absolutely summable, uniformly over
compact shape families and dyadic scales. -/
theorem referenceLattice_shellProduct_compact_image_sum_bound
    (χ : ReferenceLatticeProfile) (J : Finset ℤ) {k : ℕ} (hk : 2 < k)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ h j : ℤ, j - h ∈ J → ∀ chirality : Bool,
      let f : {n : ℤ × ℤ // n ≠ 0} → ℝ := fun n =>
        ‖shellInverseFourierInterpolation
          (fun q => referenceLatticeShellProfilePropagator χ h chirality q *
            referenceLatticeShellProfilePropagator χ j chirality q)
          (referenceLatticeMatrixApply (t • B) ((n.1.1 : ℝ), (n.1.2 : ℝ)))‖
      Summable f ∧ (∑' n, f n) ≤
        (C / ((2 : ℝ) ^ h * (t * a)) ^ k) *
        ∑' n : {n : ℤ × ℤ // n ≠ 0},
          (momentumNorm ((n.1.1 : ℝ), (n.1.2 : ℝ)))⁻¹ ^ k := by
  obtain ⟨a, C, ha, hC, hmajor⟩ :=
    referenceLattice_shellProduct_compact_image_majorant χ J k K hK hdet
  refine ⟨a, C, ha, hC, ?_⟩
  intro B hB t ht h j hj chirality
  let A : {n : ℤ × ℤ // n ≠ 0} → ℝ := fun n =>
    (momentumNorm ((n.1.1 : ℝ), (n.1.2 : ℝ)))⁻¹ ^ k
  let D : ℝ := C / ((2 : ℝ) ^ h * (t * a)) ^ k
  have hA : Summable A := (referenceLattice_momentumNorm_int_inv_pow_summable hk).subtype _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hb (n : {n : ℤ × ℤ // n ≠ 0}) :
      ‖shellInverseFourierInterpolation
        (fun q => referenceLatticeShellProfilePropagator χ h chirality q *
          referenceLatticeShellProfilePropagator χ j chirality q)
        (referenceLatticeMatrixApply (t • B) ((n.1.1 : ℝ), (n.1.2 : ℝ)))‖ ≤ D * A n := by
    have hn : ((n.1.1 : ℝ), (n.1.2 : ℝ)) ≠ 0 := by
      intro he
      apply n.2
      apply Prod.ext
      · have h1 : (n.1.1 : ℝ) = 0 := by simpa using congrArg Prod.fst he
        simpa using (Int.cast_eq_zero.mp h1)
      · have h2 : (n.1.2 : ℝ) = 0 := by simpa using congrArg Prod.snd he
        simpa using (Int.cast_eq_zero.mp h2)
    exact hmajor B hB t ht h j hj chirality _ hn
  have hm := hA.mul_left D
  have hf := hm.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  refine ⟨hf, ?_⟩
  calc
    _ ≤ ∑' n, D * A n := hf.tsum_le_tsum hb hm
    _ = _ := tsum_mul_left

end TiltedIsing.Impl.RG
