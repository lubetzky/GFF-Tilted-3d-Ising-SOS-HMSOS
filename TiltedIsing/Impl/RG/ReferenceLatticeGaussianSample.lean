-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeArbitraryTraceDilation
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardRiemannSum

/-! # Gaussian momentum samples on a general lattice -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG

/-- The source Gaussian Fourier potential sampled at periodic momenta. -/
@[expose] noncomputable def referenceLatticeGaussianSample
    (B : Matrix (Fin 2) (Fin 2) ℝ) (p : ℤ × ℤ) : ℂ :=
  Real.exp (-(momentumNorm (referenceLatticePeriodicMomentum B p)) ^ 2 / 4)

/-- Invertibility bounds integer labels by the corresponding periodic momentum. -/
theorem referenceLattice_periodicMomentum_label_bound
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℤ × ℤ,
      momentumNorm ((p.1 : ℝ), (p.2 : ℝ)) ≤
        C * momentumNorm (referenceLatticePeriodicMomentum B p) := by
  obtain ⟨E, hE, hupper⟩ := referenceLattice_compact_uniform_upper_bound
    ({B.transpose} : Set (Matrix (Fin 2) (Fin 2) ℝ)) isCompact_singleton
  refine ⟨(2 * Real.pi)⁻¹ * E, by positivity, ?_⟩
  intro p
  have hbound := hupper B.transpose (by simp) (referenceLatticePeriodicMomentum B p)
  have hcoord : ((p.1 : ℝ), (p.2 : ℝ)) = (2 * Real.pi)⁻¹ •
      referenceLatticeMatrixApply B.transpose (referenceLatticePeriodicMomentum B p) := by
    rw [referenceLatticePeriodicMomentum, referenceLatticeMatrixApply_smul,
      referenceLatticeMatrixApply_mul, referenceLattice_transpose_mul_inv_transpose B hB,
      referenceLatticeMatrixApply_one, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  rw [hcoord]
  change momentumNorm ((2 * Real.pi)⁻¹ * (referenceLatticeMatrixApply B.transpose
    (referenceLatticePeriodicMomentum B p)).1, (2 * Real.pi)⁻¹ *
    (referenceLatticeMatrixApply B.transpose (referenceLatticePeriodicMomentum B p)).2) ≤ _
  rw [momentumNorm_scale _ _ (inv_pos.mpr (by positivity))]
  nlinarith [mul_le_mul_of_nonneg_left hbound (show 0 ≤ (2 * Real.pi)⁻¹ by positivity)]

/-- The Gaussian Fourier sample is absolutely summable at each invertible lattice. -/
theorem referenceLatticeGaussianSample_summable
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) :
    Summable (fun p => ‖referenceLatticeGaussianSample B p‖) := by
  obtain ⟨C, hC, hbound⟩ := referenceLattice_periodicMomentum_label_bound B hB
  let a := (4 * C ^ 2)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have hs := summable_lattice_gaussian ha
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hs
  simp only [referenceLatticeGaussianSample, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have hp := hbound p
  have hp0 := momentumNorm_nonneg ((p.1 : ℝ), (p.2 : ℝ))
  have hq0 := momentumNorm_nonneg (referenceLatticePeriodicMomentum B p)
  have hp2 : momentumNorm ((p.1 : ℝ), (p.2 : ℝ)) ^ 2 =
      (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
    unfold momentumNorm
    exact Real.sq_sqrt (by positivity)
  have hsq : momentumNorm ((p.1 : ℝ), (p.2 : ℝ)) ^ 2 ≤
      C ^ 2 * momentumNorm (referenceLatticePeriodicMomentum B p) ^ 2 := by nlinarith
  rw [hp2] at hsq
  dsimp [a]
  have hc2 : 0 < 4 * C ^ 2 := by positivity
  have hd : ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) / (4 * C ^ 2) ≤
      momentumNorm (referenceLatticePeriodicMomentum B p) ^ 2 / 4 := by
    apply (div_le_iff₀ hc2).2
    nlinarith [hsq]
  simpa [div_eq_mul_inv, mul_comm] using neg_le_neg hd

/-- The second momentum moment of the Gaussian sample is finite on every
invertible lattice. This is the Fourier-side moment needed for a centered
quadratic potential bound. -/
theorem referenceLatticeGaussianSample_secondMoment_summable
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) :
    Summable (fun p : ℤ × ℤ =>
      momentumNorm (referenceLatticePeriodicMomentum B p) ^ 2 *
        Real.exp (-(momentumNorm (referenceLatticePeriodicMomentum B p)) ^ 2 / 4)) := by
  obtain ⟨C, hC, hbound⟩ := referenceLattice_periodicMomentum_label_bound B hB
  let a := (8 * C ^ 2)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have hs := (summable_lattice_gaussian ha).mul_left 8
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun p => ?_) hs
  let q := momentumNorm (referenceLatticePeriodicMomentum B p)
  have hq : 0 ≤ q := momentumNorm_nonneg _
  have hp := hbound p
  have hp0 := momentumNorm_nonneg ((p.1 : ℝ), (p.2 : ℝ))
  have hp2 : momentumNorm ((p.1 : ℝ), (p.2 : ℝ)) ^ 2 =
      (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
    unfold momentumNorm
    exact Real.sq_sqrt (by positivity)
  have hsq : (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ C ^ 2 * q ^ 2 := by
    rw [← hp2]
    dsimp [q] at *
    nlinarith
  have hd : ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) / (8 * C ^ 2) ≤ q ^ 2 / 8 := by
    apply (div_le_iff₀ (by positivity : 0 < 8 * C ^ 2)).2
    nlinarith
  have he : q ^ 2 ≤ 8 * Real.exp (q ^ 2 / 8) := by
    have hh := Real.add_one_le_exp (q ^ 2 / 8)
    nlinarith
  calc
    q ^ 2 * Real.exp (-q ^ 2 / 4) ≤
        (8 * Real.exp (q ^ 2 / 8)) * Real.exp (-q ^ 2 / 4) := by gcongr
    _ = 8 * Real.exp (-q ^ 2 / 8) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2 <;> ring
    _ ≤ 8 * Real.exp (-a * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      dsimp [a]
      rw [div_eq_mul_inv] at hd
      nlinarith

/-- The sampled Gaussian is normalized at zero momentum. -/
theorem referenceLatticeGaussianSample_zero (B : Matrix (Fin 2) (Fin 2) ℝ) :
    referenceLatticeGaussianSample B 0 = 1 := by
  simp [referenceLatticeGaussianSample, referenceLatticePeriodicMomentum,
    referenceLatticeMatrixApply, momentumNorm]

/-- The sampled function is the Fourier transform of the source Gaussian. -/
theorem referenceLatticeGaussianSample_eq_fourier
    (P : GMT20WardTorusParameters) (hP : P.adaptedPotential = gmt20GaussianPotential)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (p : ℤ × ℤ) :
    referenceLatticeGaussianSample B p =
      P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p) := by
  rw [P.adaptedPotentialFourier_of_gaussian hP]
  unfold referenceLatticeGaussianSample momentumNorm
  rw [Real.sq_sqrt (add_nonneg (sq_nonneg (referenceLatticePeriodicMomentum B p).1)
    (sq_nonneg (referenceLatticePeriodicMomentum B p).2))]

/-- The Gaussian zero-transfer limits are bounded with constants uniform in
unit-volume shapes and in all areas at least one. -/
theorem referenceLatticeGaussianZeroTransfer_area_uniform
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ S ∈ K, ∀ (hS : S.det ≠ 0)
      (V : ℝ), 1 ≤ V → ∀ (hB : (Real.sqrt V • S).det ≠ 0),
      ∃ b : Bool → ℕ → ℂ, (∀ ω r, Tendsto (fun N =>
        referenceLatticePolarizedZeroTransfer (referenceLatticeDatum χ (Real.sqrt V • S) hB N)
          (referenceLatticeGaussianSample (Real.sqrt V • S)) ω r) atTop (𝓝 (b ω r))) ∧
          ∀ ω r, ‖b ω r‖ ≤ C * c ^ r := by
  obtain ⟨C, c, hC, hc, h⟩ := referenceLatticePolarizedZeroTransfer_area_uniform
    χ K hK hdet hvol
  refine ⟨C, c, hC, hc, ?_⟩
  intro S hS hSdet V hV hB
  exact h S hS hSdet V hV hB _
    (referenceLatticeGaussianSample_summable _ hB) (referenceLatticeGaussianSample_zero _)

end TiltedIsing.Impl.RG
