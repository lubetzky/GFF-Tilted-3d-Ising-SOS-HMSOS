-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeCarrier
public import TiltedIsing.Impl.RG.ReferenceLatticeProfile
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# The finite reference model on a general period lattice

The reference model lives on the torus `ℝ² / Bℤ²` for an invertible real `2 × 2`
matrix `B`. Its antiperiodic modes `k ∈ ℤ²` carry the momenta `q_k = 2π B^{-T}(k + ½)`; the
symbol is the isotropic Dirac dispersion `D_ω` and the cutoff is the admissible radial profile `χ`
(`ReferenceLatticeProfile`) at scale `2^N`, as in the square model, whose profile is
`χ = honeycombShellCutoff`. The Fourier-generator normalization is the torus area `|det B|`.

This file mirrors `ReferenceDensityTorusSetup.lean` declaration by declaration; every object after
the propagator multiplier is the corresponding object of the generic carrier
(`ReferenceLatticeCarrier.lean`) at the datum `referenceLatticeDatum χ B hB N`. The square model is
the instance `B = L • 1` (`ReferenceLatticeSquareInstance.lean`).

Source: §5.4.1 [`sec:infrared-scales`] (GMT20's reference model on the dimer torus, adapted
radial cutoff).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann
open Classical
open scoped BigOperators

/-! ### Linear algebra on coordinate pairs -/

/-- The action of a real `2 × 2` matrix on a coordinate pair. -/
def referenceLatticeMatrixApply (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2)

theorem referenceLatticeMatrixApply_mul (M M' : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    referenceLatticeMatrixApply M (referenceLatticeMatrixApply M' v) =
      referenceLatticeMatrixApply (M * M') v := by
  simp only [referenceLatticeMatrixApply, Matrix.mul_apply, Fin.sum_univ_two]
  ext <;> dsimp only <;> ring

theorem referenceLatticeMatrixApply_one (v : ℝ × ℝ) :
    referenceLatticeMatrixApply 1 v = v := by
  simp [referenceLatticeMatrixApply]

theorem referenceLatticeMatrixApply_smul (M : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) (v : ℝ × ℝ) :
    referenceLatticeMatrixApply M (r • v) = r • referenceLatticeMatrixApply M v := by
  simp only [referenceLatticeMatrixApply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.smul_mk]
  ext <;> dsimp only <;> ring

theorem referenceLatticeMatrixApply_smul_matrix (M : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ)
    (v : ℝ × ℝ) :
    referenceLatticeMatrixApply (r • M) v = r • referenceLatticeMatrixApply M v := by
  simp only [referenceLatticeMatrixApply, Matrix.smul_apply, smul_eq_mul, Prod.smul_mk]
  ext <;> dsimp only <;> ring

/-- `B^T B^{-T} = 1` for an invertible `B`. -/
theorem referenceLattice_transpose_mul_inv_transpose (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) : B.transpose * (B⁻¹).transpose = 1 := by
  rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB),
    Matrix.transpose_one]

/-- The pairing of a dual-lattice image with a lattice image: `⟨B^{-T}v, Bm⟩ = ⟨v, m⟩`. -/
theorem referenceLatticeMatrixApply_dual_pairing (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (v m : ℝ × ℝ) :
    (referenceLatticeMatrixApply (B⁻¹).transpose v).1 * (referenceLatticeMatrixApply B m).1 +
        (referenceLatticeMatrixApply (B⁻¹).transpose v).2 *
          (referenceLatticeMatrixApply B m).2 =
      v.1 * m.1 + v.2 * m.2 := by
  have hI := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB)
  have h00 : (B⁻¹ * B) 0 0 = 1 := by rw [hI]; simp
  have h01 : (B⁻¹ * B) 0 1 = 0 := by rw [hI]; simp
  have h10 : (B⁻¹ * B) 1 0 = 0 := by rw [hI]; simp
  have h11 : (B⁻¹ * B) 1 1 = 1 := by rw [hI]; simp
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  simp only [referenceLatticeMatrixApply, Matrix.transpose_apply]
  linear_combination (v.1 * m.1) * h00 + (v.1 * m.2) * h01 + (v.2 * m.1) * h10 +
    (v.2 * m.2) * h11

/-- The sum of the absolute values of the entries of a `2 × 2` matrix. -/
noncomputable def referenceLatticeEntrySum (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  |M 0 0| + |M 0 1| + |M 1 0| + |M 1 1|

private theorem referenceLattice_abs_coord_le_norm (q : ℝ × ℝ) :
    |q.1| ≤ momentumNorm q ∧ |q.2| ≤ momentumNorm q := by
  have h1 : q.1 ^ 2 ≤ q.1 ^ 2 + q.2 ^ 2 := by nlinarith [sq_nonneg q.2]
  have h2 : q.2 ^ 2 ≤ q.1 ^ 2 + q.2 ^ 2 := by nlinarith [sq_nonneg q.1]
  constructor
  · rw [← Real.sqrt_sq_eq_abs q.1]
    exact Real.sqrt_le_sqrt h1
  · rw [← Real.sqrt_sq_eq_abs q.2]
    exact Real.sqrt_le_sqrt h2

/-- Each coordinate of a matrix image is bounded by the entry sum times the Euclidean norm. -/
theorem referenceLatticeMatrixApply_abs_le (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    |(referenceLatticeMatrixApply M v).1| ≤ referenceLatticeEntrySum M * momentumNorm v ∧
      |(referenceLatticeMatrixApply M v).2| ≤ referenceLatticeEntrySum M * momentumNorm v := by
  obtain ⟨h1, h2⟩ := referenceLattice_abs_coord_le_norm v
  have hn := momentumNorm_nonneg v
  have a00 := abs_nonneg (M 0 0)
  have a01 := abs_nonneg (M 0 1)
  have a10 := abs_nonneg (M 1 0)
  have a11 := abs_nonneg (M 1 1)
  have hv1 := abs_nonneg v.1
  have hv2 := abs_nonneg v.2
  simp only [referenceLatticeMatrixApply, referenceLatticeEntrySum]
  constructor
  · calc |M 0 0 * v.1 + M 0 1 * v.2| ≤ |M 0 0 * v.1| + |M 0 1 * v.2| := abs_add_le _ _
      _ = |M 0 0| * |v.1| + |M 0 1| * |v.2| := by rw [abs_mul, abs_mul]
      _ ≤ (|M 0 0| + |M 0 1| + |M 1 0| + |M 1 1|) * momentumNorm v := by nlinarith
  · calc |M 1 0 * v.1 + M 1 1 * v.2| ≤ |M 1 0 * v.1| + |M 1 1 * v.2| := abs_add_le _ _
      _ = |M 1 0| * |v.1| + |M 1 1| * |v.2| := by rw [abs_mul, abs_mul]
      _ ≤ (|M 0 0| + |M 0 1| + |M 1 0| + |M 1 1|) * momentumNorm v := by nlinarith

/-! ### Momenta, cutoff and retained modes -/

/-- The area `|det B|` of the position torus `ℝ² / Bℤ²`. -/
noncomputable def referenceLatticeVolume (B : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := |B.det|

theorem referenceLatticeVolume_pos (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) :
    0 < referenceLatticeVolume B := abs_pos.mpr hB

/-- The physical momentum `2π B^{-T}(k + ½)` of the antiperiodic mode `k` on `ℝ² / Bℤ²`. -/
noncomputable def referenceLatticeModeMomentum (B : Matrix (Fin 2) (Fin 2) ℝ) (k : ℤ × ℤ) :
    ℝ × ℝ :=
  (2 * Real.pi) • referenceLatticeMatrixApply (B⁻¹).transpose (referenceDensityModeCoordinate k)

/-- Recover the shifted integer coordinate from its momentum: `k + ½ = (2π)⁻¹ Bᵀ q_k`. -/
theorem referenceDensityModeCoordinate_eq_of_latticeMomentum (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (k : ℤ × ℤ) :
    referenceDensityModeCoordinate k = (2 * Real.pi)⁻¹ •
      referenceLatticeMatrixApply B.transpose (referenceLatticeModeMomentum B k) := by
  rw [referenceLatticeModeMomentum, referenceLatticeMatrixApply_smul,
    referenceLatticeMatrixApply_mul, referenceLattice_transpose_mul_inv_transpose B hB,
    referenceLatticeMatrixApply_one, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- The complex torus momentum of the antiperiodic mode `k`. -/
noncomputable def referenceLatticeTorusMomentum (B : Matrix (Fin 2) (Fin 2) ℝ) (k : ℤ × ℤ) :
    ℂ :=
  (((referenceLatticeModeMomentum B k).1 : ℝ) : ℂ) +
    Complex.I * (((referenceLatticeModeMomentum B k).2 : ℝ) : ℂ)

/-- The complex torus momentum is the complex coordinate of the physical momentum. -/
theorem referenceLatticeTorusMomentum_eq_physicalModeMomentum (B : Matrix (Fin 2) (Fin 2) ℝ)
    (k : ℤ × ℤ) :
    referenceLatticeTorusMomentum B k =
      ((referenceLatticeModeMomentum B k).1 : ℂ) +
        Complex.I * ((referenceLatticeModeMomentum B k).2 : ℂ) := rfl

/-- The radial cutoff multiplier `χ(2^{-N} q_k)` at mode `k`. -/
noncomputable def referenceLatticeCutoffMultiplier (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (N : ℕ)
    (k : ℤ × ℤ) : ℝ :=
  χ.chi
    ((referenceDensityPhysicalCutoffScale N)⁻¹ • referenceLatticeModeMomentum B k)

/-- The retained modes: the antiperiodic modes where the radial cutoff is nonzero. -/
def referenceLatticeRetainedModeSet (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (N : ℕ) : Set (ℤ × ℤ) :=
  {k | referenceLatticeCutoffMultiplier χ B N k ≠ 0}

/-- The cutoff is the radial profile on the physical momentum, at physical scale `2^N`. -/
theorem referenceLatticeCutoffMultiplier_eq_physical (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (N : ℕ)
    (k : ℤ × ℤ) :
    referenceLatticeCutoffMultiplier χ B N k =
      χ.chi
        ((referenceDensityPhysicalCutoffScale N)⁻¹ • referenceLatticeModeMomentum B k) := rfl

/-- A nonzero radial cutoff confines the momentum to the disc of radius `2 · 2^N`. -/
theorem referenceLatticeModeMomentum_norm_lt_of_cutoff_ne_zero
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (N : ℕ) (k : ℤ × ℤ)
    (hk : referenceLatticeCutoffMultiplier χ B N k ≠ 0) :
    momentumNorm (referenceLatticeModeMomentum B k) <
      2 * referenceDensityPhysicalCutoffScale N := by
  have hscale : 0 < referenceDensityPhysicalCutoffScale N := by
    dsimp [referenceDensityPhysicalCutoffScale, referenceDensityUVScale]
    positivity
  have hrad : momentumNorm
      ((referenceDensityPhysicalCutoffScale N)⁻¹ • referenceLatticeModeMomentum B k) < 2 := by
    by_contra h
    exact hk (χ.chi_zero _ (le_of_not_gt h))
  have hscaledNorm : momentumNorm
      ((referenceDensityPhysicalCutoffScale N)⁻¹ • referenceLatticeModeMomentum B k) =
        (referenceDensityPhysicalCutoffScale N)⁻¹ *
          momentumNorm (referenceLatticeModeMomentum B k) := by
    change momentumNorm
      ((referenceDensityPhysicalCutoffScale N)⁻¹ * (referenceLatticeModeMomentum B k).1,
        (referenceDensityPhysicalCutoffScale N)⁻¹ * (referenceLatticeModeMomentum B k).2) = _
    exact momentumNorm_scale (referenceLatticeModeMomentum B k)
      ((referenceDensityPhysicalCutoffScale N)⁻¹) (inv_pos.mpr hscale)
  rw [hscaledNorm] at hrad
  simpa [mul_comm] using (inv_mul_lt_iff₀ hscale).mp hrad

/-- A nonzero radial cutoff lies in a bounded momentum disc; since `B` is invertible, only
finitely many antiperiodic modes are retained. -/
theorem referenceLatticeRetainedModeSet_finite (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (N : ℕ) : (referenceLatticeRetainedModeSet χ B N).Finite := by
  set E := referenceLatticeEntrySum B.transpose with hE
  set s := referenceDensityPhysicalCutoffScale N with hs
  let R : ℝ := (2 * Real.pi)⁻¹ * (E * (2 * s)) + 1
  let C : ℤ := Int.ceil R
  apply ((Set.finite_Icc (-C) C).prod (Set.finite_Icc (-C) C)).subset
  intro k hk
  have hE0 : 0 ≤ E := by
    rw [hE, referenceLatticeEntrySum]
    positivity
  have hp := referenceLatticeModeMomentum_norm_lt_of_cutoff_ne_zero χ B N k hk
  have hc := referenceDensityModeCoordinate_eq_of_latticeMomentum B hB k
  obtain ⟨hb1, hb2⟩ := referenceLatticeMatrixApply_abs_le B.transpose
    (referenceLatticeModeMomentum B k)
  have hpi : 0 < (2 * Real.pi)⁻¹ := by positivity
  have hEp : E * momentumNorm (referenceLatticeModeMomentum B k) ≤ E * (2 * s) :=
    mul_le_mul_of_nonneg_left hp.le hE0
  have hceil : R ≤ (C : ℝ) := Int.le_ceil R
  have hcoord (t : ℝ) (ht : |t| ≤ E * momentumNorm (referenceLatticeModeMomentum B k))
      (z : ℤ) (hz : (z : ℝ) + 1 / 2 = (2 * Real.pi)⁻¹ * t) : -C ≤ z ∧ z ≤ C := by
    have habs : |(z : ℝ)| ≤ (C : ℝ) := by
      have hz' : (z : ℝ) = (2 * Real.pi)⁻¹ * t - 1 / 2 := by linarith
      rw [hz']
      calc |(2 * Real.pi)⁻¹ * t - 1 / 2| ≤ |(2 * Real.pi)⁻¹ * t| + |(1 / 2 : ℝ)| := abs_sub _ _
        _ = (2 * Real.pi)⁻¹ * |t| + 1 / 2 := by
          rw [abs_mul, abs_of_pos hpi]; norm_num
        _ ≤ R := by
          have := mul_le_mul_of_nonneg_left (ht.trans hEp) hpi.le
          dsimp only [R]
          linarith
        _ ≤ C := hceil
    constructor
    · exact_mod_cast (abs_le.mp habs).1
    · exact_mod_cast (abs_le.mp habs).2
  have hc1 := congrArg Prod.fst hc
  have hc2 := congrArg Prod.snd hc
  simp only [referenceDensityModeCoordinate, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hc1 hc2
  rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
  exact ⟨hcoord _ hb1 k.1 hc1, hcoord _ hb2 k.2 hc2⟩

/-- The finite type of retained antiperiodic modes on `ℝ² / Bℤ²` at cutoff `N`. -/
def ReferenceLatticeRetainedMode (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) :=
  {k : ℤ × ℤ // k ∈ referenceLatticeRetainedModeSet χ B N}

noncomputable instance referenceLatticeRetainedModeFinite (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) : Finite (ReferenceLatticeRetainedMode χ B hB N) :=
  (referenceLatticeRetainedModeSet_finite χ B hB N).to_subtype

noncomputable instance referenceLatticeRetainedModeFintype (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) : Fintype (ReferenceLatticeRetainedMode χ B hB N) :=
  Fintype.ofFinite _

/-- The ultraviolet-regularized chiral propagator multiplier `χ(2^{-N}q_k)/D_ω(q_k)`. -/
noncomputable def referenceLatticePropagatorMultiplier (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (k : ReferenceLatticeRetainedMode χ B hB N) : ℂ :=
  (referenceLatticeCutoffMultiplier χ B N k.1 : ℂ) /
    referenceDensityDiracDispersion ω (referenceLatticeTorusMomentum B k.1)

private theorem referenceLatticeHalfShift_ne_zero (m : ℤ) : (m : ℝ) + 1 / 2 ≠ 0 := by
  intro hm
  have hmul : 2 * (m : ℝ) + 1 = 0 := by linarith
  have hz : 2 * m + 1 = 0 := by exact_mod_cast hmul
  omega

/-- Every antiperiodic momentum is nonzero on an invertible lattice. -/
theorem referenceLatticeTorusMomentum_ne_zero (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (k : ℤ × ℤ) : referenceLatticeTorusMomentum B k ≠ 0 := by
  intro hp
  have h1 : (referenceLatticeModeMomentum B k).1 = 0 := by
    simpa [referenceLatticeTorusMomentum] using congrArg Complex.re hp
  have h2 : (referenceLatticeModeMomentum B k).2 = 0 := by
    simpa [referenceLatticeTorusMomentum] using congrArg Complex.im hp
  have hzero : referenceLatticeModeMomentum B k = 0 := Prod.ext h1 h2
  have hc := referenceDensityModeCoordinate_eq_of_latticeMomentum B hB k
  rw [hzero] at hc
  have hc1 := congrArg Prod.fst hc
  simp [referenceDensityModeCoordinate, referenceLatticeMatrixApply] at hc1
  exact referenceLatticeHalfShift_ne_zero k.1 (by linarith)

/-- The chiral Dirac multiplier has no zero on the antiperiodic momenta of `ℝ² / Bℤ²`. -/
theorem referenceLatticeDiracDispersion_ne_zero (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (ω : Bool) (k : ℤ × ℤ) :
    referenceDensityDiracDispersion ω (referenceLatticeTorusMomentum B k) ≠ 0 := by
  intro hD
  have hRe : (referenceLatticeTorusMomentum B k).re = 0 := by
    have h := congrArg Complex.im hD
    cases ω <;> simpa [referenceDensityDiracDispersion] using h
  have hIm : (referenceLatticeTorusMomentum B k).im = 0 := by
    have h := congrArg Complex.re hD
    cases ω <;> simpa [referenceDensityDiracDispersion] using h
  exact referenceLatticeTorusMomentum_ne_zero B hB k (Complex.ext hRe hIm)

/-- The finite-cutoff covariance multiplier is nonzero on the retained modes. -/
theorem referenceLatticePropagatorMultiplier_ne_zero (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (k : ReferenceLatticeRetainedMode χ B hB N) :
    referenceLatticePropagatorMultiplier χ B hB N ω k ≠ 0 :=
  div_ne_zero (Complex.ofReal_ne_zero.mpr k.2) (referenceLatticeDiracDispersion_ne_zero B hB ω k.1)

/-! ### Positions on `ℝ² / Bℤ²` -/

/-- The momentum `2π B^{-T} p` of a periodic difference frequency `p ∈ ℤ²`. -/
noncomputable def referenceLatticePeriodicMomentum (B : Matrix (Fin 2) (Fin 2) ℝ) (p : ℤ × ℤ) :
    ℝ × ℝ :=
  (2 * Real.pi) • referenceLatticeMatrixApply (B⁻¹).transpose ((p.1 : ℝ), (p.2 : ℝ))

/-- The phase `e^{-i⟨2πB^{-T}p, x⟩}` of the product of a mode and a conjugate mode. -/
noncomputable def referenceLatticeDifferencePhase (B : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ)
    (p : ℤ × ℤ) : ℂ :=
  Complex.exp (-Complex.I *
    ((((referenceLatticePeriodicMomentum B p).1 * x.1 : ℝ) : ℂ) +
      (((referenceLatticePeriodicMomentum B p).2 * x.2 : ℝ) : ℂ)))

/-- The difference phase is periodic under the period lattice `Bℤ²`: the density field lives on
the position torus `ℝ² / Bℤ²`. -/
theorem referenceLatticeDifferencePhase_add_period (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (x : ℝ × ℝ) (m p : ℤ × ℤ) :
    referenceLatticeDifferencePhase B (x + referenceLatticeMatrixApply B ((m.1 : ℝ), (m.2 : ℝ))) p =
      referenceLatticeDifferencePhase B x p := by
  have hpair := referenceLatticeMatrixApply_dual_pairing B hB ((p.1 : ℝ), (p.2 : ℝ))
    ((m.1 : ℝ), (m.2 : ℝ))
  set q := referenceLatticeMatrixApply (B⁻¹).transpose ((p.1 : ℝ), (p.2 : ℝ))
  set y := referenceLatticeMatrixApply B ((m.1 : ℝ), (m.2 : ℝ))
  have hsplit : ((2 * Real.pi) • q).1 * (x + y).1 + ((2 * Real.pi) • q).2 * (x + y).2 =
      (((2 * Real.pi) • q).1 * x.1 + ((2 * Real.pi) • q).2 * x.2) +
        ((p.1 * m.1 + p.2 * m.2 : ℤ) : ℝ) * (2 * Real.pi) := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.snd_add]
    push_cast
    dsimp only at hpair
    linear_combination (2 * Real.pi) * hpair
  unfold referenceLatticeDifferencePhase referenceLatticePeriodicMomentum
  rw [← Complex.ofReal_add, hsplit, ← Complex.ofReal_add]
  have hexp : Complex.exp (-Complex.I *
      ((((((2 * Real.pi) • q).1 * x.1 + ((2 * Real.pi) • q).2 * x.2) +
        ((p.1 * m.1 + p.2 * m.2 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ))) =
      Complex.exp (-Complex.I * ((((2 * Real.pi) • q).1 * x.1 +
        ((2 * Real.pi) • q).2 * x.2 : ℝ) : ℂ)) *
        (Complex.exp (((-(p.1 * m.1 + p.2 * m.2) : ℤ) : ℂ) *
          (2 * (Real.pi : ℂ) * Complex.I))) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ### The finite carrier on `ℝ² / Bℤ²`

* `referenceLatticeRetainedModeSet_finite (χ) (B) (hB: B.det ≠ 0) (N): (retained modes).Finite`.
 Quantifiers `∀ χ admissible, ∀ B invertible, ∀ N`. Proof: a nonzero cutoff gives
 `|q_k| < 2·2^N` (`χ = 0` outside the radius-two ball, §5.4.1 [`sec:infrared-scales`]), and `k + ½ = (2π)⁻¹Bᵀq_k` bounds
 `k` by the entry sum of `Bᵀ`.
* `referenceLatticePropagatorMultiplier_ne_zero (χ) (B) (hB) (N) (ω) (k)`: the antiperiodic momenta
 `2πB^{-T}(k+½)` are nonzero (`B^{-T}` injective, `k₁ + ½ ≠ 0`), so `D_ω(q_k) ≠ 0`.
* `referenceLatticeDifferencePhase_add_period (B) (hB) (x) (m) (p)`: phases are `Bℤ²`-periodic,
 i.e. positions live on `ℝ² / Bℤ²`.
* `referenceLatticeTorusChiralPartition_eq_det (χ) (B) (hB) (N) (ω) (aHat)`:
 `∫ P_N e^{∫Aρ} = det(1 - G_N A)` with `G_N = |det B| χ/D_ω` and `A` normalized by `|det B|⁻²`;
 no premise on `aHat`.
* Parameters: the admissible radial profile `χ : ReferenceLatticeProfile` (the
 square model is `χ = referenceLatticeHoneycombProfile`). The only premise is `hB: B.det ≠ 0`
 ("an invertible real 2×2 matrix B").
-/

/-! ### The carrier datum and the mirrored finite model -/

/-- The carrier datum of the reference model on `ℝ² / Bℤ²` at cutoff `N`. -/
noncomputable def referenceLatticeDatum (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0)
    (N : ℕ) : ReferenceLatticeCarrierDatum where
  modes := referenceLatticeRetainedModeSet χ B N
  modes_finite := referenceLatticeRetainedModeSet_finite χ B hB N
  volume := (referenceLatticeVolume B : ℂ)
  densityNorm := ((referenceLatticeVolume B : ℂ) ^ 2)⁻¹
  multiplier := referenceLatticePropagatorMultiplier χ B hB N
  phase := referenceLatticeDifferencePhase B
  volume_ne_zero := Complex.ofReal_ne_zero.mpr (referenceLatticeVolume_pos B hB).ne'
  multiplier_ne_zero := referenceLatticePropagatorMultiplier_ne_zero χ B hB N
  densityNorm_eq := rfl

/-- The finite Grassmann algebra of the retained Fourier modes. -/
abbrev referenceLatticeGrassmannAlgebra (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0)
    (N : ℕ) :=
  Algebra (Fintype.card (ReferenceLatticeRetainedMode χ B hB N))

/-- An enumeration of the retained Fourier modes. -/
noncomputable def referenceLatticeModeEnumeration (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) :
    Fin (Fintype.card (ReferenceLatticeRetainedMode χ B hB N)) ≃
      ReferenceLatticeRetainedMode χ B hB N :=
  referenceLatticeCarrierEnumeration (referenceLatticeDatum χ B hB N)

/-- A finite Fourier multiplier matrix from its entries in the retained-mode basis. -/
noncomputable def referenceLatticeFourierMatrix {χ : ReferenceLatticeProfile}
    {B : Matrix (Fin 2) (Fin 2) ℝ} {hB : B.det ≠ 0}
    {N : ℕ}
    (a : ReferenceLatticeRetainedMode χ B hB N → ReferenceLatticeRetainedMode χ B hB N → ℂ) :
    Matrix (Fin (Fintype.card (ReferenceLatticeRetainedMode χ B hB N)))
      (Fin (Fintype.card (ReferenceLatticeRetainedMode χ B hB N))) ℂ :=
  referenceLatticeCarrierFourierMatrix (D := referenceLatticeDatum χ B hB N) a

/-- The finite cutoff covariance of the Fourier generators, `|det B| χ/D_ω`. -/
noncomputable def referenceLatticeTorusCovarianceMatrix (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) :
    Matrix (Fin (Fintype.card (ReferenceLatticeRetainedMode χ B hB N)))
      (Fin (Fintype.card (ReferenceLatticeRetainedMode χ B hB N))) ℂ :=
  referenceLatticeCarrierCovarianceMatrix (referenceLatticeDatum χ B hB N) ω

/-- The same covariance in the orthonormal mode basis. -/
noncomputable def referenceLatticeOrthonormalTorusCovarianceMatrix
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (ω : Bool) :
    Matrix (Fin (Fintype.card (ReferenceLatticeRetainedMode χ B hB N)))
      (Fin (Fintype.card (ReferenceLatticeRetainedMode χ B hB N))) ℂ :=
  referenceLatticeCarrierOrthonormalCovarianceMatrix (referenceLatticeDatum χ B hB N) ω

/-- The Fourier-generator covariance is `|det B|` times the orthonormal-mode multiplier. -/
theorem referenceLatticeTorusCovarianceMatrix_eq_scaled_orthonormal
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (ω : Bool) :
    referenceLatticeTorusCovarianceMatrix χ B hB N ω =
      (referenceLatticeVolume B : ℂ) •
        referenceLatticeOrthonormalTorusCovarianceMatrix χ B hB N ω :=
  referenceLatticeCarrierCovarianceMatrix_eq_scaled_orthonormal _ ω

/-- The finite Fourier matrix of multiplication by `A`, with normalization `|det B|⁻²`. -/
noncomputable def referenceLatticeTorusMultiplicationMatrix (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (aHat : (ℤ × ℤ) → ℂ) :
    Matrix (Fin (Fintype.card (ReferenceLatticeRetainedMode χ B hB N)))
      (Fin (Fintype.card (ReferenceLatticeRetainedMode χ B hB N))) ℂ :=
  referenceLatticeCarrierMultiplicationMatrix (referenceLatticeDatum χ B hB N) aHat

/-- The inverse free kernel has nonzero determinant. -/
theorem referenceLatticeTorusKernelDet_ne_zero (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (N : ℕ) (ω : Bool) : (referenceLatticeTorusCovarianceMatrix χ B hB N ω)⁻¹.det ≠ 0 :=
  referenceLatticeCarrierKernelDet_ne_zero _ ω

/-- The normalized chiral determinant functional on `ℝ² / Bℤ²`. -/
noncomputable def referenceLatticeTorusChiralPartition (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (aHat : (ℤ × ℤ) → ℂ) : ℂ :=
  referenceLatticeCarrierChiralPartition (referenceLatticeDatum χ B hB N) ω aHat

/-- `∫ P_N e^{∫ Aρ} = det(1 - G_N A)` on `ℝ² / Bℤ²`. -/
theorem referenceLatticeTorusChiralPartition_eq_det (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (aHat : (ℤ × ℤ) → ℂ) :
    referenceLatticeTorusChiralPartition χ B hB N ω aHat =
      Matrix.det (1 - referenceLatticeTorusCovarianceMatrix χ B hB N ω *
        referenceLatticeTorusMultiplicationMatrix χ B hB N aHat) :=
  referenceLatticeCarrierChiralPartition_eq_det _ ω aHat

/-- A retained-mode index carrying its chirality. -/
abbrev ReferenceLatticeTorusFieldMode (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) :=
  Bool × ReferenceLatticeRetainedMode χ B hB N

/-- The canonical finite coordinate map for both chiralities of all retained modes. -/
noncomputable def referenceLatticeTorusFieldModeEquiv (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) :
    ReferenceLatticeTorusFieldMode χ B hB N ≃
      Fin (Fintype.card (ReferenceLatticeTorusFieldMode χ B hB N)) :=
  referenceLatticeCarrierFieldModeEquiv (referenceLatticeDatum χ B hB N)

/-- Decode a finite Grassmann coordinate as its chirality and retained momentum. -/
noncomputable def referenceLatticeTorusDecode (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (N : ℕ) (i : Fin (Fintype.card (ReferenceLatticeTorusFieldMode χ B hB N))) :
    ReferenceLatticeTorusFieldMode χ B hB N :=
  referenceLatticeCarrierDecode (referenceLatticeDatum χ B hB N) i

/-- The Fourier coefficient of a density insertion, with normalization `|det B|⁻²`. -/
noncomputable def referenceLatticeTorusDensityMatrix (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (p : ℤ × ℤ) :
    Matrix (Fin (Fintype.card (ReferenceLatticeTorusFieldMode χ B hB N)))
      (Fin (Fintype.card (ReferenceLatticeTorusFieldMode χ B hB N))) ℂ :=
  referenceLatticeCarrierDensityMatrix (referenceLatticeDatum χ B hB N) ω p

/-- The finite Grassmann density Fourier mode `ρ_ω(p)`. -/
noncomputable def referenceLatticeTorusDensityFourier (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (p : ℤ × ℤ) :
    Algebra (Fintype.card (ReferenceLatticeTorusFieldMode χ B hB N)) :=
  referenceLatticeCarrierDensityFourier (referenceLatticeDatum χ B hB N) ω p

/-- The finite-cutoff density field `ρ_ω(x)` on `ℝ² / Bℤ²`. -/
noncomputable def referenceLatticeTorusDensity (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (N : ℕ) (ω : Bool) (x : ℝ × ℝ) :
    Algebra (Fintype.card (ReferenceLatticeTorusFieldMode χ B hB N)) :=
  referenceLatticeCarrierDensity (referenceLatticeDatum χ B hB N) ω x

/-- The source insertion `Σ_ω ∫ J_ω ρ_ω`. -/
noncomputable def referenceLatticeTorusSourceInsertion (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (J : ReferenceDensityTorusSource) :
    Algebra (Fintype.card (ReferenceLatticeTorusFieldMode χ B hB N)) :=
  referenceLatticeCarrierSourceInsertion (referenceLatticeDatum χ B hB N) J

/-- The periodic frequencies that occur as differences of retained modes. -/
noncomputable def referenceLatticeTorusDifferenceSet (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) : Finset (ℤ × ℤ) :=
  referenceLatticeCarrierDifferenceSet (referenceLatticeDatum χ B hB N)

/-- The finite-cutoff density–density interaction `g |det B| Σ_p v̂(p) ρ_+(p) ρ_-(-p)`. -/
noncomputable def referenceLatticeTorusInteraction (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (g : ℂ) (vHat : (ℤ × ℤ) → ℂ) :
    Algebra (Fintype.card (ReferenceLatticeTorusFieldMode χ B hB N)) :=
  referenceLatticeCarrierInteraction (referenceLatticeDatum χ B hB N) g vHat

/-- The finite Grassmann interaction and source combined. -/
noncomputable def referenceLatticeTorusInsertion (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (g : ℂ) (vHat : (ℤ × ℤ) → ℂ) (J : ReferenceDensityTorusSource) :
    Algebra (Fintype.card (ReferenceLatticeTorusFieldMode χ B hB N)) :=
  referenceLatticeCarrierInsertion (referenceLatticeDatum χ B hB N) g vHat J

/-- The finite source insertion is an even, scalar-free Grassmann element. -/
theorem referenceLatticeTorusSourceInsertion_even_zeroScalar (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (J : ReferenceDensityTorusSource) :
    GrassmannEven (referenceLatticeTorusSourceInsertion χ B hB N J) ∧
      grassmannScalarPart _ (referenceLatticeTorusSourceInsertion χ B hB N J) = 0 :=
  referenceLatticeCarrierSourceInsertion_even_zeroScalar _ J

/-- The density–density interaction is an even, scalar-free Grassmann element. -/
theorem referenceLatticeTorusInteraction_even_zeroScalar (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (g : ℂ) (vHat : (ℤ × ℤ) → ℂ) :
    GrassmannEven (referenceLatticeTorusInteraction χ B hB N g vHat) ∧
      grassmannScalarPart _ (referenceLatticeTorusInteraction χ B hB N g vHat) = 0 :=
  referenceLatticeCarrierInteraction_even_zeroScalar _ g vHat

/-- The complete finite insertion is an even, scalar-free Grassmann element. -/
theorem referenceLatticeTorusInsertion_even_zeroScalar (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (g : ℂ) (vHat : (ℤ × ℤ) → ℂ) (J : ReferenceDensityTorusSource) :
    GrassmannEven (referenceLatticeTorusInsertion χ B hB N g vHat J) ∧
      grassmannScalarPart _ (referenceLatticeTorusInsertion χ B hB N g vHat J) = 0 :=
  referenceLatticeCarrierInsertion_even_zeroScalar _ g vHat J

/-- Fourier-generator covariance on the complete two-chirality retained-mode space. -/
noncomputable def referenceLatticeTorusFullCovariance (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) :
    Matrix (Fin (Fintype.card (ReferenceLatticeTorusFieldMode χ B hB N)))
      (Fin (Fintype.card (ReferenceLatticeTorusFieldMode χ B hB N))) ℂ :=
  referenceLatticeCarrierFullCovariance (referenceLatticeDatum χ B hB N)

/-- The full finite cutoff kernel. -/
noncomputable def referenceLatticeTorusFullKernel (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) :
    Matrix (Fin (Fintype.card (ReferenceLatticeTorusFieldMode χ B hB N)))
      (Fin (Fintype.card (ReferenceLatticeTorusFieldMode χ B hB N))) ℂ :=
  referenceLatticeCarrierFullKernel (referenceLatticeDatum χ B hB N)

/-- The full finite kernel is invertible. -/
theorem referenceLatticeTorusFullKernelDet_ne_zero (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) : (referenceLatticeTorusFullKernel χ B hB N).det ≠ 0 :=
  referenceLatticeCarrierFullKernelDet_ne_zero _

/-- The covariance read by Wick contraction is the full Fourier-generator covariance. -/
theorem referenceLatticeTorusFullKernel_inv_transpose (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) :
    ((referenceLatticeTorusFullKernel χ B hB N)⁻¹).transpose =
      referenceLatticeTorusFullCovariance χ B hB N :=
  referenceLatticeCarrierFullKernel_inv_transpose _

/-- The finite-cutoff partition functional `Z_{B,N}(J; g)` on `ℝ² / Bℤ²`. -/
noncomputable def referenceLatticeTorusPartition (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (N : ℕ) (g : ℂ) (vHat : (ℤ × ℤ) → ℂ) (J : ReferenceDensityTorusSource) : ℂ :=
  referenceLatticeCarrierPartition (referenceLatticeDatum χ B hB N) g vHat J

end TiltedIsing.Impl.RG
