-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Grassmann.ExpAdd
public import TiltedIsing.Impl.RG.InfraredShellInstanceCutoff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Finite adapted-torus reference density setup

The finite cutoff data use the antiperiodic momentum lattice and radial ultraviolet cutoff of
the torus route, adapted to coordinates in
the proof of Lemma 5.55 [`lem:reference-density-gaussian`]. The finite Grassmann determinant identity is the
finite-matrix form of the Gaussian Grassmann identity used in the Hubbard–Stratonovich
identity.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann
open Classical
open scoped BigOperators

/-- The dimensionless antiperiodic square-lattice coordinate of a mode. -/
noncomputable def referenceDensityModeCoordinate (k : ℤ × ℤ) : ℝ × ℝ :=
  ((k.1 : ℝ) + 1 / 2, (k.2 : ℝ) + 1 / 2)

/-- The physical momentum carried by an antiperiodic mode on a torus of side `L`.
This is the common momentum map used by the finite-mode carrier and the source-scale shells. -/
noncomputable def referenceDensityPhysicalModeMomentum (L : ℝ) (k : ℤ × ℤ) : ℝ × ℝ :=
  (2 * Real.pi / L) • referenceDensityModeCoordinate k

/-- Recover the shifted integer coordinate from its physical momentum. -/
theorem referenceDensityModeCoordinate_eq_of_physicalMomentum (L : ℝ) (hL : L ≠ 0)
    (k : ℤ × ℤ) :
    referenceDensityModeCoordinate k = (L / (2 * Real.pi)) •
      referenceDensityPhysicalModeMomentum L k := by
  unfold referenceDensityPhysicalModeMomentum
  ext <;> dsimp [referenceDensityModeCoordinate] <;> field_simp [hL]

/-- The finite-volume momentum corresponding to the antiperiodic mode `k` (Step 1). -/
noncomputable def referenceDensityTorusMomentum (L : ℝ) (k : ℤ × ℤ) : ℂ :=
  (((referenceDensityPhysicalModeMomentum L k).1 : ℝ) : ℂ) +
    Complex.I * (((referenceDensityPhysicalModeMomentum L k).2 : ℝ) : ℂ)

/-- The complex torus momentum is the complex coordinate of the common physical carrier map. -/
theorem referenceDensityTorusMomentum_eq_physicalModeMomentum (L : ℝ) (k : ℤ × ℤ) :
    referenceDensityTorusMomentum L k =
      ((referenceDensityPhysicalModeMomentum L k).1 : ℂ) +
        Complex.I * ((referenceDensityPhysicalModeMomentum L k).2 : ℂ) := rfl

/-- Adapted chiral Dirac dispersion `D_ω(p)=-i p₁+ω p₂` in the square coordinates. -/
def referenceDensityDiracDispersion (ω : Bool) (p : ℂ) : ℂ :=
  -Complex.I * (p.re : ℂ) +
    (((if ω then p.im else -p.im) : ℝ) : ℂ)

/-- The ultraviolet scale at cutoff index `N`. -/
noncomputable def referenceDensityUVScale (N : ℕ) : ℝ := (2 : ℝ) ^ N

/-- The ultraviolet scale in the physical momentum units used by the shell decomposition. -/
noncomputable def referenceDensityPhysicalCutoffScale (N : ℕ) : ℝ :=
  referenceDensityUVScale N

/-- The actual smooth radial cutoff multiplier at mode `k`. -/
noncomputable def referenceDensityCutoffMultiplier (L : ℝ) (N : ℕ) (k : ℤ × ℤ) : ℝ :=
  honeycombShellCutoff
    ((referenceDensityPhysicalCutoffScale N)⁻¹ • referenceDensityPhysicalModeMomentum L k)

/-- The source's retained modes: precisely the antiperiodic modes where the radial cutoff is
nonzero. -/
def referenceDensityRetainedModeSet (L : ℝ) (N : ℕ) : Set (ℤ × ℤ) :=
  {k | referenceDensityCutoffMultiplier L N k ≠ 0}

/-- The finite-mode setup's cutoff is exactly the radial profile on the common physical
momentum carrier, with the cutoff scale converted from shifted-integer to torus momentum units.
This records the change of variables between D1's carrier and the source-scale shell carrier. -/
theorem referenceDensityCutoffMultiplier_eq_physical (L : ℝ) (N : ℕ) (k : ℤ × ℤ) :
    referenceDensityCutoffMultiplier L N k =
      honeycombShellCutoff
        ((referenceDensityPhysicalCutoffScale N)⁻¹ •
          referenceDensityPhysicalModeMomentum L k) := by
  rfl
  

private theorem referenceDensity_abs_coord_le_norm (q : ℝ × ℝ) :
    |q.1| ≤ momentumNorm q ∧ |q.2| ≤ momentumNorm q := by
  have h1 : q.1 ^ 2 ≤ q.1 ^ 2 + q.2 ^ 2 := by nlinarith [sq_nonneg q.2]
  have h2 : q.2 ^ 2 ≤ q.1 ^ 2 + q.2 ^ 2 := by nlinarith [sq_nonneg q.1]
  have hnorm : 0 ≤ q.1 ^ 2 + q.2 ^ 2 := by positivity
  constructor
  · rw [← Real.sqrt_sq_eq_abs q.1]
    exact Real.sqrt_le_sqrt h1
  · rw [← Real.sqrt_sq_eq_abs q.2]
    exact Real.sqrt_le_sqrt h2

/-- A nonzero radial cutoff lies in a bounded momentum disk; hence only finitely many
antiperiodic lattice modes are retained. -/
theorem referenceDensityRetainedModeSet_finite (L : ℝ) (hL : 0 < L) (N : ℕ) :
    (referenceDensityRetainedModeSet L N).Finite := by
  let radius : ℝ := (L / (2 * Real.pi)) * (2 * referenceDensityPhysicalCutoffScale N) + 1
  let B : ℤ := Int.ceil radius
  let box : Set (ℤ × ℤ) := Set.Icc (-B) B ×ˢ Set.Icc (-B) B
  have hbox : box.Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  apply hbox.subset
  intro k hk
  have hcut : honeycombShellCutoff
      ((referenceDensityPhysicalCutoffScale N)⁻¹ • referenceDensityPhysicalModeMomentum L k) ≠ 0 := by
    simpa [referenceDensityRetainedModeSet, referenceDensityCutoffMultiplier] using hk
  have hrad : momentumNorm
      ((referenceDensityPhysicalCutoffScale N)⁻¹ • referenceDensityPhysicalModeMomentum L k) < 2 := by
    by_contra h
    have h' : 2 ≤ momentumNorm
        ((referenceDensityPhysicalCutoffScale N)⁻¹ • referenceDensityPhysicalModeMomentum L k) := le_of_not_gt h
    apply hcut
    exact honeycombShellCutoff_zero _ h'
  have hscale : 0 < referenceDensityPhysicalCutoffScale N := by
    dsimp [referenceDensityPhysicalCutoffScale, referenceDensityUVScale]
    positivity
  have hscaledNorm : momentumNorm
      ((referenceDensityPhysicalCutoffScale N)⁻¹ • referenceDensityPhysicalModeMomentum L k) =
        (referenceDensityPhysicalCutoffScale N)⁻¹ *
          momentumNorm (referenceDensityPhysicalModeMomentum L k) := by
    change momentumNorm
      ((referenceDensityPhysicalCutoffScale N)⁻¹ * (referenceDensityPhysicalModeMomentum L k).1,
        (referenceDensityPhysicalCutoffScale N)⁻¹ * (referenceDensityPhysicalModeMomentum L k).2) = _
    exact momentumNorm_scale (referenceDensityPhysicalModeMomentum L k)
      ((referenceDensityPhysicalCutoffScale N)⁻¹) (inv_pos.mpr hscale)
  rw [hscaledNorm] at hrad
  have hphys : momentumNorm (referenceDensityPhysicalModeMomentum L k) <
      2 * referenceDensityPhysicalCutoffScale N := by
    simpa [mul_comm] using (inv_mul_lt_iff₀ hscale).mp hrad
  have hcoordEq := referenceDensityModeCoordinate_eq_of_physicalMomentum L (ne_of_gt hL) k
  have hcoordNorm : momentumNorm (referenceDensityModeCoordinate k) <
      (L / (2 * Real.pi)) * (2 * referenceDensityPhysicalCutoffScale N) := by
    rw [hcoordEq]
    change momentumNorm
      ((L / (2 * Real.pi)) * (referenceDensityPhysicalModeMomentum L k).1,
        (L / (2 * Real.pi)) * (referenceDensityPhysicalModeMomentum L k).2) < _
    rw [momentumNorm_scale _ _ (div_pos hL (by positivity))]
    exact mul_lt_mul_of_pos_left hphys (div_pos hL (by positivity))
  have hcoord := referenceDensity_abs_coord_le_norm (referenceDensityModeCoordinate k)
  have hk1 : |(k.1 : ℝ)| ≤ (B : ℝ) := by
    have hq : (k.1 : ℝ) = (referenceDensityModeCoordinate k).1 - 1 / 2 := by
      simp [referenceDensityModeCoordinate]
    rw [hq]
    calc
      |(referenceDensityModeCoordinate k).1 - 1 / 2|
          ≤ |(referenceDensityModeCoordinate k).1| + |(1 / 2 : ℝ)| := abs_sub _ _
      _ ≤ momentumNorm (referenceDensityModeCoordinate k) + 1 / 2 := by
        exact add_le_add hcoord.1 (by norm_num)
      _ ≤ (B : ℝ) := by
        have hceil : radius ≤ (B : ℝ) := by
          dsimp [B]
          exact Int.le_ceil radius
        dsimp [radius] at hceil
        dsimp [B]
        dsimp [radius]
        linarith [hcoordNorm, hceil]
  have hk2 : |(k.2 : ℝ)| ≤ (B : ℝ) := by
    have hq : (k.2 : ℝ) = (referenceDensityModeCoordinate k).2 - 1 / 2 := by
      simp [referenceDensityModeCoordinate]
    rw [hq]
    calc
      |(referenceDensityModeCoordinate k).2 - 1 / 2|
          ≤ |(referenceDensityModeCoordinate k).2| + |(1 / 2 : ℝ)| := abs_sub _ _
      _ ≤ momentumNorm (referenceDensityModeCoordinate k) + 1 / 2 := by
        exact add_le_add hcoord.2 (by norm_num)
      _ ≤ (B : ℝ) := by
        have hceil : radius ≤ (B : ℝ) := by
          dsimp [B]
          exact Int.le_ceil radius
        dsimp [radius] at hceil
        dsimp [B]
        dsimp [radius]
        linarith [hcoordNorm, hceil]
  rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
  constructor <;> constructor
  · exact_mod_cast (abs_le.mp hk1).1
  · exact_mod_cast (abs_le.mp hk1).2
  · exact_mod_cast (abs_le.mp hk2).1
  · exact_mod_cast (abs_le.mp hk2).2

/-- The finite type of retained antiperiodic modes at torus size `L` and cutoff `N`. -/
def ReferenceDensityRetainedMode (L : ℝ) (hL : 0 < L) (N : ℕ) :=
  {k : ℤ × ℤ // k ∈ referenceDensityRetainedModeSet L N}

noncomputable instance referenceDensityRetainedModeFinite (L : ℝ) (hL : 0 < L) (N : ℕ) :
    Finite (ReferenceDensityRetainedMode L hL N) :=
  (referenceDensityRetainedModeSet_finite L hL N).to_subtype

noncomputable instance referenceDensityRetainedModeFintype (L : ℝ) (hL : 0 < L) (N : ℕ) :
    Fintype (ReferenceDensityRetainedMode L hL N) := Fintype.ofFinite _

/-- The actual ultraviolet-regularized chiral propagator multiplier on retained modes. -/
noncomputable def referenceDensityPropagatorMultiplier (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool)
    (k : ReferenceDensityRetainedMode L hL N) : ℂ :=
  (referenceDensityCutoffMultiplier L N k.1 : ℂ) /
    referenceDensityDiracDispersion ω (referenceDensityTorusMomentum L k.1)

private theorem referenceDensityHalfShift_ne_zero (m : ℤ) :
    (m : ℝ) + 1 / 2 ≠ 0 := by
  intro hm
  have hmul : 2 * (m : ℝ) + 1 = 0 := by nlinarith
  have hz : 2 * m + 1 = 0 := by exact_mod_cast hmul
  omega

/-- Every antiperiodic momentum is nonzero at positive torus size. -/
theorem referenceDensityTorusMomentum_ne_zero (L : ℝ) (hL : 0 < L) (k : ℤ × ℤ) :
    referenceDensityTorusMomentum L k ≠ 0 := by
  intro hp
  have hphys : (referenceDensityPhysicalModeMomentum L k).1 = 0 := by
    have h := congrArg Complex.re hp
    simpa [referenceDensityTorusMomentum] using h
  have hscale : 2 * Real.pi / L ≠ 0 := ne_of_gt (div_pos (by positivity) hL)
  have hre : (2 * Real.pi / L) * (referenceDensityModeCoordinate k).1 = 0 := by
    simpa [referenceDensityPhysicalModeMomentum, Prod.smul_mk] using hphys
  have hcoord : (referenceDensityModeCoordinate k).1 = 0 :=
    (mul_eq_zero.mp hre).resolve_left hscale
  exact referenceDensityHalfShift_ne_zero k.1 (by simpa [referenceDensityModeCoordinate] using hcoord)

/-- The adapted chiral Dirac multiplier has no zero on the antiperiodic momentum lattice. -/
theorem referenceDensityDiracDispersion_ne_zero (L : ℝ) (hL : 0 < L)
    (ω : Bool) (k : ℤ × ℤ) :
    referenceDensityDiracDispersion ω (referenceDensityTorusMomentum L k) ≠ 0 := by
  intro hD
  have hRe : (referenceDensityTorusMomentum L k).re = 0 := by
    have h := congrArg Complex.im hD
    cases ω <;> simpa [referenceDensityDiracDispersion] using h
  have hIm : (referenceDensityTorusMomentum L k).im = 0 := by
    have h := congrArg Complex.re hD
    cases ω <;> simpa [referenceDensityDiracDispersion] using h
  have hp : referenceDensityTorusMomentum L k = 0 := by
    apply Complex.ext
    · exact hRe
    · exact hIm
  exact referenceDensityTorusMomentum_ne_zero L hL k hp

/-- The finite-cutoff covariance multiplier is nonzero on the retained-mode carrier. -/
theorem referenceDensityPropagatorMultiplier_ne_zero (L : ℝ) (hL : 0 < L)
    (N : ℕ) (ω : Bool) (k : ReferenceDensityRetainedMode L hL N) :
    referenceDensityPropagatorMultiplier L hL N ω k ≠ 0 := by
  apply div_ne_zero
  · exact Complex.ofReal_ne_zero.mpr k.2
  · exact referenceDensityDiracDispersion_ne_zero L hL ω k.1

/-- The finite Grassmann algebra of the retained Fourier modes, with the repository's
black-white Berezin convention. -/
abbrev referenceDensityGrassmannAlgebra (L : ℝ) (hL : 0 < L) (N : ℕ) :=
  Algebra (Fintype.card (ReferenceDensityRetainedMode L hL N))

/-- An enumeration of the retained Fourier modes by the finite algebra's coordinate type. -/
noncomputable def referenceDensityModeEnumeration (L : ℝ) (hL : 0 < L) (N : ℕ) :
    Fin (Fintype.card (ReferenceDensityRetainedMode L hL N)) ≃ ReferenceDensityRetainedMode L hL N :=
  (Fintype.equivFin (ReferenceDensityRetainedMode L hL N)).symm

/-- A finite Fourier multiplier matrix from its entries in the retained-mode basis. -/
noncomputable def referenceDensityFourierMatrix {L : ℝ} {hL : 0 < L} {N : ℕ}
    (a : ReferenceDensityRetainedMode L hL N → ReferenceDensityRetainedMode L hL N → ℂ) :
    Matrix (Fin (Fintype.card (ReferenceDensityRetainedMode L hL N)))
      (Fin (Fintype.card (ReferenceDensityRetainedMode L hL N))) ℂ :=
  fun i j => a (referenceDensityModeEnumeration L hL N i) (referenceDensityModeEnumeration L hL N j)

/-- The finite cutoff covariance matrix of the Fourier generators `ψ̂_k` from GMT20 (4.7),
diagonal in antiperiodic momentum.  The factor `L²` is the Fourier-generator normalization
in GMT20 (4.3); the corresponding covariance in the orthonormal mode basis is
`referenceDensityOrthonormalTorusCovarianceMatrix`. -/
noncomputable def referenceDensityTorusCovarianceMatrix (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool) :
    Matrix (Fin (Fintype.card (ReferenceDensityRetainedMode L hL N)))
      (Fin (Fintype.card (ReferenceDensityRetainedMode L hL N))) ℂ :=
  Matrix.diagonal (fun i => (L : ℂ) ^ 2 * referenceDensityPropagatorMultiplier L hL N ω
    (referenceDensityModeEnumeration L hL N i))

/-- The same cutoff covariance in the orthonormal mode basis `L⁻¹ e^{ik·x}`.  Its multiplier
is the convolution kernel used by the torus Green-function and bubble estimates. -/
noncomputable def referenceDensityOrthonormalTorusCovarianceMatrix (L : ℝ) (hL : 0 < L)
    (N : ℕ) (ω : Bool) :
    Matrix (Fin (Fintype.card (ReferenceDensityRetainedMode L hL N)))
      (Fin (Fintype.card (ReferenceDensityRetainedMode L hL N))) ℂ :=
  Matrix.diagonal (fun i => referenceDensityPropagatorMultiplier L hL N ω
    (referenceDensityModeEnumeration L hL N i))

/-- GMT20's Fourier-generator covariance is `L²` times the orthonormal-mode multiplier. -/
theorem referenceDensityTorusCovarianceMatrix_eq_scaled_orthonormal (L : ℝ) (hL : 0 < L)
    (N : ℕ) (ω : Bool) :
    referenceDensityTorusCovarianceMatrix L hL N ω =
      (L : ℂ) ^ 2 • referenceDensityOrthonormalTorusCovarianceMatrix L hL N ω := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [referenceDensityTorusCovarianceMatrix,
      referenceDensityOrthonormalTorusCovarianceMatrix, Matrix.smul_apply]
  · simp [referenceDensityTorusCovarianceMatrix,
      referenceDensityOrthonormalTorusCovarianceMatrix, Matrix.smul_apply, hij]

/-- The finite Fourier matrix of multiplication by `A`; its `L⁻⁴` normalization and
`k-k'` argument are those in the determinant calculation. -/
noncomputable def referenceDensityTorusMultiplicationMatrix (L : ℝ) (hL : 0 < L) (N : ℕ)
    (aHat : (ℤ × ℤ) → ℂ) :
    Matrix (Fin (Fintype.card (ReferenceDensityRetainedMode L hL N)))
      (Fin (Fintype.card (ReferenceDensityRetainedMode L hL N))) ℂ :=
  fun i j => ((L : ℂ) ^ 4)⁻¹ * aHat
    ((referenceDensityModeEnumeration L hL N i).1 - (referenceDensityModeEnumeration L hL N j).1)

/-- The inverse free kernel has a nonzero determinant; this follows from the nonzero radial
cutoff and the antiperiodic spectral gap on every retained mode. -/
theorem referenceDensityTorusKernelDet_ne_zero (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool) :
    (referenceDensityTorusCovarianceMatrix L hL N ω)⁻¹.det ≠ 0 := by
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hG : (referenceDensityTorusCovarianceMatrix L hL N ω).det ≠ 0 := by
    rw [referenceDensityTorusCovarianceMatrix, Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact mul_ne_zero (pow_ne_zero 2 hL')
      (referenceDensityPropagatorMultiplier_ne_zero L hL N ω
        (referenceDensityModeEnumeration L hL N i))
  have hGUnit : IsUnit (referenceDensityTorusCovarianceMatrix L hL N ω).det :=
    isUnit_iff_ne_zero.mpr hG
  exact isUnit_iff_ne_zero.mp
    (Matrix.isUnit_nonsing_inv_det (A := referenceDensityTorusCovarianceMatrix L hL N ω)
      hGUnit)

/-- The normalized finite-cutoff Gaussian Berezin integral with density insertion matrix `A`.
The free kernel `K` is the inverse propagator; the minus sign agrees with
`det(1 − G_N A)` in the convention. -/
noncomputable def referenceDensityFiniteGaussianIntegral {n : ℕ}
    (K A : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0) : ℂ :=
  gaussianExpectation K hK (bilinearExp n (-A))

/-- Exact finite matrix determinant identity for the retained-mode Grassmann integral.
This is `∫ P_N(dψ) exp(∫ Aρ) = det(1 − G_N A)` with `G_N = K⁻¹`; no infinite-dimensional
determinant or limiting assertion is used. -/
theorem referenceDensityFiniteGaussianIntegral_eq_det {n : ℕ}
    (K A : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0) :
    referenceDensityFiniteGaussianIntegral K A hK =
      Matrix.det (1 - K⁻¹ * A) := by
  have hbilinearExp_add (B C : Matrix (Fin n) (Fin n) ℂ) :
      bilinearExp n (B + C) = bilinearExp n B * bilinearExp n C := by
    have h := grassmannExp_add_of_commute (bilinearForm n B) (bilinearForm n C)
      (bilinearForm_even B) (grassmannScalarPart_bilinearForm_eq_zero B)
      (bilinearForm_even C) (grassmannScalarPart_bilinearForm_eq_zero C)
      (bilinearForm_commute B (bilinearForm n C))
    have hfree (M : Matrix (Fin n) (Fin n) ℂ) :
        grassmannExp (bilinearForm n M) (bilinearForm_even M)
          (grassmannScalarPart_bilinearForm_eq_zero M) = bilinearExp n M := by
      rw [grassmannExp_eq_nilpotent_exp]
      rw [IsNilpotent.exp_eq_sum (bilinearForm_pow_eq_zero M)]
      unfold bilinearExp finiteExp
      apply Finset.sum_congr rfl
      intro j hj
      symm
      calc
        ((Nat.factorial j : ℂ)⁻¹) • bilinearForm n M ^ j =
            (((Nat.factorial j : ℚ)⁻¹ : ℂ) • bilinearForm n M ^ j) := by
              congr 1
        _ = ((Nat.factorial j : ℚ)⁻¹) • bilinearForm n M ^ j := by
              rw [← Rat.cast_inv]
              exact grassmann_rat_smul _ _
    calc
      bilinearExp n (B + C) = grassmannExp (bilinearForm n (B + C))
          (bilinearForm_even (B + C))
          (grassmannScalarPart_bilinearForm_eq_zero (B + C)) := (hfree (B + C)).symm
      _ = grassmannExp (bilinearForm n B + bilinearForm n C)
          (GrassmannEven.add (bilinearForm_even B) (bilinearForm_even C))
          (grassmannScalarPart_add_eq_zero
            (grassmannScalarPart_bilinearForm_eq_zero B)
            (grassmannScalarPart_bilinearForm_eq_zero C)) := by
          congr 1
          exact bilinearForm_add B C
      _ = grassmannExp (bilinearForm n B) (bilinearForm_even B)
            (grassmannScalarPart_bilinearForm_eq_zero B) *
          grassmannExp (bilinearForm n C) (bilinearForm_even C)
            (grassmannScalarPart_bilinearForm_eq_zero C) := h
      _ = bilinearExp n B * bilinearExp n C := by rw [hfree B, hfree C]
  have hdetUnit : IsUnit K.det := isUnit_iff_ne_zero.mpr hK
  have hmulK : K * (K⁻¹ * A) = A := Matrix.mul_nonsing_inv_cancel_left K A hdetUnit
  have hfactor : K - A = K * (1 - K⁻¹ * A) := by
    calc
      K - A = K * 1 - A := by simp
      _ = K * 1 - K * (K⁻¹ * A) := by
        rw [hmulK]
      _ = K * (1 - K⁻¹ * A) := by rw [Matrix.mul_sub, Matrix.mul_one]
  unfold referenceDensityFiniteGaussianIntegral gaussianExpectation
  rw [show bilinearExp n (-A) * bilinearExp n K = bilinearExp n (K - A) by
    calc
      bilinearExp n (-A) * bilinearExp n K =
          bilinearExp n K * bilinearExp n (-A) :=
            (bilinearExp_commute K (bilinearExp n (-A))).eq.symm
      _ = bilinearExp n (K + -A) := (hbilinearExp_add K (-A)).symm
      _ = bilinearExp n (K - A) := by simpa only [sub_eq_add_neg]]
  rw [berezin_exp_bilinear, hfactor, Matrix.det_mul]
  field_simp [hK]

/-- The normalized finite-volume chiral determinant functional, defined by the actual Berezin
Gaussian with the retained-mode covariance. -/
noncomputable def referenceDensityTorusChiralPartition (L : ℝ) (hL : 0 < L) (N : ℕ)
    (ω : Bool) (aHat : (ℤ × ℤ) → ℂ) : ℂ :=
  let G := referenceDensityTorusCovarianceMatrix L hL N ω
  let A := referenceDensityTorusMultiplicationMatrix L hL N aHat
  referenceDensityFiniteGaussianIntegral G⁻¹ A (referenceDensityTorusKernelDet_ne_zero L hL N ω)

/-- The finite-mode Grassmann identity, now instantiated at the actual adapted torus
covariance and Fourier multiplication matrix: `∫P_N e^{∫Aρ} = det(1-G_N A)`. -/
theorem referenceDensityTorusChiralPartition_eq_det (L : ℝ) (hL : 0 < L) (N : ℕ)
    (ω : Bool) (aHat : (ℤ × ℤ) → ℂ) :
    referenceDensityTorusChiralPartition L hL N ω aHat =
      Matrix.det (1 - referenceDensityTorusCovarianceMatrix L hL N ω *
        referenceDensityTorusMultiplicationMatrix L hL N aHat) := by
  have hK : (referenceDensityTorusCovarianceMatrix L hL N ω)⁻¹.det ≠ 0 :=
    referenceDensityTorusKernelDet_ne_zero L hL N ω
  have hGUnit : IsUnit (referenceDensityTorusCovarianceMatrix L hL N ω).det :=
    (Matrix.isUnit_nonsing_inv_det_iff).mp (isUnit_iff_ne_zero.mpr hK)
  unfold referenceDensityTorusChiralPartition
  dsimp only
  rw [referenceDensityFiniteGaussianIntegral_eq_det]
  rw [Matrix.nonsing_inv_nonsing_inv
    (A := referenceDensityTorusCovarianceMatrix L hL N ω) hGUnit]

/-- A retained-mode index carrying its chirality. -/
abbrev ReferenceDensityTorusFieldMode (L : ℝ) (hL : 0 < L) (N : ℕ) :=
  Bool × ReferenceDensityRetainedMode L hL N

/-- The canonical finite coordinate map for both chiralities of all retained modes. -/
noncomputable def referenceDensityTorusFieldModeEquiv (L : ℝ) (hL : 0 < L) (N : ℕ) :
    ReferenceDensityTorusFieldMode L hL N ≃
      Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) := Fintype.equivFin _

/-- Decode a finite Grassmann coordinate as its chirality and retained momentum. -/
noncomputable def referenceDensityTorusDecode (L : ℝ) (hL : 0 < L) (N : ℕ)
    (i : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) :
    ReferenceDensityTorusFieldMode L hL N := (referenceDensityTorusFieldModeEquiv L hL N).symm i

/-- The Fourier coefficient of a density insertion, as a matrix on the full retained-mode
carrier. The factor `L⁻⁴` is the adapted Fourier normalization, Step 1. -/
noncomputable def referenceDensityTorusDensityMatrix (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool)
    (p : ℤ × ℤ) :
    Matrix (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N)))
      (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) ℂ :=
  fun i j =>
    let a := referenceDensityTorusDecode L hL N i
    let b := referenceDensityTorusDecode L hL N j
    if a.1 = ω ∧ b.1 = ω ∧
        (a.2.1.1 - b.2.1.1, a.2.1.2 - b.2.1.2) = p then
      ((L : ℂ) ^ 4)⁻¹ else 0

/-- The finite Grassmann density Fourier mode `ρ_ω(p)` on the retained carrier. -/
noncomputable def referenceDensityTorusDensityFourier (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool)
    (p : ℤ × ℤ) :
    Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) :=
  bilinearForm _ (referenceDensityTorusDensityMatrix L hL N ω p)

/-- The phase of the product of an antiperiodic mode and its conjugate, which is periodic. -/
noncomputable def referenceDensityTorusDifferencePhase (L : ℝ) (x : ℝ × ℝ)
    (p : ℤ × ℤ) : ℂ :=
  Complex.exp (-Complex.I *
    (((2 * Real.pi / L * (p.1 : ℝ) * x.1 : ℝ) : ℂ) +
      ((2 * Real.pi / L * (p.2 : ℝ) * x.2 : ℝ) : ℂ)))

/-- The actual finite-cutoff density field `ρ_ω(x)=ψ⁺_{x,ω}ψ⁻_{x,ω}` as a trigonometric
polynomial in the retained Grassmann modes. -/
noncomputable def referenceDensityTorusDensity (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool) (x : ℝ × ℝ) :
    Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) :=
  ∑ p ∈ (Finset.univ : Finset (ReferenceDensityRetainedMode L hL N ×
      ReferenceDensityRetainedMode L hL N)).image
        (fun ij => (ij.1.1.1 - ij.2.1.1, ij.1.1.2 - ij.2.1.2)),
    (referenceDensityTorusDifferencePhase L x p) •
      referenceDensityTorusDensityFourier L hL N ω p

/-- A finite Fourier polynomial source, with its chirality, frequency, and coefficient stored
in each entry so no support side condition is needed. -/
structure ReferenceDensityTorusSourceTerm where
  chirality : Bool
  momentum : ℤ × ℤ
  coefficient : ℂ

noncomputable instance referenceDensityTorusSourceTermDecidableEq :
    DecidableEq ReferenceDensityTorusSourceTerm := Classical.decEq _

/-- A finite list of source Fourier modes, interpreted as the finite Fourier polynomial with
those coefficients. -/
abbrev ReferenceDensityTorusSource := Finset ReferenceDensityTorusSourceTerm

/-- The source insertion `Σ_ω ∫ J_ω ρ_ω` in the finite Grassmann algebra. -/
noncomputable def referenceDensityTorusSourceInsertion (L : ℝ) (hL : 0 < L) (N : ℕ)
    (J : ReferenceDensityTorusSource) :
    Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) :=
  ∑ a ∈ J, a.coefficient •
    referenceDensityTorusDensityFourier L hL N a.chirality a.momentum

/-- The finite set of periodic frequencies that occur as differences of retained modes. -/
noncomputable def referenceDensityTorusDifferenceSet (L : ℝ) (hL : 0 < L) (N : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.univ : Finset (ReferenceDensityRetainedMode L hL N ×
      ReferenceDensityRetainedMode L hL N)).image
    (fun ij => (ij.1.1.1 - ij.2.1.1, ij.1.1.2 - ij.2.1.2))

/-- The finite-cutoff density-density interaction, in the Fourier convention of the torus
reference model. -/
noncomputable def referenceDensityTorusInteraction (L : ℝ) (hL : 0 < L) (N : ℕ) (g : ℂ)
    (vHat : (ℤ × ℤ) → ℂ) :
    Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) :=
  ∑ p ∈ referenceDensityTorusDifferenceSet L hL N,
    (g * (L : ℂ) ^ 2 * vHat p) •
      (referenceDensityTorusDensityFourier L hL N true p *
        referenceDensityTorusDensityFourier L hL N false (-p))

/-- The finite Grassmann interaction and source combined. -/
noncomputable def referenceDensityTorusInsertion (L : ℝ) (hL : 0 < L) (N : ℕ) (g : ℂ)
    (vHat : (ℤ × ℤ) → ℂ) (J : ReferenceDensityTorusSource) :
    Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) :=
  referenceDensityTorusInteraction L hL N g vHat +
    referenceDensityTorusSourceInsertion L hL N J

private theorem referenceDensityTorusDegree_mem_even_zeroScalar {n k : ℕ}
    (V : Algebra n) (hV : V ∈ ⋀[ℂ]^k (GeneratorSpace n))
    (hk : Even k) (hkpos : 0 < k) :
    GrassmannEven V ∧ grassmannScalarPart n V = 0 := by
  have hEven : GrassmannEven V := by
    intro s hs
    apply monomialBasis_repr_eq_zero_of_mem_exteriorPower V hV s
    intro hcard
    exact hs (hcard ▸ hk)
  have hScalar : grassmannScalarPart n V = 0 := by
    change (monomialBasis n).repr V ∅ = 0
    apply monomialBasis_repr_eq_zero_of_mem_exteriorPower V hV ∅
    simpa using Nat.ne_of_gt hkpos
  exact ⟨hEven, hScalar⟩

private theorem referenceDensityTorusGrassmannEven_smul {n : ℕ} {V : Algebra n}
    (c : ℂ) (hV : GrassmannEven V) : GrassmannEven (c • V) := by
  intro s hs
  change (monomialBasis n).repr (c • V) s = 0
  rw [map_smul, Finsupp.smul_apply, hV s hs]
  simp

private theorem referenceDensityTorusGrassmannEven_sum {n : ℕ} {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (f : ι → Algebra n)
    (h : ∀ a ∈ s, GrassmannEven (f a)) :
    GrassmannEven (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [GrassmannEven]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact GrassmannEven.add (h a (Finset.mem_insert_self a s))
        (ih (by intro b hb; exact h b (Finset.mem_insert_of_mem hb)))

private theorem referenceDensityTorusScalarPart_sum_zero {n : ℕ} {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (f : ι → Algebra n)
    (h : ∀ a ∈ s, grassmannScalarPart n (f a) = 0) :
    grassmannScalarPart n (∑ a ∈ s, f a) = 0 := by
  classical
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro a ha
  exact h a ha

/-- The finite source insertion is an even, scalar-free Grassmann element. -/
theorem referenceDensityTorusSourceInsertion_even_zeroScalar (L : ℝ) (hL : 0 < L) (N : ℕ)
    (J : ReferenceDensityTorusSource) :
    GrassmannEven (referenceDensityTorusSourceInsertion L hL N J) ∧
      grassmannScalarPart _ (referenceDensityTorusSourceInsertion L hL N J) = 0 := by
  constructor
  · apply referenceDensityTorusGrassmannEven_sum
    intro a ha
    exact referenceDensityTorusGrassmannEven_smul a.coefficient
      (bilinearForm_even (referenceDensityTorusDensityMatrix L hL N a.chirality a.momentum))
  · rw [referenceDensityTorusSourceInsertion, map_sum]
    apply Finset.sum_eq_zero
    intro a ha
    rw [map_smul, referenceDensityTorusDensityFourier,
      grassmannScalarPart_bilinearForm_eq_zero]
    simp

/-- The product of two retained density Fourier modes has pure exterior degree four. -/
private theorem referenceDensityTorusDensityProduct_degree_four (L : ℝ) (hL : 0 < L) (N : ℕ)
    (ω ω' : Bool) (p q : ℤ × ℤ) :
    referenceDensityTorusDensityFourier L hL N ω p *
        referenceDensityTorusDensityFourier L hL N ω' q ∈
      ⋀[ℂ]^4 (GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) := by
  have h := SetLike.mul_mem_graded
    (bilinearForm_mem_exteriorPower
      (referenceDensityTorusDensityMatrix L hL N ω p))
    (bilinearForm_mem_exteriorPower
      (referenceDensityTorusDensityMatrix L hL N ω' q))
  simpa [referenceDensityTorusDensityFourier, Nat.add_comm] using h

/-- The density-density interaction is an even, scalar-free Grassmann element. -/
theorem referenceDensityTorusInteraction_even_zeroScalar (L : ℝ) (hL : 0 < L) (N : ℕ) (g : ℂ)
    (vHat : (ℤ × ℤ) → ℂ) :
    GrassmannEven (referenceDensityTorusInteraction L hL N g vHat) ∧
      grassmannScalarPart _ (referenceDensityTorusInteraction L hL N g vHat) = 0 := by
  let n := Fintype.card (ReferenceDensityTorusFieldMode L hL N)
  have htermEven (p : ℤ × ℤ) :
      GrassmannEven ((g * (L : ℂ) ^ 2 * vHat p) •
        (referenceDensityTorusDensityFourier L hL N true p *
          referenceDensityTorusDensityFourier L hL N false (-p))) := by
    exact (referenceDensityTorusDegree_mem_even_zeroScalar _
      (Submodule.smul_mem _ _
        (referenceDensityTorusDensityProduct_degree_four L hL N true false p (-p)))
      (by norm_num) (by norm_num)).1
  have htermScalar (p : ℤ × ℤ) :
      grassmannScalarPart n ((g * (L : ℂ) ^ 2 * vHat p) •
        (referenceDensityTorusDensityFourier L hL N true p *
          referenceDensityTorusDensityFourier L hL N false (-p))) = 0 := by
    exact (referenceDensityTorusDegree_mem_even_zeroScalar _
      (Submodule.smul_mem _ _
        (referenceDensityTorusDensityProduct_degree_four L hL N true false p (-p)))
      (by norm_num) (by norm_num)).2
  constructor
  · apply referenceDensityTorusGrassmannEven_sum
    intro p hp
    exact htermEven p
  · exact referenceDensityTorusScalarPart_sum_zero _ _ (fun p hp => htermScalar p)

/-- The complete finite insertion is an even, scalar-free Grassmann element. -/
theorem referenceDensityTorusInsertion_even_zeroScalar (L : ℝ) (hL : 0 < L) (N : ℕ) (g : ℂ)
    (vHat : (ℤ × ℤ) → ℂ) (J : ReferenceDensityTorusSource) :
    GrassmannEven (referenceDensityTorusInsertion L hL N g vHat J) ∧
      grassmannScalarPart _ (referenceDensityTorusInsertion L hL N g vHat J) = 0 := by
  exact ⟨GrassmannEven.add
      (referenceDensityTorusInteraction_even_zeroScalar L hL N g vHat).1
      (referenceDensityTorusSourceInsertion_even_zeroScalar L hL N J).1,
    grassmannScalarPart_add_eq_zero
      (referenceDensityTorusInteraction_even_zeroScalar L hL N g vHat).2
      (referenceDensityTorusSourceInsertion_even_zeroScalar L hL N J).2⟩

/-- Fourier-generator covariance on the complete two-chirality retained-mode space.
The factor `L²` is the same as in each individual chiral block and pairs with the
`L⁻⁴` normalization of the density matrix. -/
noncomputable def referenceDensityTorusFullCovariance (L : ℝ) (hL : 0 < L) (N : ℕ) :
    Matrix (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N)))
      (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) ℂ :=
  Matrix.diagonal (fun i =>
    (L : ℂ)^2 * referenceDensityPropagatorMultiplier L hL N (referenceDensityTorusDecode L hL N i).1
      (referenceDensityTorusDecode L hL N i).2)

/-- The full finite cutoff kernel is the inverse covariance on both chiralities. -/
noncomputable def referenceDensityTorusFullKernel (L : ℝ) (hL : 0 < L) (N : ℕ) :
    Matrix (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N)))
      (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) ℂ :=
  (referenceDensityTorusFullCovariance L hL N)⁻¹

private theorem referenceDensityTorusFullCovariance_det_ne_zero
    (L : ℝ) (hL : 0 < L) (N : ℕ) :
    (referenceDensityTorusFullCovariance L hL N).det ≠ 0 := by
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [referenceDensityTorusFullCovariance, Matrix.det_diagonal]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact mul_ne_zero (pow_ne_zero 2 hL') (referenceDensityPropagatorMultiplier_ne_zero L hL N
    (referenceDensityTorusDecode L hL N i).1 (referenceDensityTorusDecode L hL N i).2)

/-- The antiperiodic spectral gap and positive retained cutoff make the full finite kernel
invertible. -/
theorem referenceDensityTorusFullKernelDet_ne_zero (L : ℝ) (hL : 0 < L) (N : ℕ) :
    (referenceDensityTorusFullKernel L hL N).det ≠ 0 := by
  have hGUnit : IsUnit (referenceDensityTorusFullCovariance L hL N).det :=
    isUnit_iff_ne_zero.mpr (referenceDensityTorusFullCovariance_det_ne_zero L hL N)
  have hInvUnit : IsUnit (referenceDensityTorusFullKernel L hL N).det := by
    exact Matrix.isUnit_nonsing_inv_det
      (A := referenceDensityTorusFullCovariance L hL N) hGUnit
  exact isUnit_iff_ne_zero.mp hInvUnit

/-- The covariance read by Wick contraction is the full Fourier-generator covariance. -/
theorem referenceDensityTorusFullKernel_inv_transpose (L : ℝ) (hL : 0 < L) (N : ℕ) :
    ((referenceDensityTorusFullKernel L hL N)⁻¹).transpose =
      referenceDensityTorusFullCovariance L hL N := by
  rw [referenceDensityTorusFullKernel, Matrix.nonsing_inv_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (referenceDensityTorusFullCovariance_det_ne_zero L hL N))]
  simp only [referenceDensityTorusFullCovariance, Matrix.diagonal_transpose]

/-- The finite-cutoff torus partition functional `Z_{L,N}(J;g)`, realized as a normalized
finite-dimensional Grassmann Gaussian expectation. The finite Fourier source and interaction
are defined above on the whole retained-mode carrier. -/
noncomputable def referenceDensityTorusPartition (L : ℝ) (hL : 0 < L) (N : ℕ)
    (g : ℂ) (vHat : (ℤ × ℤ) → ℂ) (J : ReferenceDensityTorusSource) : ℂ :=
  gaussianExpectation (referenceDensityTorusFullKernel L hL N)
    (referenceDensityTorusFullKernelDet_ne_zero L hL N)
    (grassmannExp (referenceDensityTorusInsertion L hL N g vHat J)
      (referenceDensityTorusInsertion_even_zeroScalar L hL N g vHat J).1
      (referenceDensityTorusInsertion_even_zeroScalar L hL N g vHat J).2)

/-! ### Finite torus determinant identity -/

/-! ### Statement — finite torus setup and determinant formula

The setup definitions above give the finite antiperiodic carrier, cutoff covariance, density
Fourier modes, finite Fourier sources, interaction, and `referenceDensityTorusPartition`, as
specified in the proof of Lemma 5.55 [`lem:reference-density-gaussian`]. The finite partition definition is:

```lean
noncomputable def referenceDensityTorusPartition (L: ℝ) (hL: 0 < L) (N: ℕ)
 (g: ℂ) (vHat: (ℤ × ℤ) → ℂ) (J: ReferenceDensityTorusSource): ℂ
```

- Torus size: `L` and the proof `hL: 0 < L`.
- Finite cutoff: `N`; the source and potential are finite Fourier data on the retained-mode
 carrier.
- Coupling and smooth potential: `g` and its Fourier multiplier `vHat`.
- Source: `J` is a finite list of chirality, periodic momentum, and Fourier coefficient.
- The definition unfolds to a normalized finite Berezin expectation of the source and
 density-density interaction; evenness and zero scalar part are proved internally.

The source-facing determinant statement is:

```lean
theorem referenceDensityTorusChiralPartition_eq_det (L: ℝ) (hL: 0 < L) (N: ℕ)
 (ω : Bool) (aHat: (ℤ × ℤ) → ℂ):
 referenceDensityTorusChiralPartition L hL N ω aHat =
 Matrix.det (1 - referenceDensityTorusCovarianceMatrix L hL N ω *
 referenceDensityTorusMultiplicationMatrix L hL N aHat)
```

- Positive torus length: `(hL: 0 < L)`.
- Finite ultraviolet cutoff: `(N: ℕ)` and the retained modes are defined by the nonzero
 radial cutoff multiplier.
- Adapted antiperiodic momenta and chiral dispersion: the matrices in the conclusion use
 `referenceDensityTorusCovarianceMatrix L hL N ω`.
- Density insertion `∫ Aρ`: `aHat` enters through the finite Fourier multiplication matrix
 `referenceDensityTorusMultiplicationMatrix L hL N aHat`, with the source normalization `L⁻⁴`.
- Finite normalized Berezin integral: the left side unfolds to
 `referenceDensityFiniteGaussianIntegral` with the actual inverse covariance kernel.
- Determinant conclusion: the right side is the ordinary finite matrix determinant
 `det(1 − G_N A)`.
- There are no source hypotheses on `A`, invertibility is proved from the antiperiodic gap,
 and the result includes every retained mode.
 -/

/-
Lean declaration verbatim:

```lean
theorem referenceDensityFiniteGaussianIntegral_eq_det {n: ℕ}
 (K A: Matrix (Fin n) (Fin n) ℂ) (hK: K.det ≠ 0):
 referenceDensityFiniteGaussianIntegral K A hK =
 Matrix.det (1 - K⁻¹ * A)
```

- Finite retained-mode Grassmann algebra: `n` indexes its black and white retained modes.
- Free cutoff covariance: `K⁻¹` is the finite matrix `G_N`; the proof's `hK` is established by
 the nonzero cutoff and nonzero antiperiodic Dirac multiplier on the retained-mode carrier.
- Density insertion `∫ Aρ`: `A` is its Fourier multiplication matrix in that finite carrier;
 the negative sign is the determinant convention.
- Unnormalized finite Berezin integral divided by the free normalization: the definition
 `referenceDensityFiniteGaussianIntegral` is `gaussianExpectation K hK` applied to the finite
 exponential of the density insertion.
- Conclusion `det(1 − G_N A)`: the right side is the ordinary determinant of the finite matrix
 `1 - K⁻¹ * A`.
-
-/

/-! ### D1 carrier-alignment statement

```lean
theorem referenceDensityModeCoordinate_eq_of_physicalMomentum (L : ℝ) (hL : L ≠ 0)
    (k : ℤ × ℤ) :
    referenceDensityModeCoordinate k = (L / (2 * Real.pi)) •
      referenceDensityPhysicalModeMomentum L k

theorem referenceDensityCutoffMultiplier_eq_physical (L : ℝ)
    (N : ℕ) (k : ℤ × ℤ) :
    referenceDensityCutoffMultiplier L N k =
      honeycombShellCutoff
        ((referenceDensityPhysicalCutoffScale N)⁻¹ •
          referenceDensityPhysicalModeMomentum L k)
```

- The retained carrier is indexed by the shifted lattice `ℤ² + (1/2,1/2)` under the shared
  physical momentum map `referenceDensityPhysicalModeMomentum L`.
- `referenceDensityShellMomentum_eq_physicalModeMomentum` identifies the shell map with that
  same carrier map.
- The first theorem recovers the shifted integer coordinate from physical momentum.
- The cutoff theorem states that the finite setup evaluates the same radial profile at the
  physical momentum `(2π/L)(k + (1/2,1/2))`, at physical UV scale `2^N`.
 -/

end TiltedIsing.Impl.RG
