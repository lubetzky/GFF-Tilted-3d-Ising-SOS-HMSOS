-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardGaussianDeterminants
public import TiltedIsing.Impl.RG.ReferenceLatticeDimerBridge
import Mathlib.Tactic

/-! # Finite Gaussian representation of the general-lattice Ward generating polynomial -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

/-- The oriented unit-width Fourier weight at a physical momentum (p). -/
@[expose] noncomputable def referenceLatticeWardGaussianWeight (a p : ℝ × ℝ) : ℝ :=
  Real.exp (-(a.1 * p.1 + a.2 * p.2) - (p.1 ^ 2 + p.2 ^ 2) / 4)

/-! ### Statement (The statement quantifies over the shared cutoff profile `χ`, invertible periods `B`, cutoff
`N`, arbitrary complex square-root coupling `α`, physical shift `a`, and the actual finite
source list `J`. The left side is the carrier's unnormalized Ward generating polynomial at
coupling `α ^ 2`, including the partition value at the empty source. The right side integrates
two free chiral determinants over independent standard real coordinate pairs indexed by the
retained difference labels. Each pair has scale `sqrt (V * s p / 2)` in integral Fourier
normalization. Reflection only affects the minus chirality's label and imaginary part.
-/

/-- The actual Ward generating polynomial on a general torus is the finite circular Gaussian
average of two free chiral determinants with the same complex auxiliary coupling. -/
theorem referenceLatticeWardGeneratingPolynomial_eq_finiteGaussianIntegral
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (N : ℕ) (a : ℝ × ℝ) (α : ℂ) (J : ReferenceDensityTorusSource) :
    let D := referenceLatticeDatum χ B hB N
    let V := referenceLatticeVolume B
    let s := fun p => referenceLatticeWardGaussianWeight a (referenceLatticePeriodicMomentum B p)
    let A := fun x ω p => -(referenceLatticeWardSourceCoefficient J ω p +
      α * referenceLatticeWardAuxiliaryCoefficient D V s x ω p)
    let f := fun x => referenceLatticeTorusChiralPartition χ B hB N true (A x true) *
      referenceLatticeTorusChiralPartition χ B hB N false (A x false)
    Integrable f (referenceLatticeWardGaussianMeasure _) ∧
      referenceLatticeTorusPartition χ B hB N (α ^ 2) (fun p => (s p : ℂ)) J =
        ∫ x, f x ∂referenceLatticeWardGaussianMeasure _ := by
  exact referenceLatticeCarrierPartition_eq_gaussian_chiralDeterminants
    (referenceLatticeDatum χ B hB N) (referenceLatticeVolume B)
    (referenceLatticeVolume_pos B hB).le rfl
    (fun p => referenceLatticeWardGaussianWeight a (referenceLatticePeriodicMomentum B p))
    (fun _ => (Real.exp_pos _).le) α J

/-- Transport of the Gaussian multiplier. In the frame (Aq/c), the unit Gaussian in
GMT20 momentum has width (c/\sqrt{\det A}). At (c=s_0) this is the width. -/
theorem referenceLatticeWardGaussianWeight_adapted (A P : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : 0 < A.det) (hP : P.det ≠ 0) (c : ℝ) (hc : c ≠ 0) (p : ℤ × ℤ) :
    referenceLatticeWardGaussianWeight 0
        ((Real.sqrt A.det)⁻¹ • referenceLatticeMatrixApply A
          (referenceLatticePeriodicMomentum P p)) =
      let k := referenceLatticePeriodicMomentum (referenceLatticeAdaptedPeriodMatrix A P c) p
      Real.exp (-((c / Real.sqrt A.det) ^ 2 * (k.1 ^ 2 + k.2 ^ 2)) / 4) := by
  dsimp only
  rw [referenceLatticePeriodicMomentum_adapted hA.ne' hP hc]
  have hs := (Real.sqrt_pos.mpr hA).ne'
  unfold referenceLatticeWardGaussianWeight
  congr 1
  simp only [Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero, neg_zero, zero_sub,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  field_simp

/-- The source-side dimer partition uses the transported Gaussian and coupling
`Δ * α²`. Both determinant arguments retain their integral Fourier normalization. -/
theorem referenceLatticeDimerWardGeneratingPolynomial_eq_finiteGaussianIntegral
    (D : AdaptedInfraredCutoffData) {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.det ≠ 0)
    (j : ℤ) (N : ℕ) (α : ℂ) (J : ReferenceDensityTorusSource) :
    let A := referenceLatticeOrientedMatrix D
    let c := referenceLatticeAdaptedScale D.shell.dStar.1 j N
    let B := referenceLatticeDimerPeriodMatrix D P j N
    let C := referenceLatticeDimerDatum D P hP j N
    let V := referenceLatticeVolume B
    let s := fun p => referenceLatticeWardGaussianWeight 0
      ((Real.sqrt A.det)⁻¹ • referenceLatticeMatrixApply A (referenceLatticePeriodicMomentum P p))
    let F := fun x ω p => -(referenceLatticeWardSourceCoefficient J ω p +
      α * referenceLatticeWardAuxiliaryCoefficient C V s x ω p)
    let f := fun x => referenceLatticeCarrierChiralPartition C true (F x true) *
      referenceLatticeCarrierChiralPartition C false (F x false)
    Integrable f (referenceLatticeWardGaussianMeasure _) ∧
      referenceLatticeCarrierPartition (referenceLatticeDimerGMT20Datum D P hP j)
        ((A.det : ℂ) * α ^ 2) (fun p => (s p : ℂ))
        (referenceLatticeSourceScale
          (fun ω => ((A.det / c : ℝ) : ℂ) * referenceLatticeGMT20ChiralPhase ω)
          (referenceLatticeBridgeSourceFactor_ne_zero (referenceLatticeOriented_det_pos D)
            (referenceLatticeAdaptedScale_pos D.shell.dStar.2 j N)) J) =
        ∫ x, f x ∂referenceLatticeWardGaussianMeasure _ := by
  intro A c B C V s F f
  rw [← referenceLatticeDimerPartition_eq_gmt20 D hP j N]
  exact referenceLatticeCarrierPartition_eq_gaussian_chiralDeterminants C V
    (referenceLatticeVolume_pos B (referenceLatticeDimerPeriodMatrix_det_ne_zero D hP j N)).le
    rfl s (fun _ => (Real.exp_pos _).le) α J

end TiltedIsing.Impl.RG
