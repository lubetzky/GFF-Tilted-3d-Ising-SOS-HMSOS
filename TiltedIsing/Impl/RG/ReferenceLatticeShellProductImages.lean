-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeShellProductPoisson

@[expose] public section

open MeasureTheory
open scoped SchwartzMap FourierTransform

namespace TiltedIsing.Impl.RG

/-- The mixed shell Poisson formula expressed through physical lattice images. -/
theorem referenceLattice_shellProduct_shifted_poisson_images
    (χ : ReferenceLatticeProfile) (L : ℝ) (hL : 0 < L) (h j : ℤ)
    (chirality : Bool) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (a : Fin 2 → ℝ) :
    (∑' z : ℤ × ℤ,
      referenceLatticeShellProfilePropagator χ h chirality
        ((2 * Real.pi / L) • referenceLatticeMatrixApply B (a 0 + z.1, a 1 + z.2)) *
      referenceLatticeShellProfilePropagator χ j chirality
        ((2 * Real.pi / L) • referenceLatticeMatrixApply B (a 0 + z.1, a 1 + z.2))) =
    ∑' n : Fin 2 → ℤ,
      (((|B.det⁻¹| : ℝ) : ℂ) * (L : ℂ) ^ 2 * shellInverseFourierInterpolation
        (fun q => referenceLatticeShellProfilePropagator χ h chirality q *
          referenceLatticeShellProfilePropagator χ j chirality q)
        (-(L • referenceLatticeMatrixApply (B⁻¹).transpose ((n 0 : ℝ), (n 1 : ℝ))))) *
      UnitAddTorus.mFourier n (fun i => (a i : UnitAddCircle)) := by
  obtain ⟨f, hf, hp⟩ := referenceLattice_shellProduct_shifted_poisson_matrix χ L hL h j chirality B hB a
  rw [hp]
  apply tsum_congr
  intro n
  have hf' : ∀ q : Fin 2 → ℝ, f (WithLp.toLp 2 q) =
      (referenceLatticeShellProfilePropagator χ h chirality
          ((2 * Real.pi / L) • referenceLatticeMatrixApply B (q 0, q 1)) *
        referenceLatticeShellProfilePropagator χ j chirality
          ((2 * Real.pi / L) • referenceLatticeMatrixApply B (q 0, q 1))) *
      Complex.exp (-Complex.I * (momentumPairing
        ((2 * Real.pi / L) • referenceLatticeMatrixApply B (q 0, q 1)) 0 : ℝ)) := by
    intro q
    simpa [momentumPairing] using hf q
  rw [referenceLattice_sampled_fourier_apply (fun q =>
    referenceLatticeShellProfilePropagator χ h chirality q *
      referenceLatticeShellProfilePropagator χ j chirality q) L hL 0 B hB f hf' n]
  simp only [zero_add]

/-- The finite mixed-shell trace is a sum over nonzero Fourier modes. -/
theorem referenceLattice_shellProduct_finite_poisson_nonzero
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (N : ℕ) (h j : ℤ) (hh : h ≤ N) (chirality : Bool) :
    ∃ f : 𝓢(ReferenceSamplingPlane, ℂ),
      (∑ k ∈ (referenceLatticeRetainedModeSet_finite χ B hB N).toFinset,
        referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) h chirality k *
        referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) j chirality k) =
      ∑' n : {n : Fin 2 → ℤ // n ≠ 0}, 𝓕 f (referenceLatticePoint n.1) *
        UnitAddTorus.mFourier n.1 (fun _ => ((1 / 2 : ℝ) : UnitAddCircle)) := by
  obtain ⟨f, hz, hf⟩ := referenceLattice_shellProduct_finite_poisson χ B hB N h j hh chirality
  refine ⟨f, hf.trans ?_⟩
  symm
  apply tsum_subtype_eq_of_support_subset
    (s := {n : Fin 2 → ℤ | n ≠ 0})
    (f := fun n => 𝓕 f (referenceLatticePoint n) *
      UnitAddTorus.mFourier n (fun _ => ((1 / 2 : ℝ) : UnitAddCircle)))
  intro n hn
  by_contra hne
  have hn0 : n = 0 := by simpa using hne
  apply hn
  simp [hn0, hz]

end TiltedIsing.Impl.RG
