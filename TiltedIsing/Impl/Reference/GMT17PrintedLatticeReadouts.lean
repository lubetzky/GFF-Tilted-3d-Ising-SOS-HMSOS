-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedJets
public import TiltedIsing.Impl.Reference.GMT17NativePlaneConservingReadouts
import Mathlib.Tactic

/-! # Internal dictionary for tested lattice representatives

The lattice readout formula is used after a lattice action has been
identified on the local slow tests. Its spatial sums are proof ingredients
of that identification.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native Filter Topology
open scoped BigOperators

/-- The rooted (6.33) coefficient on conserving momenta. Away from zero,
each external momentum travels with its color under the signed permutation.
This prevents using a fixed-slot interpolation as the tested coefficient. -/
noncomputable def latticeOrderedQuartic (K : PlaneKernel) (p : FreeMomenta 3) : ℂ :=
  ∑' x : Position × Position × Position, ∑ σ : Equiv.Perm (Fin 4),
    let w := localizedQuarticWord x.1 x.2.1 x.2.2 σ
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * K 1 w *
      ∏ i, fermiPhase (w i).2 (w i).1 *
        positionCharacter (-(conservingMomenta p (σ i))) (w i).1

/-- In the diagonal sector of (6.17), the two test-generator assignments
give twice the rooted Fourier kernel. The density is written on the
conserving pair whose second momentum is p₀. -/
noncomputable def latticeOrderedDiagonal (K : PlaneKernel) (p : FreeMomenta 1) : ℂ :=
  2 * ∑' r : Position, positionCharacter (p 0) r *
    (fermiPhase 0 r * planeRootedQuadratic K 0 r)

/-- At zero relative momenta the tested quartic gives the signed readout. -/
theorem latticeOrderedQuartic_zero (K : PlaneKernel) :
    latticeOrderedQuartic K 0 = planeEll K := by
  simp [latticeOrderedQuartic, planeEll, planeQuarticTerm, conservingMomenta_zero, positionCharacter]

theorem latticeOrderedDiagonal_half_horizontal (K : PlaneKernel) (t : ℝ) :
    (2 : ℂ)⁻¹ * latticeOrderedDiagonal K (horizontal t) =
      planeHorizontalDiagonalSymbol K 0 t := by
  unfold latticeOrderedDiagonal planeHorizontalDiagonalSymbol horizontal
  rw [← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul]

private theorem horizontal_tendsto : Tendsto horizontal (𝓝 0) (𝓝 0) := by
  simpa only [← horizontal_zero] using (continuous_horizontal.continuousAt (x := 0)).tendsto

/-- Descent of the (6.17) and (6.33) readouts once the representative
produces the conserving germs on the admissible tests. This uses the
lattice first-moment convergence separately from the tested action. -/
theorem jets_eq_plane_of_conservingGerms {j : ℕ} {V : Action j} {K : PlaneKernel} {ell z : ℝ}
    (h : Jets j V ell z) (hK : PlaneReadoutsSummable K)
    (hq : HasConservingGerm (V 1) id (latticeOrderedQuartic K))
    (hd : HasConservingGerm (V 0) (fun _ => 0) (latticeOrderedDiagonal K)) :
    (ell : ℂ) = planeEll K ∧ (z : ℂ) = planeRatio K := by
  obtain ⟨F, G, hF, hG, hval, hz⟩ := h
  refine ⟨hval.symm.trans ((hF.eventuallyEq hq).eq_of_nhds.trans (latticeOrderedQuartic_zero K)), ?_⟩
  have he : (fun t => (2 : ℂ)⁻¹ * G (horizontal t)) =ᶠ[𝓝 0]
      planeHorizontalDiagonalSymbol K 0 :=
    (horizontal_tendsto.eventually (hG.eventuallyEq hd)).mono fun t ht =>
      (congrArg ((2 : ℂ)⁻¹ * ·) ht).trans (latticeOrderedDiagonal_half_horizontal K t)
  have hK' := planeHorizontalDiagonalSymbol_hasDerivAt_of_summable K 0 hK
  have hEq := (hz.congr_of_eventuallyEq he.symm).unique hK'
  rw [planeRatio, ← hEq, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

end TiltedIsing.Impl.Reference.GMT17Printed
