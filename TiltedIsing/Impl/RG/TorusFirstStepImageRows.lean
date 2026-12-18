-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageIdentification
import Mathlib.Tactic

/-! # Exterior support of the common image rows -/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- A row with repeated exterior generators has zero signed torus
coefficient, before any expansion of the connected terms. -/
theorem torusFirstStep_imageTorusRow_eq_zero_of_repeated
    (T : RGTorusShape) (y : Fin 3 → ℂ)
    (terms : ℕ → Algebra (torusFirstStepSiteCount T)) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (h : ¬ Function.Injective (fun i => torusFirstStepImageSiteIndex T
      ((Fin.cons 0 q.2 : Fin (n + 2) → HexCoord ⧸ rgPeriodLattice T.basis) i) (q.1 i))) :
    torusFirstStepImageTorusRow T y terms n q = 0 := by
  classical
  unfold torusFirstStepImageTorusRow
  dsimp only
  have hzero : ExteriorAlgebra.ιMulti ℂ (n + 2)
      (fun i => Pi.single (torusFirstStepImageSiteIndex T
      ((Fin.cons 0 q.2 : Fin (n + 2) → HexCoord ⧸ rgPeriodLattice T.basis) i) (q.1 i)) 1) =
        (0 : Algebra (torusFirstStepSiteCount T)) := by
    apply ExteriorAlgebra.ιMulti_eq_zero_of_not_inj
    intro hf
    apply h
    intro i j hij
    exact hf (congrArg (fun k => Pi.single k (1 : ℂ)) hij)
  rw [hzero, map_zero, mul_zero, zero_mul]

/-- On a fixed finite torus, the actual coefficients in the ordered
rows have no contributions above the number of site generators. -/
theorem torusFirstStep_imageTorusRow_eq_zero_of_degree
    (T : RGTorusShape) (y : Fin 3 → ℂ)
    (terms : ℕ → Algebra (torusFirstStepSiteCount T)) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (hn : 2 * torusFirstStepSiteCount T < n + 2) :
    torusFirstStepImageTorusRow T y terms n q = 0 := by
  apply torusFirstStep_imageTorusRow_eq_zero_of_repeated
  intro hf
  have hcard := Fintype.card_le_of_injective _ hf
  simp only [Fintype.card_fin] at hcard
  exact (not_le_of_gt hn) hcard

/-- A nonzero closed quotient path pays the winding length from
the proof of Lemma 5.36 [`lem:finite-size-source-kernels`], even if its edges carry different scales. -/
theorem torusFirstStep_imagePath_windingLength
    {ι : Type*} (edges : Finset ι) (v : ι → HexCoord) (scale : ι → ℝ)
    (Γ : AddSubgroup HexCoord) (N s : ℝ) (hs : 0 ≤ s)
    (hscale : ∀ e ∈ edges, s ≤ scale e)
    (hsystole : ∀ p ∈ Γ, p ≠ 0 → N ≤ momentumNorm (p.1, p.2))
    (hclose : (∑ e ∈ edges, v e) ∈ Γ)
    (hwind : (∑ e ∈ edges, v e) ≠ 0) :
    Real.sqrt (N * s) ≤ ∑ e ∈ edges, Real.sqrt (scale e * momentumNorm ((v e).1, (v e).2)) := by
  have hn (p : HexCoord) : ‖jetShellSite p‖ = momentumNorm (p.1, p.2) := by
    simp [jetShellSite, Complex.norm_def, Complex.normSq_apply, momentumNorm, pow_two]
  have hc : (∑ e ∈ edges, (v e : HexCoord ⧸ Γ)) = 0 := by
    rw [← show ((∑ e ∈ edges, v e : HexCoord) : HexCoord ⧸ Γ) =
      ∑ e ∈ edges, (v e : HexCoord ⧸ Γ) from map_sum (QuotientAddGroup.mk' Γ) v edges]
    exact (QuotientAddGroup.eq_zero_iff _).2 hclose
  have hp (γ : Γ) (hγ : γ ≠ 0) : N ≤ ‖jetShellSite γ.val‖ := by
    rw [hn]
    exact hsystole γ.val γ.property (fun h => hγ (Subtype.ext h))
  simpa only [hn, mul_comm s N] using
    finiteVolumeWinding_closed_path_reserve edges Γ v N s scale hs hscale hp hc hwind

end TiltedIsing.Impl.RG
