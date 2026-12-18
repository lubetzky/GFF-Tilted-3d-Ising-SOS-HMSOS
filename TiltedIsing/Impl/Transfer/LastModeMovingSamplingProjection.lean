-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeActiveModes
import Mathlib.Tactic

/-! # Active-mode restriction of a sampled interaction -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

/-- Class equivalence on the adapted ball implies equality on the support
of the actual cutoff. Both the outgoing sampling shift and the ultraviolet
replacement can therefore be used under a physical shell projection
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_cutoffReadout_eq_of_adaptedBallReadout {d : ℕ}
    (D : AdaptedInfraredCutoffData) (j : ℕ) (q : Fin d → ℝ × ℝ) (X Y : Algebra d) :
    let S := finiteVolumeAdaptedActiveModes D j q
    let T := Finset.univ.filter (fun i => adaptedInfraredCutoff D j (q i) ≠ 0)
    ExteriorAlgebra.map (finiteVolumeActiveModeProjection S) X =
      ExteriorAlgebra.map (finiteVolumeActiveModeProjection S) Y →
    ExteriorAlgebra.map (finiteVolumeActiveModeProjection T) X =
      ExteriorAlgebra.map (finiteVolumeActiveModeProjection T) Y := by
  intro S T h
  have hTS : T ⊆ S := by
    intro i hi
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [S, finiteVolumeAdaptedActiveModes, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hr
    apply hi
    have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
    rw [adaptedInfraredCutoff, map_smul]
    apply D.shell.chi_zero
    rw [show (infraredScale D.shell j)⁻¹ • D.A (q i) =
      ((D.A (q i)).1 / infraredScale D.shell j, (D.A (q i)).2 / infraredScale D.shell j) by
        apply Prod.ext <;> simp [div_eq_mul_inv, mul_comm]]
    rw [momentumNorm_div _ _ hs]
    exact (le_div_iff₀ hs).mpr (le_of_lt (lt_of_not_ge hr))
  have hcomp := finiteVolumeActiveModeProjection_comp S T hTS
  have h' := congrArg (ExteriorAlgebra.map (finiteVolumeActiveModeProjection T)) h
  simpa only [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hcomp] using h'

end TiltedIsing.Impl.Transfer
