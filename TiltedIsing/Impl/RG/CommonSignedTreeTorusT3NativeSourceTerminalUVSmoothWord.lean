-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldImageReadout

/-! # Smooth site rows for the active UV word -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- An input word that agrees with a receiving word under the active map has
the receiving word's projected site expansion. Its row norm factors over
the retained slots. The inputs may be the physical and smooth UV words. -/
theorem uvSiteWord_projected_readout_and_sum_norm_of_agree
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) {e : ℕ}
    (active : GeneratorSpace G.modes →ₗ[ℂ] GeneratorSpace G.modes)
    (u v : Fin e → GeneratorSpace G.modes) (b : ℂ)
    (hActive : ∀ i, active (v i) = active (u i)) :
    let project := ExteriorAlgebra.map active
    let recv i := physicalT3AssignedSiteReadout G (u i)
    let a (α : Fin e → Fin 4) (x : Fin e → Q[T]) := b * ∏ i, recv i (α i) (x i)
    project (b • ExteriorAlgebra.ιMulti ℂ e v) =
      ∑ α : Fin e → Fin 4, ∑ x : Fin e → Q[T], a α x •
        project (ExteriorAlgebra.ιMulti ℂ e (fun i =>
          physicalT3SiteGenerator G D ((α i, JetMultiIndex.zero), x i))) ∧
      (∑ α : Fin e → Fin 4, ∑ x : Fin e → Q[T], ‖a α x‖) =
        ‖b‖ * ∏ i, ∑ α : Fin 4, ∑ x : Q[T], ‖recv i α x‖ := by
  intro project recv a
  constructor
  · let W := (ExteriorAlgebra.ιMulti ℂ e (M := GeneratorSpace G.modes)).toMultilinearMap
    let site (z : Fin 4 × Q[T]) := physicalT3SiteGenerator G D ((z.1, JetMultiIndex.zero), z.2)
    let equiv := Equiv.arrowProdEquivProdArrow (Fin e) (fun _ => Fin 4) (fun _ => Q[T])
    have hu (i : Fin e) : u i = ∑ z, recv i z.1 z.2 • site z := by
      rw [Fintype.sum_prod_type]
      exact (physicalT3_uvAssignedSiteReadout_reconstruct G D (u i)).symm
    have hRead : b • ExteriorAlgebra.ιMulti ℂ e u =
        ∑ α : Fin e → Fin 4, ∑ x : Fin e → Q[T], a α x •
          ExteriorAlgebra.ιMulti ℂ e (fun i => site (α i, x i)) := by
      change b • W u = ∑ α : Fin e → Fin 4, ∑ x : Fin e → Q[T],
        a α x • W (fun i => site (α i, x i))
      rw [funext hu, W.map_sum, Finset.smul_sum]
      simp_rw [W.map_smul_univ, smul_smul]
      rw [← equiv.symm.sum_comp, Fintype.sum_prod_type] <;> rfl
    have hWord : project (ExteriorAlgebra.ιMulti ℂ e v) =
        project (ExteriorAlgebra.ιMulti ℂ e u) := by
      simp only [project, ExteriorAlgebra.map_apply_ιMulti]
      exact congrArg (ExteriorAlgebra.ιMulti ℂ e) (funext hActive)
    simpa only [map_smul, map_sum, hWord, site] using congrArg project hRead
  · simp only [a, norm_mul, norm_prod, ← Finset.mul_sum]
    congr 1
    simp_rw [Fintype.prod_sum]

end TiltedIsing.Impl.RG.Packet3
