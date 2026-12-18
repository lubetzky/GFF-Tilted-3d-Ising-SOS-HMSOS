-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialVacuumProjection
public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalEnumeration
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation

import Mathlib.Tactic

/-! # Positive output of finite correction selections -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

/-- The linear removal of the empty exterior coefficient. -/
@[expose] noncomputable def vacuumPlanarSpatial_positivePart (d : ℕ) :
    Algebra d →ₗ[ℂ] Algebra d :=
  LinearMap.id - (Algebra.linearMap ℂ (Algebra d)).comp (grassmannScalarPart d)

/-- Balanced selections of even input words have either zero surviving
fields or at least two. The positive projection retains exactly the
selections eligible for the canonical nonconstant datum. -/
theorem vacuumPlanarSpatial_positivePart_choicePolynomial
    {r m d : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (f e : Fin (r+1) → ℕ) (hf : ∀ i, Even (f i))
    (S : JetKernelOneStepSelections f e)
    (k : (i : Fin (r+1)) → Fin (f i) → Bool)
    (b w : Fin (Fintype.card (JetKernelOneStepInputSlots f)) → Fin m) (v : Fin (Fintype.card (JetKernelOneStepInputSlots f)) → GeneratorSpace d) :
    let labels := fun i j => jetKernelOneStepColorRepresentative (k i j)
    let role := jetKernelOneStepInputRole S labels
    ∀ (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack),
      let P := finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily f) role h b w v
      vacuumPlanarSpatial_positivePart d P =
        if 2 ≤ firstTreeRoleCount role .external then P else 0 := by
  intro labels role h P
  have he : Even (firstTreeRoleCount role .external) :=
    jetKernelOneStep_output_even (jetKernelOneStepColorFamily S labels h)
      (fun i => (jetKernelOneStepColorFamily_length S labels h i).symm ▸ hf i)
  by_cases hpos : 2 ≤ firstTreeRoleCount role .external
  · have hS : grassmannScalarPart d P = 0 :=
      vacuumPlanarSpatial_choice_scalar_eq_zero_of_pos C _ role h b w v (by omega)
    simp only [ite_eq_left hpos, vacuumPlanarSpatial_positivePart, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.comp_apply, hS, map_zero, sub_zero]
  · have hext : firstTreeRoleCount role .external = 0 := by
      obtain ⟨l, hl⟩ := he
      omega
    have wedge_zero_degree (n : ℕ) (hn : n = 0) (u : Fin n → GeneratorSpace d) :
        ExteriorAlgebra.ιMulti ℂ n u = 1 := by
      subst n
      exact ExteriorAlgebra.ιMulti_zero_apply u
    have hP : ∃ a : ℂ, P = a • (1 : Algebra d) := by
      unfold P finiteVolumeBBFChoicePolynomial
      dsimp only
      rw [wedge_zero_degree _ hext]
      exact ⟨_, rfl⟩
    obtain ⟨a, ha⟩ := hP
    simp only [ite_eq_right hpos, ha, map_smul]
    suffices hunit : vacuumPlanarSpatial_positivePart d 1 = 0 by rw [hunit, smul_zero]
    simp only [vacuumPlanarSpatial_positivePart, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply, grassmannScalarPart_eq_augmentation, AlgHom.toLinearMap_apply,
      map_one, Algebra.linearMap_apply, sub_self]

end TiltedIsing.Impl.RG.Packet3

