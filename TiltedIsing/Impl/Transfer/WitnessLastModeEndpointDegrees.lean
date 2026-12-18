-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeIntegration
import TiltedIsing.Impl.Grassmann.Even
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import Mathlib.Tactic

/-! # The scalar and surviving degrees of a projected marked endpoint -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG

/-- Projecting the propagated even endpoint to the four selected
generators preserves its scalar. The remaining polynomial has
only degrees two and four (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessLastMode_endpointReadout_degrees {d : ℕ}
    (f : GeneratorSpace d →ₗ[ℂ] GeneratorSpace 2) (Q : Algebra d) (hQ : GrassmannEven Q) :
    let C := grassmannScalarPart d Q
    let P := ExteriorAlgebra.map f Q
    let R := P - C • 1
    P = C • 1 + R ∧
      ∀ U : Finset (Fin 4), (monomialBasis 2).coord U R ≠ 0 → U.card = 2 ∨ U.card = 4 := by
  intro C P R
  have hP : GrassmannEven P := by
    rw [grassmannEven_iff_parityMap]
    change parityMap (GeneratorSpace 2) (ExteriorAlgebra.map f Q) = _
    rw [parityMap_exteriorMap, (grassmannEven_iff_parityMap Q).mp hQ]
  have hs : grassmannScalarPart 2 P = C := grassmannScalarPart_exteriorMap f Q
  have hone : ∀ U : Finset (Fin 4), (monomialBasis 2).coord U (C • (1 : Algebra 2)) =
      if U = ∅ then C else 0 := by
    intro U
    rw [map_smul, ← monomialBasis_empty 2, Module.Basis.coord_apply, Module.Basis.repr_self]
    by_cases h : U = ∅
    · subst U
      simp
    · simp [h]
  constructor
  · dsimp only [R]
    abel
  intro U hU
  have hnonempty : U ≠ ∅ := by
    intro h
    subst U
    apply hU
    dsimp only [R]
    rw [map_sub, hone, ite_eq_left rfl]
    exact sub_eq_zero.mpr hs
  have heven : Even U.card := by
    by_contra he
    apply hU
    dsimp only [R]
    rw [map_sub, hone, ite_eq_right hnonempty, sub_zero]
    exact hP U he
  have hlo : 0 < U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hnonempty)
  have hhi : U.card ≤ 4 := by simpa using U.card_le_univ
  obtain ⟨k,hk⟩ := heven
  omega

end TiltedIsing.Impl.Transfer
