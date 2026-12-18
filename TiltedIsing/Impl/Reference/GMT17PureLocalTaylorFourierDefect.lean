-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorProbeReadoutBound
public import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout
import TiltedIsing.Impl.RG.ReferenceUVRetainedAlternation

/-! # Fourier coefficients of retained Taylor words

The exterior coordinate reads a minor of the full matrix of retained
probes. This preserves the Taylor derivative reserve in the readouts
used for the finite-size comparison, GMT20 Appendix B
(arXiv:1904.07526).
-/

public section

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TwoBlock SiteCluster

private noncomputable def coordinateProjection {m : ℕ} (U : Finset (Fin (2*m))) :
    GeneratorSpace m →ₗ[ℂ] GeneratorSpace m :=
  (Pi.basisFun ℂ (Fin (2*m))).constr ℂ
    (fun j => if j ∈ U then (Pi.basisFun ℂ (Fin (2*m))) j else 0)

private theorem coordinateProjection_basis {m : ℕ} (U : Finset (Fin (2*m)))
    (j : Fin (2*m)) :
    coordinateProjection U ((Pi.basisFun ℂ (Fin (2*m))) j) =
      if j ∈ U then (Pi.basisFun ℂ (Fin (2*m))) j else 0 :=
  Module.Basis.constr_basis _ _ _ _

private theorem coord_map_coordinateProjection {m : ℕ} (U : Finset (Fin (2*m)))
    (x : Algebra m) :
    (monomialBasis m).coord U (ExteriorAlgebra.map (coordinateProjection U) x) =
      (monomialBasis m).coord U x := by
  classical
  have h : ((monomialBasis m).coord U).comp
      (ExteriorAlgebra.map (coordinateProjection U)).toLinearMap = (monomialBasis m).coord U := by
    apply (monomialBasis m).ext
    intro S
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    have hm : ExteriorAlgebra.map (coordinateProjection U) (monomialBasis m S) =
        if S ⊆ U then monomialBasis m S else 0 := by
      rw [TwoBlock.monomialBasis_eq_ιMulti_self, ExteriorAlgebra.map_apply_ιMulti]
      simp only [← Pi.basisFun_apply]
      by_cases hS : S ⊆ U
      · rw [ite_eq_left hS]
        congr 1
        funext j
        simp only [Function.comp_apply, coordinateProjection_basis,
          ite_eq_left (hS (S.orderEmbOfFin_mem rfl j))]
      · rw [ite_eq_right hS]
        obtain ⟨j, hj, hju⟩ := Finset.not_subset.mp hS
        have hr : j ∈ Set.range (S.orderEmbOfFin rfl) := by simpa using hj
        obtain ⟨i, rfl⟩ := hr
        apply (ExteriorAlgebra.ιMulti ℂ S.card).map_coord_zero i
        simp only [Function.comp_apply, coordinateProjection_basis, ite_eq_right hju]
    rw [hm]
    by_cases hS : S ⊆ U
    · rw [ite_eq_left hS]
    · rw [ite_eq_right hS, map_zero]
      have hne : U ≠ S := fun he => hS (he ▸ Finset.Subset.rfl)
      simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne,
        hne]
  exact LinearMap.congr_fun h x

/-- The coefficient of an arbitrary wedge on an ordered external support
equals the corresponding minor of its full generator matrix. -/
theorem coord_retainedWord_eq_probeDet {m : ℕ}
    (U : Finset (Fin (2*m))) (e : Fin U.card → GeneratorSpace m) :
    (monomialBasis m).coord U (ExteriorAlgebra.ιMulti ℂ U.card e) =
      (Matrix.of fun i j => e i (U.orderEmbOfFin rfl j)).det := by
  classical
  let b := Pi.basisFun ℂ (Fin (2*m))
  have hp (v : GeneratorSpace m) :
      coordinateProjection U v =
        ∑ j : Fin U.card, v (U.orderEmbOfFin rfl j) • b (U.orderEmbOfFin rfl j) := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [b, map_sum, map_smul, coordinateProjection_basis, Pi.basisFun_repr, smul_ite_zero]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hh := congrArg (fun S : Finset (Fin (2*m)) => ∑ j ∈ S, v j • b j)
      (Finset.map_orderEmbOfFin_univ U rfl).symm
    simpa only [Finset.sum_map, RelEmbedding.coe_toEmbedding, b] using hh
  rw [← coord_map_coordinateProjection U, ExteriorAlgebra.map_apply_ιMulti]
  have hmap : (coordinateProjection U) ∘ e = fun i =>
      ∑ j : Fin U.card, e i (U.orderEmbOfFin rfl j) • b (U.orderEmbOfFin rfl j) :=
    funext fun i => hp (e i)
  rw [hmap]
  exact referenceUV_retainedProbe_coord_eq_det U _

end TiltedIsing.Impl.Reference.GMT20Parameters
