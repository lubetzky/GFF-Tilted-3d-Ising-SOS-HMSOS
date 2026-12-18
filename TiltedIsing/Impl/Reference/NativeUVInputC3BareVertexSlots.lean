-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBareVertexIntegral

/-! # Site labels of bare fermion occurrences on the vertex chart -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- A density site in the ordered vertex chart is a site of the bare
interaction positions. Each interaction contributes two sites and each
source one. -/
@[expose] def nativeUVC3BareFinVertexSiteEquiv (r q : ℕ) :
    (Σ i : Fin (r+q), ReferenceUVBareFinVertexSites r q i) ≃ Fin (2*r+q) :=
  (Equiv.sigmaCongrLeft (finSumFinEquiv (m := r) (n := q)).symm).trans
    (referenceUV_bareVertexSiteEquiv r q)

/-- A black, white, or retained fermion slot addresses a site of its own
original vertex. The coupling word has two fields per site and the density
word has just one site. -/
theorem nativeUVC3BareFinVertexSiteEquiv_symm_bareSite_vertex {r q : ℕ}
    (z : JetKernelOneStepInputSlots (referenceUV_bareDegree r q)) :
    ((nativeUVC3BareFinVertexSiteEquiv r q).symm (referenceUV_bareSite z)).1 = z.1 := by
  let e : Fin r ⊕ Fin q ≃ Fin (r+q) := finSumFinEquiv
  let f := referenceUV_bareVertexSiteEquiv r q
  change e (f.symm (referenceUV_bareSite z)).1 = z.1
  by_cases h : z.1.val < r
  · let i : Fin r := ⟨z.1.val,h⟩
    have hj : z.2.val < 4 := by
      have H := z.2.isLt
      simpa only [referenceUV_bareDegree, ite_eq_left h] using H
    let j : Fin 2 := ⟨z.2.val/2, by omega⟩
    have hs : f ⟨Sum.inl i,j⟩ = referenceUV_bareSite z := by
      rw [show f = referenceUV_bareVertexSiteEquiv r q from rfl,
        referenceUV_bareVertexSiteEquiv_interaction]
      apply Fin.ext
      simp only [referenceUV_barePair, referenceUV_bareSite, dite_eq_left h, i, j]
    rw [show f.symm (referenceUV_bareSite z) = ⟨Sum.inl i,j⟩ from
      f.symm_apply_eq.mpr hs.symm]
    apply Fin.ext
    rfl
  · let i : Fin q := ⟨z.1.val-r, by have := z.1.isLt; omega⟩
    have hs : f ⟨Sum.inr i,()⟩ = referenceUV_bareSite z := by
      rw [show f = referenceUV_bareVertexSiteEquiv r q from rfl,
        referenceUV_bareVertexSiteEquiv_source]
      apply Fin.ext
      simp only [referenceUV_bareSource, referenceUV_bareSite, dite_eq_right h, i]
      omega
    rw [show f.symm (referenceUV_bareSite z) = ⟨Sum.inr i,()⟩ from
      f.symm_apply_eq.mpr hs.symm]
    apply Fin.ext
    change r+(z.1.val-r) = z.1.val
    omega

/-- Reading the regrouped position of a fermion slot gives the same
real lift as in the bare selected coefficients. -/
theorem nativeUVC3BareFinVertexSiteEquiv_symm_bareSite_position {r q : ℕ}
    (x : ReferenceUVBarePositions r q)
    (z : JetKernelOneStepInputSlots (referenceUV_bareDegree r q)) :
    let a := (nativeUVC3BareFinVertexSiteEquiv r q).symm (referenceUV_bareSite z)
    referenceUV_barePositionByFinVertex x a.1 a.2 = x (referenceUV_bareSite z) := by
  intro a
  change x (nativeUVC3BareFinVertexSiteEquiv r q a) = _
  exact congrArg x ((nativeUVC3BareFinVertexSiteEquiv r q).apply_symm_apply _)

end TiltedIsing.Impl.Reference
