-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVBBFPushforward
import Mathlib.Tactic

/-! # Permutation factors of the retained probe readout

A probe with one coordinate for each requested external leg gives the
alternating permutation sum through its exterior coefficient, even
when several test momenta coincide.
-/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- In the monomial coordinate for the ordered list of probe labels,
the retained exterior product is exactly the determinant of their
probe matrix. -/
theorem referenceUV_retainedProbe_coord_eq_det {d : ℕ}
    (u : Finset (Fin (2*d))) (Z : Matrix (Fin u.card) (Fin u.card) ℂ) :
    (monomialBasis d).coord u
      (ExteriorAlgebra.ιMulti ℂ u.card (fun i => ∑ j,
        Z i j • (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl j))) = Z.det := by
  let b := Pi.basisFun ℂ (Fin u.card)
  let e := fun i => (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl i)
  let G := b.constr ℂ e
  let F := (((monomialBasis d).coord u).compAlternatingMap
    (ExteriorAlgebra.ιMulti ℂ u.card)).compLinearMap G
  have hG (x : Fin u.card → ℂ) : G x = ∑ j, x j • e j := by
    simp [G, b]
  have hb : F b = 1 := by
    change (monomialBasis d).coord u
      (ExteriorAlgebra.ιMulti ℂ u.card (fun i => G (b i))) = _
    have he : (fun i => G (b i)) = e := funext (b.constr_basis ℂ e)
    rw [he]
    have hword : ExteriorAlgebra.ιMulti ℂ u.card e = monomialBasis d u := by
      rw [monomialBasis, ExteriorAlgebra.basis_apply_ofCard _ rfl,
        ExteriorAlgebra.ιMulti_family, Set.powersetCard.ofFinEmbEquiv_symm_apply]
      rfl
    rw [hword]
    simp
  let rows := fun (i j : Fin u.card) => Z i j
  calc
    _ = F rows := by
      change _ = (monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ u.card
        (fun i => G (rows i)))
      simp only [hG, e, rows]
    _ = Z.det := by
      have hf := congrArg (fun f => f rows) (F.eq_smul_basis_det b)
      have hZ : (Module.Basis.toMatrix b rows).transpose = Z := by
        ext i j
        simp [Module.Basis.toMatrix_apply, b, rows]
      simp only [hb, one_smul, Module.Basis.det_apply] at hf
      rw [← Matrix.det_transpose (Module.Basis.toMatrix b rows), hZ] at hf
      simpa [hb, Module.Basis.det_apply] using hf

/-- The complete alternating readout of one BBF history is its
scalar weight times the signed permutation sum of its probe tests.
This equality applies to every contracted covariance, including at
coincident positions. -/
theorem referenceUV_markedDensity_eq_probeDet_mul
    {V : Type*} [Fintype V] [LinearOrder V] {m q d : ℕ}
    (u : Finset (Fin (2*d))) (Z : Matrix (Fin u.card) (Fin u.card) ℂ)
    (a : GaussianOccurrenceFamily V (q + q + u.card))
    (b w : Fin q → Fin m) (C : Matrix (Fin m) (Fin m) ℂ)
    (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length) :
    let e := fun j => (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl j)
    referenceUV_markedDensity a b w (fun i => ∑ j, Z i j • e j) C u S H =
      Z.det * referenceUV_markedDensity a b w e C u S H := by
  dsimp only
  have hbase : ExteriorAlgebra.ιMulti ℂ u.card
      (fun j => (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl j)) =
      monomialBasis d u := by
    rw [monomialBasis, ExteriorAlgebra.basis_apply_ofCard _ rfl,
      ExteriorAlgebra.ιMulti_family, Set.powersetCard.ofFinEmbEquiv_symm_apply]
    rfl
  have hc : (monomialBasis d).coord u ((monomialBasis d) u) = 1 := by simp
  simp only [referenceUV_markedDensity, map_smul, smul_eq_mul,
    referenceUV_retainedProbe_coord_eq_det, hbase, hc, mul_one]
  ring

end TiltedIsing.Impl.RG
