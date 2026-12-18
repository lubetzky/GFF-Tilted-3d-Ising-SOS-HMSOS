-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceMassFourierTransport
public import TiltedIsing.Impl.RG.ReferenceUVTorusBilinearMomentum
import TiltedIsing.Impl.RG.SharpTwoEdgeWardRelabel
import Mathlib.Tactic

/-! # Mass endpoint in spatial Fourier coordinates

§5.7.1 [`sec:sharp-source-flow`]. Under the signed Wick transport at period (s_0L),
the integrated unit source acquires the one power of (s_0^{-1})
associated with its two retained fields.
-/

public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock Grassmann

/-- The retained momentum equivalence involving no chirality. -/
@[expose] noncomputable def o4SpatialRetainedModeEquiv (D : AdaptedInfraredCutoffData)
    (N : ℕ) (L : ℝ) (hL : 0 < L) :
    {n // n ∈ irModes (o4UVRadius D N) L} ≃
      ReferenceDensityRetainedMode (D.shell.dStar.val * L) (mul_pos D.shell.dStar.property hL) N :=
  Equiv.subtypeEquiv (Equiv.refl (ℤ × ℤ)) (o4UVMode_mem_iff_retained D L hL N)

/-- Fourier transport of the ordered source pair in one retained mode. -/
theorem o4SpatialUVExteriorMap_phiMode_pair (D : AdaptedInfraredCutoffData)
    (N : ℕ) (L : ℝ) (hL : 0 < L) (a : O4SourceLabel)
    (u v : {n // n ∈ irModes (o4UVRadius D N) L}) :
    let s := D.shell.dStar.val
    let hS := mul_pos D.shell.dStar.property hL
    let e := o4SpatialRetainedModeEquiv D N L hL
    o4SpatialUVExteriorMap D N L hL
      (phiMode (o4UVRadius D N) L true u.val a.1 *
        phiMode (o4UVRadius D N) L false v.val a.2) =
      ((s : ℂ)^3)⁻¹ • referenceUV_retainedModePair (s*L) hS N
        (o4SpatialChirality a.2) (o4SpatialChirality a.1) (e v) (e u) := by
  classical
  intro s hS e
  rw [phiMode, phiMode, dite_eq_left u.property, dite_eq_left v.property, map_mul]
  rw [o4SpatialUVExteriorMap_phi, o4SpatialUVExteriorMap_phi]
  simp only [Bool.false_eq_true, ↓reduceIte, mul_smul_comm]
  rw [psiW_mul_psiB, smul_neg, neg_smul, neg_neg]
  unfold referenceUV_retainedModePair
  have he (w : ℤˣ) (n : {n // n ∈ irModes (o4UVRadius D N) L}) :
      o4SpatialUVModeEquiv D N L hL (irEquiv (o4UVRadius D N) L (n,w)) =
        referenceDensityTorusFieldModeEquiv (s*L) hS N (o4SpatialChirality w, e n) := by
    unfold o4SpatialUVModeEquiv
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  rw [he, he]

/-- The integrated S5 unit bilinear and the spatial zero-transfer mode
agree after the period conversion, with the chirality order induced
by placing the S5 minus field first in the spatial convention. -/
theorem o4SpatialUVExteriorMap_unitBilinear (D : AdaptedInfraredCutoffData)
    (N : ℕ) (L : ℝ) (hL : 0 < L) (a : O4SourceLabel) :
    let s := D.shell.dStar.val
    let hS := mul_pos D.shell.dStar.property hL
    o4SpatialUVExteriorMap D N L hL (o4UnitBilinear (o4UVRadius D N) L a) =
      ((s : ℂ)⁻¹ * ((s*L : ℝ) : ℂ)^2) •
        referenceUV_bilinearFourier (s*L) hS N (o4SpatialChirality a.2)
          (o4SpatialChirality a.1) 0 := by
  classical
  intro s hS
  let e := o4SpatialRetainedModeEquiv D N L hL
  let A := o4SpatialUVExteriorMap D N L hL
  have hs : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.shell.dStar.property.ne'
  have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  rw [referenceUV_bilinearFourier_zero_eq_retainedModeSum, smul_smul]
  simp only [o4UnitBilinear, map_smul, map_sum]
  let F := fun n : ℤ × ℤ => A
    (phiMode (o4UVRadius D N) L true n a.1 * phiMode (o4UVRadius D N) L false n a.2)
  change ((L : ℂ)^2)⁻¹ • (∑ n ∈ irModes (o4UVRadius D N) L, F n) = _
  rw [← Finset.sum_attach]
  change ((L : ℂ)^2)⁻¹ • (∑ n : {n // n ∈ irModes (o4UVRadius D N) L}, F n.val) = _
  have hmap (n : {n // n ∈ irModes (o4UVRadius D N) L}) :
      F n.val = ((s : ℂ)^3)⁻¹ • referenceUV_retainedModePair (s*L) hS N
        (o4SpatialChirality a.2) (o4SpatialChirality a.1) (e n) (e n) :=
    o4SpatialUVExteriorMap_phiMode_pair D N L hL a n n
  simp_rw [hmap]
  rw [← Finset.smul_sum, smul_smul, ← e.sum_comp]
  congr 1
  simp only [Complex.ofReal_mul]
  field_simp
  <;> ring

end TiltedIsing.Impl.RG
