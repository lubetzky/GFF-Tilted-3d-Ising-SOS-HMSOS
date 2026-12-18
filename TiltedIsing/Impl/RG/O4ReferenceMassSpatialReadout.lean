-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceMassExteriorProbe
import all TiltedIsing.Impl.RG.O4ReferenceMassFourierTransport
import all TiltedIsing.Impl.RG.O4ReferenceSourceCharge
import Mathlib.Tactic

/-! # Signed scale-zero S5 readout on the spatial mode carrier

§5.7.1 [`sec:sharp-source-flow`]. The physical and spatial ordered bilinear readouts
use the same pair of retained antiperiodic modes. The period factor
on the two slow fields agrees with the transport factor on the source.
-/

public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock Grassmann

/-- The ordered S5 readout is the signed exterior coordinate on the
scaled spatial torus, with the same one factor of `s₀⁻¹` as for the
unit source. -/
theorem o4SpatialUVExteriorMap_readout (D : AdaptedInfraredCutoffData)
    (N : ℕ) (L : ℝ) (hL : 0 < L) (a : O4SourceLabel)
    (n : ℤ × ℤ) (hn : n ∈ irModes (o4UVRadius D N) L)
    (X : Alg (irDim (o4UVRadius D N) L)) :
    let s := D.shell.dStar.val
    let b := o4UVRadius D N
    let d := Fintype.card (ReferenceDensityTorusFieldMode (s*L) (mul_pos D.shell.dStar.property hL) N)
    let E : Fin (irDim b L) ≃ Fin d := o4SpatialUVModeEquiv D N L hL
    let plusIndex := E (irEquiv b L (⟨n,hn⟩,a.1))
    let minusIndex := E (irEquiv b L (⟨n,hn⟩,a.2))
    let p : Fin (2*d) := minusIndex.castLE (by omega)
    let q : Fin (2*d) := ⟨d + plusIndex.val, by omega⟩
    ((s*L : ℝ) : ℂ)^2 *
        (monomialBasis d).coord {p,q} (o4SpatialUVExteriorMap D N L hL X) =
      (s : ℂ)⁻¹ * o4BilinearModeReadout b L X n a := by
  classical
  intro s b d E plusIndex minusIndex p q
  let m := irDim b L
  let plusMode := irEquiv b L (⟨n,hn⟩,a.1)
  let minusMode := irEquiv b L (⟨n,hn⟩,a.2)
  let i := phiIdx plusMode true
  let j := phiIdx minusMode false
  let c : ℂ := -((s : ℂ)^3)⁻¹
  let B : Fin m → Fin d → ℂ := fun k t => if E k = t then c else 0
  let W : Fin m → Fin d → ℂ := fun k t => if E k = t then 1 else 0
  let G := firstStepGaussianLinearGeneratorMap B W
  let T := G.comp ((o4ExternalColourMap m).comp phiGen)
  have hT (k : Fin m) (r : Bool) :
      T (Pi.single (phiIdx k r) 1) =
        if r then whiteVector (E k) else c • blackVector (E k) := by
    simp only [T, LinearMap.comp_apply, phiGen_single, o4ExternalColourMap_phiPart, G]
    cases r <;> simp only [Bool.false_eq_true, ↓reduceIte, firstStepGaussianLinearGeneratorMap_black,
      firstStepGaussianLinearGeneratorMap_white, B, W, ite_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, one_smul]
  have hx (k : Fin m) (r : Bool) : T (Pi.single (xiIdx k r) 1) = 0 := by
    have h : 2*m ≤ (xiIdx k r).val := Nat.le_of_not_gt (notInPhi k r)
    simp only [T, LinearMap.comp_apply, phiGen_single, phiPart_of_le h, map_zero]
  have hpp : p < q := by
    change minusIndex.val < d + plusIndex.val
    have := minusIndex.isLt
    omega
  have hcoord (k : Fin m) :
      (blackVector (E k)) p = if k = minusMode then 1 else 0 := by
    simp only [blackVector, Pi.single_apply]
    congr 1
    apply propext
    exact ⟨fun h => E.injective (Fin.ext (congrArg Fin.val h).symm),
      fun h => by subst k; rfl⟩
  have hcoord' (k : Fin m) :
      (whiteVector (E k)) q = if k = plusMode then 1 else 0 := by
    simp only [whiteVector, Pi.single_apply]
    congr 1
    apply propext
    exact ⟨fun h => E.injective (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h).symm)),
      fun h => by subst k; rfl⟩
  have hblack (k : Fin (4*m)) : T (Pi.single k 1) p = if k = j then c else 0 := by
    rcases gen_cases k with ⟨t, r, rfl⟩ | ⟨t, r, rfl⟩
    · rw [hT]
      cases r
      · simp only [j, phiIdx_inj, and_true, Bool.false_eq_true, ↓reduceIte, Pi.smul_apply,
          smul_eq_mul, hcoord]
        split <;> simp
      · have h : p ≠ (⟨d + (E t).val, by have := (E t).isLt; omega⟩ : Fin (2*d)) := by
          intro he
          have h := congrArg Fin.val he
          change minusIndex.val = d + (E t).val at h
          have := minusIndex.isLt
          omega
        simp only [↓reduceIte, whiteVector, Pi.single_apply, h, j, phiIdx_inj,
          Bool.true_eq_false, and_false]
    · rw [hx]
      have h : xiIdx t r ≠ j := fun h => notInPhi t r (h.symm ▸ inPhi minusMode false)
      simp [h]
  have hwhite (k : Fin (4*m)) : T (Pi.single k 1) q = if k = i then 1 else 0 := by
    rcases gen_cases k with ⟨t, r, rfl⟩ | ⟨t, r, rfl⟩
    · rw [hT]
      cases r
      · have h : q ≠ (E t).castLE (by omega) := by
          intro he
          have h := congrArg Fin.val he
          change d + plusIndex.val = (E t).val at h
          have := (E t).isLt
          omega
        simp only [Bool.false_eq_true, ↓reduceIte, blackVector, Pi.single_apply,
          Pi.smul_apply, h, i, phiIdx_inj, and_false, smul_zero]
      · simp only [↓reduceIte, i, phiIdx_inj, and_true, hcoord']
    · rw [hx]
      have h : xiIdx t r ≠ i := fun h => notInPhi t r (h.symm ▸ inPhi plusMode true)
      simp [h]
  have hij : i ≠ j := fun he => Bool.noConfusion (phiIdx_inj.mp he).2
  change ((s*L : ℝ) : ℂ)^2 *
      (monomialBasis d).coord {p,q} (ExteriorAlgebra.map T X) = _
  rw [o4ExteriorPair_coord_of_rows hpp hij T c 1 hblack hwhite,
    o4BilinearModeReadout, dite_eq_left hn]
  change ((s*L : ℝ) : ℂ)^2 * ((-(c*1) * (if i < j then 1 else -1)) *
    (basis m).repr X {i,j}) =
    (s : ℂ)⁻¹ * ((L : ℂ)^2 * (if i < j then 1 else -1) * (basis m).repr X {i,j})
  have hs : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.shell.dStar.property.ne'
  simp only [Complex.ofReal_mul, c, mul_one, neg_neg]
  field_simp
  <;> ring

/-- The scale factors on the source and the tested exterior pair
cancel. At every order, the actual S5 two-leg mass moment therefore
equals the spatial moment in its own Fourier readout units. -/
theorem o4GaussianUVBilinearMoment_readout_eq_spatial (D : AdaptedInfraredCutoffData)
    (hχ : D.shell.chi = honeycombShellCutoff) (hΔ : 0 < o4Det D)
    (g : ℝ) (N : ℕ) (L : ℝ) (hL : 0 < L) (a a' : O4SourceLabel) (k : ℕ)
    (n : ℤ × ℤ) (hn : n ∈ irModes (o4UVRadius D N) L) :
    let s := D.shell.dStar.val
    let b := o4UVRadius D N
    let S := s*L
    let hS := mul_pos D.shell.dStar.property hL
    let d := Fintype.card (ReferenceDensityTorusFieldMode S hS N)
    let E : Fin (irDim b L) ≃ Fin d := o4SpatialUVModeEquiv D N L hL
    let plusIndex := E (irEquiv b L (⟨n,hn⟩,a'.1))
    let minusIndex := E (irEquiv b L (⟨n,hn⟩,a'.2))
    let p : Fin (2*d) := minusIndex.castLE (by omega)
    let q : Fin (2*d) := ⟨d + plusIndex.val, by omega⟩
    let C := -referenceUV_bandCovariance S hS 0 N N
    let U := referenceDensityTorusInteraction S hS N ((g / o4Det D : ℝ) : ℂ)
      (o4SpatialGaussianFourier D L hL hΔ)
    let J := ((S : ℂ)^2) • referenceUV_bilinearFourier S hS N
      (o4SpatialChirality a.2) (o4SpatialChirality a.1) 0
    let X := partialWick (o4GaussianUVCovariance D N L)
      (substitute (o4GaussianVertex D g N L ^ k * o4UnitBilinear b L a))
    o4BilinearModeReadout b L X n a' = (S : ℂ)^2 *
      (monomialBasis d).coord {p,q} (externalCovarianceFunctional C (SiteCluster.diagSub _ (U^k * J))) := by
  intro s b S hS d E plusIndex minusIndex p q C U J X
  have hread := o4SpatialUVExteriorMap_readout D N L hL a' n hn X
  change (S : ℂ)^2 * (monomialBasis d).coord {p,q} (o4SpatialUVExteriorMap D N L hL X) =
    (s : ℂ)⁻¹ * o4BilinearModeReadout b L X n a' at hread
  have hmoment : o4SpatialUVExteriorMap D N L hL X =
      (s : ℂ)⁻¹ • externalCovarianceFunctional C (SiteCluster.diagSub _ (U^k * J)) :=
    o4GaussianUVMassMoment_eq_spatial D hχ hΔ g N L hL a k
  rw [hmoment, map_smul, smul_eq_mul, ← mul_left_comm] at hread
  have hs : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.shell.dStar.property.ne'
  exact (mul_left_cancel₀ (inv_ne_zero hs) hread).symm

end TiltedIsing.Impl.RG
