-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceMarkedModeTransport
public import TiltedIsing.Impl.RG.O4ReferenceMassCouplingSeries
public import TiltedIsing.Impl.RG.ReferenceUVTorusBilinearFourier
public import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFSelectedCumulant
public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteCluster
import TiltedIsing.Impl.Reference.GMT17PureLocalProbeBridge
import all TiltedIsing.Impl.RG.O4ReferenceSourceCharge
import Mathlib.Tactic

/-! # Signed Fourier transport of the matching-scale S5 band

§5.7.1 [`sec:sharp-source-flow`]. The Fourier mode identification
keeps one separate chirality on each leg. The S5 minus generator maps
to the spatial black coordinate, with the sign and volume conversion
on that generator. The S5 plus generator maps to the spatial white
coordinate.
-/

public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock Grassmann

/-- The chirality convention of the spatial carrier. -/
@[expose] def o4SpatialChirality : ℤˣ ≃ Bool where
  toFun w := decide (w = 1)
  invFun p := if p then 1 else -1
  left_inv w := by
    rcases Int.units_eq_one_or w with rfl | rfl <;> decide
  right_inv p := by cases p <;> decide

/-- Identify the actual S5 modes with the spatial modes at period `s₀ L`. -/
@[expose] noncomputable def o4SpatialUVModeEquiv (D : AdaptedInfraredCutoffData)
    (N : ℕ) (L : ℝ) (hL : 0 < L) :
    Fin (irDim (o4UVRadius D N) L) ≃
      Fin (Fintype.card (ReferenceDensityTorusFieldMode
        (D.shell.dStar.val * L) (mul_pos D.shell.dStar.property hL) N)) :=
  ((irEquiv (o4UVRadius D N) L).symm.trans
    (Equiv.prodCongr
      (Equiv.subtypeEquiv (Equiv.refl (ℤ × ℤ)) (o4UVMode_mem_iff_retained D L hL N))
      o4SpatialChirality)).trans
    (Equiv.prodComm _ _ |>.trans
      (referenceDensityTorusFieldModeEquiv
        (D.shell.dStar.val * L) (mul_pos D.shell.dStar.property hL) N))

/-- The mode equivalence leaves the integer momentum unchanged and
translates the chirality label. -/
theorem o4SpatialUVModeEquiv_decode (D : AdaptedInfraredCutoffData)
    (N : ℕ) (L : ℝ) (hL : 0 < L) (i : Fin (irDim (o4UVRadius D N) L)) :
    let k := (irEquiv (o4UVRadius D N) L).symm i
    let j := referenceDensityTorusDecode (D.shell.dStar.val * L)
      (mul_pos D.shell.dStar.property hL) N (o4SpatialUVModeEquiv D N L hL i)
    j.1 = o4SpatialChirality k.2 ∧ j.2.val = k.1.val := by
  intro k j
  let e := referenceDensityTorusFieldModeEquiv
    (D.shell.dStar.val * L) (mul_pos D.shell.dStar.property hL) N
  let z : ReferenceDensityTorusFieldMode
      (D.shell.dStar.val * L) (mul_pos D.shell.dStar.property hL) N :=
    (o4SpatialChirality k.2, ⟨k.1.val, (o4UVMode_mem_iff_retained D L hL N _).mp k.1.property⟩)
  change (e.symm (e z)).1 = o4SpatialChirality k.2 ∧ (e.symm (e z)).2.val = k.1.val
  rw [Equiv.symm_apply_apply]
  exact ⟨rfl, rfl⟩

/-- The scale and sign on a black mode generator convert the actual
initial S5 covariance to the spatial cumulant convention. -/
theorem o4SpatialUVBand_pullback (D : AdaptedInfraredCutoffData)
    (hχ : D.shell.chi = honeycombShellCutoff) (N : ℕ) (L : ℝ) (hL : 0 < L) :
    let s := D.shell.dStar.val
    let E := o4SpatialUVModeEquiv D N L hL
    let C := -referenceUV_bandCovariance (s * L) (mul_pos D.shell.dStar.property hL) 0 N N
    (Matrix.of fun i j => (-((s : ℂ)^3)⁻¹) * C (E i) (E j)) =
      Matrix.diagonal (o4GaussianUVCovariance D N L) := by
  classical
  intro s E C
  have hs : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.shell.dStar.property.ne'
  ext i j
  by_cases h : i = j
  · subst j
    let k := (irEquiv (o4UVRadius D N) L).symm i
    let a := referenceDensityTorusDecode (s*L) (mul_pos D.shell.dStar.property hL) N (E i)
    have ha : a.1 = o4SpatialChirality k.2 ∧ a.2.val = k.1.val :=
      o4SpatialUVModeEquiv_decode D N L hL i
    simp only [Matrix.of_apply, C, Matrix.neg_apply, referenceUV_bandCovariance,
      Matrix.diagonal_apply_eq]
    change (-((s : ℂ)^3)⁻¹) * (-(((s*L : ℝ) : ℂ)^2 *
      (referenceDensityScalePropagator (s*L) N a.1 a.2.val -
        referenceDensityScalePropagator (s*L) 0 a.1 a.2.val))) = _
    have hcov := o4GaussianUVModeCovariance_eq_of_profile D hχ L hL N k.1.val a.1
    have hw : (if a.1 then 1 else -1 : ℤˣ) = k.2 := by
      rw [ha.1]
      exact o4SpatialChirality.left_inv k.2
    dsimp only at hcov
    rw [hw] at hcov
    rw [ha.2, hcov]
    change (-((s : ℂ)^3)⁻¹) * (-((s : ℂ)^3 * o4GaussianUVCovariance D N L i)) = _
    rw [neg_mul_neg, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hs), one_mul]
  · have he : E i ≠ E j := fun he => h (E.injective he)
    simp [C, referenceUV_bandCovariance, Matrix.diagonal_apply, h, he]

/-- The retained S5 generators are interleaved. This map reads them in
the separated black–white convention of the signed spatial expansion. -/
@[expose] noncomputable def o4ExternalColourMap (m : ℕ) :
    GeneratorSpace m →ₗ[ℂ] GeneratorSpace m :=
  (Pi.basisFun ℂ (Fin (2*m))).constr ℂ fun i =>
    let j : Fin m := ⟨i.val / 2, by have := i.isLt; omega⟩
    if i.val % 2 = 0 then blackVector j else whiteVector j

private theorem o4ExternalColourMap_phiPart {m : ℕ} (i : Fin m) (p : Bool) :
    o4ExternalColourMap m (phiPart (phiIdx i p)) =
      if p then whiteVector i else blackVector i := by
  have hi : (phiIdx i p).val < 2*m := inPhi i p
  unfold phiPart
  rw [dite_eq_left hi, ← Pi.basisFun_apply, o4ExternalColourMap, Module.Basis.constr_basis]
  cases p <;> simp [phiIdx, Nat.mul_add_div]

/-- A finite exterior change from the actual S5 coordinates to
separated Fourier coordinates. It evaluates to zero on integrated
generators before the slow/fast substitution. -/
@[expose] noncomputable def o4FourierExteriorMap {m n : ℕ}
    (B W : Fin m → Fin n → ℂ) : Alg m →ₐ[ℂ] Algebra n :=
  ExteriorAlgebra.map ((firstStepGaussianLinearGeneratorMap B W).comp
    ((o4ExternalColourMap m).comp phiGen))

private theorem o4FourierExteriorMap_phi {m n : ℕ}
    (B W : Fin m → Fin n → ℂ) (i : Fin m) (p : Bool) :
    o4FourierExteriorMap B W (phi p i) =
      if p then ∑ k, W i k • psiW k else ∑ k, B i k • psiB k := by
  simp only [o4FourierExteriorMap, phi, gen, ExteriorAlgebra.map_apply_ι,
    LinearMap.comp_apply, phiGen_single, o4ExternalColourMap_phiPart]
  cases p
  · simp only [Bool.false_eq_true, ↓reduceIte, firstStepGaussianLinearGeneratorMap_black,
      map_sum, map_smul]
    rfl
  · simp only [↓reduceIte, firstStepGaussianLinearGeneratorMap_white, map_sum, map_smul]
    rfl

private theorem phiGen_comp_phiEmbedGen (m : ℕ) :
    (phiGen (m := m)).comp phiEmbedGen = LinearMap.id := by
  apply (Pi.basisFun ℂ (Fin (2*m))).ext
  intro i
  rw [LinearMap.comp_apply, phiEmbedGen, Module.Basis.constr_basis, phiGen_single]
  have hi : (⟨i.val, by omega⟩ : Fin (4*m)).val < 2*m := i.isLt
  rw [phiPart, dite_eq_left hi, LinearMap.id_apply, Pi.basisFun_apply]

private theorem o4Fourier_split_shift {m n : ℕ} (B W : Fin m → Fin n → ℂ) :
    let G := firstStepGaussianLinearGeneratorMap B W
    let T := G.comp ((o4ExternalColourMap m).comp phiGen)
    (G.prodMap (G.comp (o4ExternalColourMap m))).comp
      ((LinearMap.prod xiGen phiGen).comp shiftGen) = LinearMap.prod T T := by
  intro G T
  apply (Pi.basisFun ℂ (Fin (4*m))).ext
  intro j
  rw [Pi.basisFun_apply]
  rcases gen_cases j with ⟨i, p, rfl⟩ | ⟨i, p, rfl⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, split_shift_phiIdx]
    simp only [LinearMap.prodMap_apply, LinearMap.prod_apply, Function.prod, LinearMap.comp_apply, T,
      phiGen_single, o4ExternalColourMap_phiPart]
  · have h := notInPhi i p
    have hshift : shiftGen (Pi.single (xiIdx i p) 1 : Gen m) = 0 := by
      rw [single_eq_basisFun, shiftGen, Module.Basis.constr_basis]
      exact dite_eq_right h
    have hslow : phiGen (Pi.single (xiIdx i p) 1 : Gen m) = 0 := by
      rw [phiGen_single, phiPart_of_le (Nat.le_of_not_gt h)]
    simp only [LinearMap.comp_apply, hshift, map_zero, LinearMap.prod_apply, Function.prod, T, hslow]
    rfl

/-- The signed spatial covariance commutes with the complete Wick step
under the indicated pullback. This compares powers and products of
vertices with all their exterior signs. -/
theorem o4FourierExteriorMap_partialWick {m n : ℕ}
    (B W : Fin m → Fin n → ℂ) (C : Matrix (Fin n) (Fin n) ℂ) (cov : Fin m → ℂ)
    (hC : (Matrix.of fun i j => ∑ a, ∑ b, B i a * C a b * W j b) = Matrix.diagonal cov)
    (X : Alg m) :
    o4FourierExteriorMap B W (partialWick cov (substitute X)) =
      externalCovarianceFunctional C (SiteCluster.diagSub n (o4FourierExteriorMap B W X)) := by
  let G := firstStepGaussianLinearGeneratorMap B W
  let R := (o4ExternalColourMap m)
  let t := G.comp R
  have he : (o4FourierExteriorMap B W).comp phiEmbed = ExteriorAlgebra.map t := by
    rw [o4FourierExteriorMap, phiEmbed, ExteriorAlgebra.map_comp_map,
      LinearMap.comp_assoc, LinearMap.comp_assoc, phiGen_comp_phiEmbedGen, LinearMap.comp_id]
  have hs : (ExteriorAlgebra.map (G.prodMap t)).comp (splitAlg.comp substitute) =
      (SiteCluster.diagSub n).comp (o4FourierExteriorMap B W) := by
    unfold splitAlg substitute SiteCluster.diagSub o4FourierExteriorMap
    simp only [ExteriorAlgebra.map_comp_map]
    rw [o4Fourier_split_shift B W]
    congr 1
  rw [partialWick_eq_external]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [← AlgHom.comp_apply (o4FourierExteriorMap B W), he, ← hC,
    ← externalCovarianceFunctional_colourLinear_naturality C B W t,
    ← AlgHom.comp_apply splitAlg, ← AlgHom.comp_apply (ExteriorAlgebra.map (G.prodMap t)), hs,
    AlgHom.comp_apply]

/-- The actual S5-to- map on the retained Fourier algebra. The
black generator carries `-s₀⁻³`, while the white generator is unchanged. -/
@[expose] noncomputable def o4SpatialUVExteriorMap (D : AdaptedInfraredCutoffData)
    (N : ℕ) (L : ℝ) (hL : 0 < L) :
    Alg (irDim (o4UVRadius D N) L) →ₐ[ℂ]
      Algebra (Fintype.card (ReferenceDensityTorusFieldMode
        (D.shell.dStar.val * L) (mul_pos D.shell.dStar.property hL) N)) :=
  let E := o4SpatialUVModeEquiv D N L hL
  let s : ℂ := D.shell.dStar.val
  o4FourierExteriorMap (fun i j => if E i = j then -(s^3)⁻¹ else 0)
    (fun i j => if E i = j then 1 else 0)

/-- On an S5 mode the change of variables only relabels its momentum
and chirality and applies the prescribed scalar on a minus field. -/
theorem o4SpatialUVExteriorMap_phi (D : AdaptedInfraredCutoffData)
    (N : ℕ) (L : ℝ) (hL : 0 < L) (i : Fin (irDim (o4UVRadius D N) L)) (p : Bool) :
    let j := o4SpatialUVModeEquiv D N L hL i
    o4SpatialUVExteriorMap D N L hL (phi p i) =
      if p then psiW j else (-(((D.shell.dStar.val : ℝ) : ℂ)^3)⁻¹) • psiB j := by
  classical
  intro j
  unfold o4SpatialUVExteriorMap
  rw [o4FourierExteriorMap_phi]
  cases p <;> simp only [Bool.false_eq_true, ↓reduceIte, ite_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, one_smul, j]

/-- Signed Wick transport on the common retained Fourier carrier at the
actual matching scale, before extracting any coefficient. -/
theorem o4SpatialUVExteriorMap_partialWick (D : AdaptedInfraredCutoffData)
    (hχ : D.shell.chi = honeycombShellCutoff) (N : ℕ) (L : ℝ) (hL : 0 < L)
    (X : Alg (irDim (o4UVRadius D N) L)) :
    let S := D.shell.dStar.val * L
    let C := -referenceUV_bandCovariance S (mul_pos D.shell.dStar.property hL) 0 N N
    let A := o4SpatialUVExteriorMap D N L hL
    A (partialWick (o4GaussianUVCovariance D N L) (substitute X)) =
      externalCovarianceFunctional C (SiteCluster.diagSub _ (A X)) := by
  classical
  intro S C A
  unfold A o4SpatialUVExteriorMap
  apply o4FourierExteriorMap_partialWick
  rw [← o4SpatialUVBand_pullback D hχ N L hL]
  ext i j
  simp only [Matrix.of_apply, ite_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, C, S]

end TiltedIsing.Impl.RG
