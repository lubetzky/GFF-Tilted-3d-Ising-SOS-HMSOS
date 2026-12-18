-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardCovariance
public import TiltedIsing.Impl.Reference.GMT20UVTreeComparison
public import TiltedIsing.Impl.RG.BulkFirstStepSlowGaussian
import all TiltedIsing.Impl.Reference.C3WardCovariance
import all TiltedIsing.Impl.Reference.GMT20UVTreeComparison
import all TiltedIsing.Impl.Reference.GMT20UVFourierProbes
import all TiltedIsing.Impl.Reference.GMT20UVRealVacuum
import TiltedIsing.Impl.RG.ReferenceLatticeUVNaturality
import Mathlib.Tactic

/-! # Adding the two finite native Gaussians before matching the Ward carrier

The proof of Proposition 5.50 [`thm:sharp-source-flow`]. The UV restriction keeps each retained
momentum and chirality, and the lower covariance is extended by zero
at addresses outside that carrier. The identity acts on every
insertion, including each of the two marked density products.
-/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem nativeVacuum_after_substitute {m : ℕ} (C : Fin m → ℂ) (X : Algebra m) :
    scalarPart (partialWick C (substitute
      (ExteriorAlgebra.map (gmt20NativeUVExternalGen m) X))) =
      gaussianCovarianceFunctional (Matrix.diagonal C) X := by
  let A := gmt20NativeUVExternalGen m
  have h := partialWick_vacuum_moment C (ExteriorAlgebra.map A X) 1
  simp only [pow_one] at h
  have hInv : (gmt20NativeUVBareColourMap m).comp (ExteriorAlgebra.map A) = AlgHom.id ℂ _ := by
    simp only [gmt20NativeUVBareColourMap, ExteriorAlgebra.map_comp_map]
    have hgen : (xiGen.comp shiftGen).comp A = LinearMap.id := by
      apply LinearMap.ext
      intro x
      exact congrArg Prod.fst (DFunLike.congr_fun (nativeUVExternal_split_add (m := m)) x)
    rw [hgen, ExteriorAlgebra.map_id]
  have hX : gmt20NativeUVBareColourMap m (ExteriorAlgebra.map A X) = X :=
    DFunLike.congr_fun hInv X
  rwa [hX] at h

private theorem nativePartialWick_after_substitute {m : ℕ} (C : Fin m → ℂ) (X : Algebra m) :
    partialWick C (substitute (ExteriorAlgebra.map (gmt20NativeUVExternalGen m) X)) =
      ExteriorAlgebra.map (gmt20NativeUVExternalGen m)
        (externalCovarianceFunctional (Matrix.diagonal C)
          (ExteriorAlgebra.map (diracFieldDiagonal m) X)) := by
  let A := gmt20NativeUVExternalGen m
  have hs : splitAlg (substitute (ExteriorAlgebra.map A X)) =
      ExteriorAlgebra.map (LinearMap.id.prodMap (phiGen.comp A))
        (ExteriorAlgebra.map (diracFieldDiagonal m) X) := by
    simp only [splitAlg, substitute, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    exact congrArg (fun f => ExteriorAlgebra.map f X) (nativeUVExternal_split_add (m := m))
  rw [partialWick_eq_external]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [hs, referenceLatticeUV_externalCovarianceFunctional_map_prodMap,
    ← AlgHom.comp_apply, phiEmbed, ExteriorAlgebra.map_comp_map, nativeUVExternal_embed]

private noncomputable def retainedAddress (b c L : ℝ)
    (i : Fin (irDim b L)) : Option (Fin (irDim c L)) :=
  let a := (irEquiv b L).symm i
  if h : a.1.val ∈ irModes c L then some (irEquiv c L (⟨a.1.val,h⟩,a.2)) else none

/-- The native restriction matrix on a common colour. Its entries are
one on the retained mode address and zero on the other addresses. -/
noncomputable def retainedMatrix (b c L : ℝ)
    (i : Fin (irDim b L)) (j : Fin (irDim c L)) : ℂ :=
  if retainedAddress b c L i = some j then 1 else 0

private theorem retainedMatrix_of_mem (b c L : ℝ) (i : Fin (irDim b L))
    (j : Fin (irDim c L)) (h : ((irEquiv b L).symm i).1.val ∈ irModes c L) :
    let a := (irEquiv b L).symm i
    retainedMatrix b c L i j = if irEquiv c L (⟨a.1.val,h⟩,a.2) = j then 1 else 0 := by
  simp only [retainedMatrix, retainedAddress, dite_eq_left h, Option.some.injEq]

private theorem retainedMatrix_of_not_mem (b c L : ℝ) (i : Fin (irDim b L))
    (j : Fin (irDim c L)) (h : ((irEquiv b L).symm i).1.val ∉ irModes c L) :
    retainedMatrix b c L i j = 0 := by
  simp only [retainedMatrix, retainedAddress, dite_eq_right h, reduceCtorEq, ite_false]

private theorem nativeRetained_colourMap (b c L : ℝ) :
    (nativeUVRestrictGen b c L).comp (gmt20NativeUVExternalGen (irDim b L)) =
      (gmt20NativeUVExternalGen (irDim c L)).comp
        (firstBulkColourLinearMap (retainedMatrix b c L) (retainedMatrix b c L)) := by
  classical
  have h (black : Bool) (i : Fin (irDim b L)) :
      (nativeUVRestrictGen b c L).comp (gmt20NativeUVExternalGen (irDim b L))
          (if black then blackVector i else whiteVector i) =
        (gmt20NativeUVExternalGen (irDim c L)).comp
          (firstBulkColourLinearMap (retainedMatrix b c L) (retainedMatrix b c L))
          (if black then blackVector i else whiteVector i) := by
    let a := (irEquiv b L).symm i
    have hi : irEquiv b L a = i := Equiv.apply_symm_apply _ _
    have hx := nativeUVRestrictGen_phi b c L a (!black)
    rw [hi] at hx
    simp only [LinearMap.comp_apply, nativeUVExternalGen_colour, hx]
    by_cases hm : a.1.val ∈ irModes c L
    · let e := irEquiv c L (⟨a.1.val,hm⟩,a.2)
      have hh (j : Fin (irDim c L)) : retainedMatrix b c L i j = if e = j then 1 else 0 := by
        exact retainedMatrix_of_mem b c L i j hm
      cases black <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true,
          hm, dite_true, firstBulkColourLinearMap_black, firstBulkColourLinearMap_white,
          hh, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, one_smul,
          nativeUVExternalGen_black, nativeUVExternalGen_white] <;> rfl
    · have hh (j : Fin (irDim c L)) : retainedMatrix b c L i j = 0 := by
        exact retainedMatrix_of_not_mem b c L i j hm
      cases black <;>
        simp [hm, firstBulkColourLinearMap_black, firstBulkColourLinearMap_white, hh]
  exact colourGen_ext (fun i => h true i) (fun i => h false i)

/-- Restricting the UV external fields and then integrating the
retained modes is the single Gaussian with the pulled-back covariance.
The polynomial is arbitrary on the original UV field carrier. -/
theorem packet7C3NativeGaussian_addition (b c L : ℝ)
    (UV : Fin (irDim b L) → ℂ) (IR : Fin (irDim c L) → ℂ) (X : Algebra (irDim b L)) :
    let A := ExteriorAlgebra.map (gmt20NativeUVExternalGen (irDim b L))
    let R := gmt20NativeRestrictModes b c L
    let M := retainedMatrix b c L
    scalarPart (partialWick IR (substitute (R (partialWick UV (substitute (A X)))))) =
      gaussianCovarianceFunctional
        (Matrix.diagonal UV + firstBulkColourPullback (Matrix.diagonal IR) M M) X := by
  intro A R M
  rw [nativePartialWick_after_substitute]
  have hR (Y : Algebra (irDim b L)) :
      R (A Y) = ExteriorAlgebra.map (gmt20NativeUVExternalGen (irDim c L))
        (ExteriorAlgebra.map (firstBulkColourLinearMap M M) Y) := by
    change ExteriorAlgebra.map (nativeUVRestrictGen b c L)
      (ExteriorAlgebra.map (gmt20NativeUVExternalGen (irDim b L)) Y) = _
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, nativeRetained_colourMap,
      ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
  rw [hR, nativeVacuum_after_substitute]
  rw [← referenceLatticeUV_externalCovarianceFunctional_map_prodMap,
    ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  have hmap : (LinearMap.id.prodMap (firstBulkColourLinearMap M M)).comp
      (diracFieldDiagonal (irDim b L)) = firstBulkFastSlowMap M M := by
    ext x <;> simp [diracFieldDiagonal, firstBulkFastSlowMap]
  rw [hmap, firstBulkGaussian_fastSlow_convolution]

private theorem retainedPullback_diagonal (G : AdaptedInfraredCutoffData) (b L : ℝ) :
    let c := packet7InitialRadius G
    let M := retainedMatrix b c L
    let C := packet7C3RetainedCovariance G L 0
    firstBulkColourPullback (Matrix.diagonal C) M M =
      Matrix.diagonal fun i =>
        let v := (irEquiv b L).symm i
        packet7C3WardRetainedModeCovariance G L v.1.val v.2 := by
  classical
  intro c M C
  ext i j
  let x := (irEquiv b L).symm i
  let y := (irEquiv b L).symm j
  by_cases hx : x.1.val ∈ irModes c L
  · let I := irEquiv c L (⟨x.1.val,hx⟩,x.2)
    have hMi (p : Fin (irDim c L)) : M i p = if I = p then 1 else 0 := by
      exact retainedMatrix_of_mem b c L i p hx
    by_cases hy : y.1.val ∈ irModes c L
    · let J := irEquiv c L (⟨y.1.val,hy⟩,y.2)
      have hMj (p : Fin (irDim c L)) : M j p = if J = p then 1 else 0 := by
        exact retainedMatrix_of_mem b c L j p hy
      have hEq : I = J ↔ i = j := by
        constructor
        · intro h
          apply (irEquiv b L).symm.injective
          have H := (irEquiv c L).injective h
          exact Prod.ext (Subtype.ext (congrArg (fun z : IRPair c L => z.1.val) H))
            (congrArg (fun z : IRPair c L => z.2) H)
        · rintro rfl
          rfl
      simp only [firstBulkColourPullback, hMi, hMj, ite_mul, mul_ite, zero_mul, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, one_mul, Matrix.diagonal_apply]
      change (if I = J then C J else 0) =
        if i = j then packet7C3WardRetainedModeCovariance G L x.1.val x.2 else 0
      by_cases hij : i = j
      · subst j
        have hm : x.1.val ∈ irModes (packet7InitialRadius G) L := hx
        simp only [show I = J from hEq.mpr rfl, ite_true, packet7C3WardRetainedModeCovariance,
          dite_eq_left hm]
        rfl
      · simp only [show I ≠ J from fun h => hij (hEq.mp h), hij, ite_false]
    · have hMj (p : Fin (irDim c L)) : M j p = 0 := by
        exact retainedMatrix_of_not_mem b c L j p hy
      have hij : i ≠ j := by
        intro h
        apply hy
        simpa only [x,y,h] using hx
      simp [firstBulkColourPullback, hMj, Matrix.diagonal_apply_ne _ hij]
  · have hMi (p : Fin (irDim c L)) : M i p = 0 := by
      exact retainedMatrix_of_not_mem b c L i p hx
    simp only [firstBulkColourPullback, hMi, zero_mul, Finset.sum_const_zero, Matrix.diagonal_apply]
    change 0 = if i = j then packet7C3WardRetainedModeCovariance G L x.1.val x.2 else 0
    have hm : x.1.val ∉ irModes (packet7InitialRadius G) L := hx
    simp only [packet7C3WardRetainedModeCovariance, dite_eq_right hm, ite_self]

/-- The two finite native integrations give a single diagonal Gaussian
on the original UV mode labels. The lower covariance is added on
retained labels and vanishes on every omitted label. -/
theorem packet7C3WardNativeGaussian_addition (G : AdaptedInfraredCutoffData)
    (L : ℝ) (N : ℤ) (X : Algebra (irDim (gmt20NativeUVRadius N) L)) :
    let b := gmt20NativeUVRadius N
    let c := packet7InitialRadius G
    let P := packet7C3Parameters G
    let A := ExteriorAlgebra.map (gmt20NativeUVExternalGen (irDim b L))
    let R := gmt20NativeRestrictModes b c L
    let UV := gmt20NativeUVCovariance P packet7C3UVProfile c L N
    let IR := packet7C3RetainedCovariance G L 0
    scalarPart (partialWick IR (substitute (R (partialWick UV (substitute (A X)))))) =
      gaussianCovarianceFunctional (Matrix.diagonal fun i =>
        let v := (irEquiv b L).symm i
        UV i + packet7C3WardRetainedModeCovariance G L v.1.val v.2) X := by
  intro b c P A R UV IR
  rw [packet7C3NativeGaussian_addition, retainedPullback_diagonal, Matrix.diagonal_add]

end TiltedIsing.Impl.Reference
