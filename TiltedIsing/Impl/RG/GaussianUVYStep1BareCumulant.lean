-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVYStep1LogTaylor
public import TiltedIsing.Impl.Reference.NativeUVInputC3FormalBlocks
public import TiltedIsing.Impl.Reference.GMT20UVTreeComparison
public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteBridge
import TiltedIsing.Impl.Reference.C3WardNativeAddition
import all TiltedIsing.Impl.Reference.GMT20UVTreeComparison
import TiltedIsing.Impl.RG.ReferenceLatticeHigherAnnularFormalShell
import Mathlib.Tactic

@[expose] public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Reference.SiteCluster
open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.RG.Weak51 GMT20Parameters MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The bare mixed-log coupling coefficient is the scalar projection of the
Gaussian joint cumulant with `r` native vertices and two bare plane waves. -/
theorem packet8UVTwoDensity_iteratedDeriv_eq_bareGaussianCumulant
    (D : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L)
    (N : ℤ) (r : ℕ) (a b : ℤˣ) (n : ℤ × ℤ) :
  let P := packet7C3Parameters D
  let c := packet7InitialRadius D
  let q := packet8UVTransfer D L n
  let J := ![packet8UVPlaneWave L a (-q), packet8UVPlaneWave L b q]
  let V := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L N
  let H i := gmt20NativeProfileInsertion P packet7C3UVProfile L N (J i)
  let C := Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
  let d := irDim (gmt20NativeUVRadius N) L
  let restore := (ExteriorAlgebra.map (gmt20NativeUVExternalGen d)).comp
    (gmt20NativeUVBareColourMap d)
  let K := gaussianCovarianceJointCumulant C (fun i : Fin (r+2) =>
    splitAlg (substitute (restore (Fin.addCases (fun _ : Fin r => V) H i))))
  (r.factorial : ℂ)⁻¹ * iteratedDeriv r
      (fun u : ℂ => packet8UVTwoDensity D u L N a b n) 0 =
    ((L : ℂ)^2)⁻¹ * (r.factorial : ℂ)⁻¹ *
      scalarPart (gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L (phiEmbed K)) := by
  classical
  intro P c q J V H C d restore K
  let B := gmt20NativeUVBareColourMap d
  let A := gmt20NativeUVExternalGen d
  let Pext := phiGen.comp A
  have hV : Packet9ReferenceEven V := packet8UV_nativeVertex_even_local P 1 L N
  have hH (i : Fin 2) : Packet9ReferenceEven (H i) := by
    fin_cases i <;> simp [H, J, packet8UV_profileInsertion_even_local]
  have hbareEven {Y : Alg d} (hY : Packet9ReferenceEven Y) :
      parityMap (GeneratorSpace d) (B Y) = B Y := by
    change parityMap (GeneratorSpace d) (ExteriorAlgebra.map (xiGen.comp shiftGen) Y) = _
    have hmap : (parityMap (GeneratorSpace d)).comp
        (ExteriorAlgebra.map (xiGen.comp shiftGen)) =
        (ExteriorAlgebra.map (xiGen.comp shiftGen)).comp (parityMap (Gen d)) := by
      simp only [parityMap, ExteriorAlgebra.map_comp_map, LinearMap.neg_comp,
        LinearMap.comp_neg, LinearMap.id_comp, LinearMap.comp_id]
    rw [show parityMap (GeneratorSpace d) (ExteriorAlgebra.map (xiGen.comp shiftGen) Y) =
      ExteriorAlgebra.map (xiGen.comp shiftGen) (parityMap (Gen d) Y) from
        DFunLike.congr_fun hmap Y, hY]
    rfl
  have hBV : parityMap (GeneratorSpace d) (B V) = B V := hbareEven hV
  have hBH (i : Fin 2) : parityMap (GeneratorSpace d) (B (H i)) = B (H i) :=
    hbareEven (hH i)
  let X : Option (Fin 2) → Algebra.even d := fun i =>
    match i with
    | none => ⟨B V, (grassmannEven_iff_parityMap _).mpr hBV⟩
    | some j => ⟨B (H j), (grassmannEven_iff_parityMap _).mpr (hBH j)⟩
  let Xc : Option (Fin 2) → Subalgebra.center ℂ (Alg d) := fun i =>
    match i with
    | none => ⟨V, packet8UV_even_mem_center_local hV⟩
    | some j => ⟨H j, packet8UV_even_mem_center_local (hH j)⟩
  let Escalar := (gaussianCovarianceFunctional C).comp (Algebra.even d).val.toLinearMap
  let Zscalar := referenceUV_exponentialPartition Escalar X
  let Zcenter := packet8UVFormalCenterPartition D L N J
  have hXbare (i : Option (Fin 2)) : B (Xc i).val = (X i).val := by
    cases i with
    | none => rfl
    | some j => rfl
  have hZcenter : Zcenter = Zscalar := by
    apply MvPowerSeries.ext
    intro α
    let Bcenter := B.comp (Subalgebra.val (Subalgebra.center ℂ (Alg d)))
    let pEven : Algebra.even d :=
      ∏ i : Option (Fin 2), (((α i).factorial : ℂ)⁻¹) • X i ^ (α i)
    change gaussianCovarianceFunctional C
        (Bcenter (∏ i, (((α i).factorial : ℂ)⁻¹) • Xc i ^ (α i))) =
      gaussianCovarianceFunctional C pEven.val
    congr 1
    let fC (i : Option (Fin 2)) : Subalgebra.center ℂ (Alg d) :=
      (((α i).factorial : ℂ)⁻¹) • Xc i ^ (α i)
    let fE (i : Option (Fin 2)) : Algebra.even d :=
      (((α i).factorial : ℂ)⁻¹) • X i ^ (α i)
    let s := (Finset.univ : Finset (Option (Fin 2))).toList
    have hs : s.Nodup := by
      exact Finset.nodup_toList _
    have hsfin : s.toFinset = (Finset.univ : Finset (Option (Fin 2))) := by simp [s]
    have hCsum : (∏ i : Option (Fin 2), fC i) = (s.map fC).prod := by
      rw [← hsfin, ← List.prod_toFinset fC hs]
    have hEsum : (∏ i : Option (Fin 2), fE i) = (s.map fE).prod := by
      rw [← hsfin, ← List.prod_toFinset fE hs]
    have hFactors : s.map (Bcenter ∘ fC) = s.map (fun i => (fE i).val) := by
      apply List.map_congr_left
      intro i hi
      simp [fC, fE, Bcenter, hXbare]
    calc
      Bcenter (∏ i : Option (Fin 2), fC i) = Bcenter ((s.map fC).prod) :=
        congrArg Bcenter hCsum
      _ = (s.map (Bcenter ∘ fC)).prod := by
        rw [map_list_prod, List.map_map]
      _ = (s.map (fun i => (fE i).val)).prod := congrArg List.prod hFactors
      _ = ((s.map fE).prod).val := by
        change (s.map fun i => (fE i).val).prod =
          (Algebra.even d).val ((s.map fE).prod)
        rw [map_list_prod, List.map_map]
        rfl
      _ = (∏ i : Option (Fin 2), fE i).val := by
        rw [hEsum.symm]
  let F : Algebra.even d →ₐ[ℂ] GaussianExternalAlgebra d d :=
    (referenceUV_externalSubstitution Pext).comp (Algebra.even d).val
  have hF : ∀ x, parityMap _ (F x) = F x := by
    intro x
    change parityMap _ (referenceUV_externalSubstitution Pext (x : Algebra d)) = _
    rw [referenceUV_externalSubstitution_parityMap]
    exact congrArg (referenceUV_externalSubstitution Pext)
      ((grassmannEven_iff_parityMap _).mp x.property)
  have hE : packet7C3EvenExpectation C F hF =
      referenceLatticeEvenShellExpectation C Pext := by
    ext x
    rfl
  have hsplit (Y : Alg d) :
      referenceUV_externalSubstitution Pext (B Y) =
        splitAlg (substitute (restore Y)) := by
    have hlin : (LinearMap.prod xiGen phiGen).comp (shiftGen.comp A) =
        (LinearMap.inl ℂ (GeneratorSpace d) (GeneratorSpace d) +
          (LinearMap.inr ℂ (GeneratorSpace d) (GeneratorSpace d)).comp Pext) := by
      calc
        _ = (LinearMap.id.prodMap Pext).comp (diracFieldDiagonal d) := by
          simpa [Pext, A] using (nativeUVExternal_split_add (m := d))
        _ = _ := by
          apply LinearMap.ext
          intro x
          simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.inl_apply,
            LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add,
            diracFieldDiagonal, LinearMap.prod_apply, Function.prod,
            LinearMap.prodMap_apply, LinearMap.id_apply]
    have hmaps := congrArg (fun f => ExteriorAlgebra.map f (B Y)) hlin.symm
    change ExteriorAlgebra.map
        (LinearMap.inl ℂ (GeneratorSpace d) (GeneratorSpace d) +
          (LinearMap.inr ℂ (GeneratorSpace d) (GeneratorSpace d)).comp Pext) (B Y) =
      splitAlg (substitute (restore Y))
    calc
      _ = ExteriorAlgebra.map
          ((LinearMap.prod xiGen phiGen).comp (shiftGen.comp A)) (B Y) := hmaps
      _ = splitAlg (substitute (restore Y)) := by
        dsimp [splitAlg, substitute, restore]
        rw [← ExteriorAlgebra.map_comp_map, ← ExteriorAlgebra.map_comp_map]
        simp only [AlgHom.comp_apply]
        rfl
  have hsource :
      (fun i : Fin (r + 2) => F (Fin.addCases (fun _ : Fin r => X none)
        (fun j : Fin 2 => X (some j)) i)) =
      (fun i : Fin (r + 2) => splitAlg (substitute
        (restore (Fin.addCases (fun _ : Fin r => V) H i)))) := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa [F, X] using hsplit V
    · intro j
      simpa [F, X] using hsplit (H j)
  let α : Option (Fin 2) →₀ ℕ :=
    Finsupp.single none r + Finsupp.single (some 0) 1 + Finsupp.single (some 1) 1
  have hlog := packet7C3_exponentialPartition_log_twoMarks_eq_cumulant
    C F hF X r
  rw [hE, hsource] at hlog
  change (coeff α (referenceUV_formalSourceLog
      (referenceUV_exponentialPartition
        (referenceLatticeEvenShellExpectation C Pext) X))).val =
    (r.factorial : ℂ)⁻¹ • K at hlog
  have hTaylor := packet8UVTwoDensity_iteratedDeriv_eq_formalLogCoeff D L N a b n r
  rw [referenceUV_coeff_restrictedTwoSourceDerivative _
    (by decide : (0 : Fin 2) ≠ 1) r] at hTaylor
  have hScalarLog := referenceLatticeFormalSourceLog_scalar C Pext X α
  have hCumCoord :
      (monomialBasis d).coord ∅
        ((coeff α (referenceUV_formalSourceLog
          (referenceUV_exponentialPartition
            (referenceLatticeEvenShellExpectation C Pext) X)) : Algebra.even d) : Algebra d) =
        (r.factorial : ℂ)⁻¹ * (monomialBasis d).coord ∅ K := by
    have hc := congrArg (fun z : Algebra d => (monomialBasis d).coord ∅ z) hlog
    simpa [map_smul, smul_eq_mul] using hc
  have hRestrict : scalarPart (gmt20NativeRestrictModes
      (gmt20NativeUVRadius N) c L (phiEmbed K)) = (monomialBasis d).coord ∅ K := by
    rw [gmt20NativeRestrictModes_scalarPart, scalarPart_phiEmbed,
      TiltedIsing.Impl.Reference.SiteCluster.algebraMapInv_eq_coord_empty]
  calc
    _ = ((L : ℂ)^2)⁻¹ * coeff α (referenceUV_formalSourceLog Zcenter) := by
      simpa [α, Zcenter] using hTaylor
    _ = ((L : ℂ)^2)⁻¹ *
        (monomialBasis d).coord ∅
          ((coeff α (referenceUV_formalSourceLog
            (referenceUV_exponentialPartition
              (referenceLatticeEvenShellExpectation C Pext) X)) : Algebra.even d) : Algebra d) := by
      rw [hZcenter, hScalarLog]
    _ = ((L : ℂ)^2)⁻¹ * (r.factorial : ℂ)⁻¹ *
        (monomialBasis d).coord ∅ K := by rw [hCumCoord]; ring
    _ = ((L : ℂ)^2)⁻¹ * (r.factorial : ℂ)⁻¹ *
        scalarPart (gmt20NativeRestrictModes
          (gmt20NativeUVRadius N) c L (phiEmbed K)) := by rw [hRestrict]

end TiltedIsing.Impl.RG.Weak51

end
