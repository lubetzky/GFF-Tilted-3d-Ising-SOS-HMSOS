-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AnnularProjectedWeight
public import TiltedIsing.Impl.Reference.GMT20UVTreeComparison
import all TiltedIsing.Impl.Reference.GMT20UVTreeComparison
import TiltedIsing.Impl.Reference.GMT17PureLocalCumulantNaturality

/-! # Retained Fourier projection for the dilated marked cumulants -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

/-- The signed change of fields on old momentum slots embedded in a larger
Fourier carrier. The white and black fields have opposite signs. -/
@[expose] noncomputable def packet7C3SignedFieldEmbedding {m n : ℕ}
    (e : Fin m ↪ Fin n) (a : ℂ) : GeneratorSpace m →ₗ[ℂ] GeneratorSpace n :=
  firstStepGaussianLinearGeneratorMap
    (fun i j => if e i = j then -a else 0) (fun i j => if e i = j then a else 0)

/-- The inverse signed change on the embedded slots, zero on slots outside
the image. This map is used on external fields only. -/
@[expose] noncomputable def packet7C3SignedFieldProjection {m n : ℕ}
    (e : Fin m ↪ Fin n) (a : ℂ) : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m :=
  firstStepGaussianLinearGeneratorMap
    (fun j i => if e i = j then -a⁻¹ else 0) (fun j i => if e i = j then a⁻¹ else 0)

/-- The projection undoes the signed embedding on each of the two
generator colours. -/
theorem packet7C3SignedFieldProjection_comp {m n : ℕ} (e : Fin m ↪ Fin n) (a : ℂ)
    (ha : a ≠ 0) :
    (packet7C3SignedFieldProjection e a).comp (packet7C3SignedFieldEmbedding e a) =
      LinearMap.id := by
  apply colourGen_ext
  · intro i
    simp only [LinearMap.comp_apply, packet7C3SignedFieldProjection, packet7C3SignedFieldEmbedding,
      firstStepGaussianLinearGeneratorMap_black, ite_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, map_smul, e.injective.eq_iff, Finset.sum_ite_eq', smul_smul, neg_mul_neg,
      mul_inv_cancel₀ ha, one_smul, LinearMap.id_apply]
  · intro i
    simp only [LinearMap.comp_apply, packet7C3SignedFieldProjection, packet7C3SignedFieldEmbedding,
      firstStepGaussianLinearGeneratorMap_white, ite_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, map_smul, e.injective.eq_iff, Finset.sum_ite_eq', smul_smul,
      mul_inv_cancel₀ ha, one_smul, LinearMap.id_apply]

private theorem substitution_signedEmbedding {m n : ℕ}
    (e : Fin m ↪ Fin n) (a : ℂ) (ha : a ≠ 0) (X : Algebra m) :
    let F := packet7C3SignedFieldEmbedding e a
    let P := packet7C3SignedFieldProjection e a
    let Q := phiGen.comp (gmt20NativeUVExternalGen m)
    referenceUV_externalSubstitution (Q.comp P) (ExteriorAlgebra.map F X) =
      ExteriorAlgebra.map (F.prodMap Q) (ExteriorAlgebra.map (diracFieldDiagonal m) X) := by
  intro F P Q
  simp only [referenceUV_externalSubstitution, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  congr 2
  apply LinearMap.ext
  intro x
  have h : P (F x) = x :=
    DFunLike.congr_fun (packet7C3SignedFieldProjection_comp e a ha) x
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.inl_apply,
    LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add, diracFieldDiagonal,
    LinearMap.prod_apply, Function.prod, LinearMap.prodMap_apply, LinearMap.id_apply, h]

/-- Every finite marked cumulant can use the canonical signed fields on
the integrated and external slots simultaneously. The external
projection includes the inverse field change before restricting to the
native modes. This statement holds for any independently labelled inputs. -/
theorem packet7C3_uvJointCumulant_eq_canonicalProjection
    {I : Type*} [Fintype I] [LinearOrder I]
    (G : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius G / 2)
    (hk : (2 : ℝ)^k ≤ packet7InitialRadius G / 2)
    (top : NativeUVC3TopDilation) (M : ℕ)
    (htop : ∀ n, (packet7C3Parameters G).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius G / 2)*L) top M n)
    (X : I → Algebra (irDim (gmt20NativeUVRadius ((M : ℤ)+k+1)) L)) :
    let s := packet7InitialRadius G / 2
    let P := packet7C3Parameters G
    let N : ℤ := (M : ℤ)+k+1
    let T := s*L
    let b := gmt20NativeUVRadius N
    let c := packet7InitialRadius G
    let m := irDim b L
    let E := referenceDensityTorusFieldModeEquiv T (mul_pos hs hL) (M+1)
    let e := ((irEquiv b L).symm.toEmbedding.trans
      (packet7C3_uvMode_topEmbedding s L hs hL k hk M)).trans E.toEmbedding
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let F := packet7C3SignedFieldEmbedding e a
    let J := (phiGen.comp (gmt20NativeUVExternalGen m)).comp (packet7C3SignedFieldProjection e a)
    let D := -nativeUVC3TopBandCovariance T (mul_pos hs hL) top 0 M
    let C := Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
    let E₀ := (gmt20NativeRestrictModes b c L).comp phiEmbed
    E₀ (gaussianCovarianceJointCumulant C
      (fun i => splitAlg (substitute (ExteriorAlgebra.map (gmt20NativeUVExternalGen m) (X i))))) =
    E₀ (gaussianCovarianceJointCumulant D
      (fun i => referenceUV_externalSubstitution J (ExteriorAlgebra.map F (X i)))) := by
  intro s P N T b c m E e a F J D C E₀
  have ha : a ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (mul_pos (pow_pos hs _) P.sqrtDisc_pos)).ne')
  let Z i := splitAlg (substitute (ExteriorAlgebra.map (gmt20NativeUVExternalGen m) (X i)))
  have hZ (i : I) :
      ExteriorAlgebra.map (F.prodMap (LinearMap.id : GeneratorSpace m →ₗ[ℂ] _)) (Z i) =
        referenceUV_externalSubstitution J (ExteriorAlgebra.map F (X i)) := by
    have h (V : Algebra m) :
        splitAlg (substitute (ExteriorAlgebra.map (gmt20NativeUVExternalGen m) V)) =
          ExteriorAlgebra.map (LinearMap.id.prodMap (phiGen.comp (gmt20NativeUVExternalGen m)))
            (ExteriorAlgebra.map (diracFieldDiagonal m) V) := by
      simp only [splitAlg, substitute, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
      exact congrArg (fun f => ExteriorAlgebra.map f V) (nativeUVExternal_split_add (m := m))
    dsimp only [Z]
    rw [h, substitution_signedEmbedding e a ha]
    simp only [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    rfl
  change E₀ (gaussianCovarianceJointCumulant C Z) = _
  have hC := packet7C3_uvJointCumulant_eq_top_of_dilation G L hL k hs hk top M htop Z
  change gaussianCovarianceJointCumulant D
    (fun i => ExteriorAlgebra.map (F.prodMap (LinearMap.id : GeneratorSpace m →ₗ[ℂ] _)) (Z i)) =
      gaussianCovarianceJointCumulant C Z at hC
  simp_rw [hZ] at hC
  exact congrArg E₀ hC.symm

private theorem restore_activeMode (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (L : ℝ) (N : ℤ) (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
    let b := gmt20NativeUVRadius N
    let m := irDim b L
    let F := (ExteriorAlgebra.map (gmt20NativeUVExternalGen m)).comp (gmt20NativeUVBareColourMap m)
    let A := if χ.cutoff P L N n = 0 then 0 else phiMode b L p n w
    F A = A := by
  classical
  intro b m F A
  by_cases hcut : χ.cutoff P L N n = 0
  · simp only [A, hcut, ite_true, map_zero]
  · simp only [A, hcut, ite_false, phiMode]
    split_ifs
    · exact nativeUVExternal_restore_phi _ _
    · exact map_zero F

/-- The bare colour dictionary retains the actual point field, including
the C.3 mask, when it is returned to the two-block external generators. -/
theorem packet7C3_restore_pointField (G : AdaptedInfraredCutoffData)
    (L : ℝ) (N : ℤ) (p : Bool) (w : ℤˣ) (x : ℝ × ℝ) :
    let m := irDim (gmt20NativeUVRadius N) L
    let F := ExteriorAlgebra.map (gmt20NativeUVExternalGen m)
    F (gmt20NativeUVBareColourMap m (packet7C3PointField G L N p w x)) =
      packet7C3PointField G L N p w x := by
  intro m F
  change (F.comp (gmt20NativeUVBareColourMap m)) (packet7C3PointField G L N p w x) = _
  simp only [packet7C3PointField, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  have h := restore_activeMode (packet7C3Parameters G) packet7C3UVProfile L N p n w
  dsimp only at h
  by_cases hcut : packet7C3UVProfile.cutoff (packet7C3Parameters G) L N n = 0
  · simp only [hcut, ite_true, map_zero]
  · simp only [hcut, ite_false, map_smul] at h ⊢
    rw [h]

/-- The same dictionary returns the native quartic vertex with its
original multiplier and all four occurrence masks. -/
theorem packet7C3_restore_uvVertex (G : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (N : ℤ) :
    let m := irDim (gmt20NativeUVRadius N) L
    let F := ExteriorAlgebra.map (gmt20NativeUVExternalGen m)
    let V := gmt20NativeUVVertex (packet7C3Parameters G) packet7C3UVProfile packet7Gaussian g L N
    F (gmt20NativeUVBareColourMap m V) = V := by
  intro m F V
  change (F.comp (gmt20NativeUVBareColourMap m)) V = V
  have h (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
      let A := if packet7C3UVProfile.cutoff (packet7C3Parameters G) L N n = 0 then 0
        else phiMode (gmt20NativeUVRadius N) L p n w
      (F.comp (gmt20NativeUVBareColourMap m)) A = A :=
    restore_activeMode (packet7C3Parameters G) packet7C3UVProfile L N p n w
  dsimp only at h
  simp only [V, gmt20NativeUVVertex, map_smul, map_sum, map_mul, h]

end TiltedIsing.Impl.Reference
