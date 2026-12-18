-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardSpatialSource
public import TiltedIsing.Impl.Reference.C3AnnularSpatialCumulant
import TiltedIsing.Impl.Reference.C3WardFiniteMoments
import TiltedIsing.Impl.RG.FirstSourcesRepeatedInputs
import Mathlib.Tactic

/-! # The native Ward cumulant with independently periodized labels -/

public section

open MeasureTheory
open scoped TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

/-- At a fixed transported top cutoff, the original coupling vertices and
independently tested native density vertices have the same signed cumulant
as their spatial Fourier counterparts. The factors are separated by
label and the output retains the original native exterior projection. -/
theorem packet7C3WardTestedCumulant_eq_transported
    {r q : ℕ} (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius G / 2) (hk : (2 : ℝ)^k ≤ packet7InitialRadius G / 2)
    [Fact (0 < (packet7InitialRadius G / 2)*L)]
    (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (htop : ∀ n, (packet7C3Parameters G).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius G / 2)*L) top M n)
    (ω : Fin q → ℤˣ) (S : Fin q → Finset (ℤ × ℤ)) (a : Fin q → (ℤ × ℤ) → ℂ)
    (ha : ∀ i p, p ∉ S i → a i p = 0) :
    let s := packet7InitialRadius G / 2
    let P := packet7C3Parameters G
    let N : ℤ := (M : ℤ)+k+1
    let T := s*L
    let hT := mul_pos hs hL
    let b := gmt20NativeUVRadius N
    let c := packet7InitialRadius G
    let m := irDim b L
    let E := referenceDensityTorusFieldModeEquiv T hT (M+1)
    let e := ((irEquiv b L).symm.toEmbedding.trans
      (packet7C3_uvMode_topEmbedding s L hs hL k hk M)).trans E.toEmbedding
    let d : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let keep i := nativeUVC3TopCutoff T top M (referenceDensityTorusDecode T hT (M+1) i).2.val ≠ 0
    let J := ((phiGen.comp (gmt20NativeUVExternalGen m)).comp
      (packet7C3SignedFieldProjection e d)).comp (packet7C3FourierMask keep)
    let U : Fin (r+q) → Alg m :=
      Fin.addCases (fun _ => gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N)
        (fun i => packet7C3WardTestedDensity G g L N (ω i) (a i))
    let V : Fin (r+q) → Algebra (Fintype.card (ReferenceDensityTorusFieldMode T hT (M+1))) :=
      Fin.addCases (fun _ => referenceDensityTorusInteraction T hT (M+1) 1
        (referenceUV_potentialFourier T (nativeUVTorusPotential T s hT hs)))
        (fun i => ∫ z : ReferenceUVSquareTorus T, packet7C3WardSpatialProfile T (S i) (a i) z •
          referenceUV_densityOnTorus T hT (M+1) (decide (ω i = 1)) z)
    let A i := (s : ℂ) * (L : ℂ)^2 /
      ((P.sqrtDisc : ℂ) * (T : ℂ)^2 * packet7C3WardInitialDensity G g (ω i))
    let D := -nativeUVC3TopBandCovariance T hT top 0 M
    let C := Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
    let E₀ := (gmt20NativeRestrictModes b c L).comp phiEmbed
    E₀ (gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (U i)))) =
      ((g / (P.discriminant : ℂ))^r * ∏ i, A i) •
        E₀ (gaussianCovarianceJointCumulant D (fun i => referenceUV_externalSubstitution J (V i))) := by
  classical
  intro s P N T hT b c m E e d keep J U V A D C E₀
  let B := gmt20NativeUVBareColourMap m
  let R := ExteriorAlgebra.map (packet7C3FourierMask keep)
  let F := ExteriorAlgebra.map (packet7C3SignedFieldEmbedding e d)
  let Q := (phiGen.comp (gmt20NativeUVExternalGen m)).comp (packet7C3SignedFieldProjection e d)
  let X i := B (U i)
  have hU (i : Fin (r+q)) : ExteriorAlgebra.map (gmt20NativeUVExternalGen m) (X i) = U i := by
    refine Fin.addCases (motive := fun j =>
      ExteriorAlgebra.map (gmt20NativeUVExternalGen m) (X j) = U j) ?_ ?_ i
    · intro j
      simpa only [U, X, Fin.addCases_left] using packet7C3_restore_uvVertex G g L N
    · intro j
      simpa only [U, X, B, Fin.addCases_right] using
        packet7C3_restore_testedDensity G g L N (ω j) (a j)
  let p : Fin (r+q) → ℂ := Fin.addCases (fun _ => g / (P.discriminant : ℂ)) A
  have hV (i : Fin (r+q)) : F (X i) = R (p i • V i) := by
    refine Fin.addCases (motive := fun j => F (X j) = R (p j • V j)) ?_ ?_ i
    · intro j
      have h := packet7C3_bareVertex_eq_maskedTorusInteraction G L hL k hs hk top M htop g
      dsimp only at h
      rw [referenceDensityTorusInteraction_eq_smul] at h
      simpa only [U, V, X, p, Fin.addCases_left] using h
    · intro j
      have h := packet7C3WardTestedDensity_eq_transportedSpatial G L hL k hs hk top M htop
        g (ω j) (S j) (a j) (ha j)
      change F (B (packet7C3WardTestedDensity G g L N (ω j) (a j))) =
        A j • R (∫ z : ReferenceUVSquareTorus T, packet7C3WardSpatialProfile T (S j) (a j) z •
          referenceUV_densityOnTorus T hT (M+1) (decide (ω j = 1)) z) at h
      simpa only [U, V, X, p, Fin.addCases_right, map_smul] using h
  have h := packet7C3_uvJointCumulant_eq_canonicalProjection G L hL k hs hk top M htop X
  change E₀ (gaussianCovarianceJointCumulant C
      (fun i => splitAlg (substitute (ExteriorAlgebra.map (gmt20NativeUVExternalGen m) (X i))))) =
    E₀ (gaussianCovarianceJointCumulant D
      (fun i => referenceUV_externalSubstitution Q (F (X i)))) at h
  simp_rw [hU, hV] at h
  rw [h, packet7C3_topCumulant_map_fourierMask T hT top M hM Q (fun i => p i • V i)]
  simp only [map_smul]
  rw [← firstSourceCumulantMultilinear_gaussian D, MultilinearMap.map_smul_univ,
    firstSourceCumulantMultilinear_gaussian, map_smul, Fin.prod_univ_add]
  simp only [p, Fin.addCases_left, Fin.addCases_right, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  change ((g / (P.discriminant : ℂ))^r * ∏ i, A i) •
    E₀ (gaussianCovarianceJointCumulant D (fun i => referenceUV_externalSubstitution J (V i))) = _
  rfl

end TiltedIsing.Impl.Reference
