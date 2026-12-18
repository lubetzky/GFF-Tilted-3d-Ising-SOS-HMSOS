-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AnnularCanonicalVertex
import TiltedIsing.Impl.RG.FirstSourcesRepeatedInputs
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusTerminalMoments

/-! # Spatial Fourier vertices of the native marked UV cumulant -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

/-- The finite cumulant of the actual bare interaction and independently
labelled densities uses the unit-coupling spatial vertices at the
transported period and width. The coupling factor and density factor
are extracted once per label. The surviving Fourier generators use
the same partial projection for every label. -/
theorem packet7C3_uvDensityCumulant_eq_topSpatial
    {r q : ℕ} (G : AdaptedInfraredCutoffData) (g L : ℝ) (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius G / 2)
    (hk : (2 : ℝ)^k ≤ packet7InitialRadius G / 2)
    [Fact (0 < (packet7InitialRadius G / 2)*L)]
    (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (htop : ∀ n, (packet7C3Parameters G).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius G / 2)*L) top M n)
    (w : Fin q → ℤˣ) (x : Fin q → ℝ × ℝ) :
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
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let keep i := nativeUVC3TopCutoff T top M (referenceDensityTorusDecode T hT (M+1) i).2.val ≠ 0
    let J := (phiGen.comp (gmt20NativeUVExternalGen m)).comp (packet7C3SignedFieldProjection e a)
    let U : Fin (r+q) → Alg m :=
      Fin.addCases (fun _ => gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N)
        (fun i => packet7C3PointField G L N true (w i) (x i) *
          packet7C3PointField G L N false (w i) (x i))
    let V : Fin (r+q) → Algebra (Fintype.card (ReferenceDensityTorusFieldMode T hT (M+1))) :=
      Fin.addCases (fun _ => referenceDensityTorusInteraction T hT (M+1) 1
        (referenceUV_potentialFourier T (nativeUVTorusPotential T s hT hs)))
        (fun i => referenceUV_densityOnTorus T hT (M+1)
          (decide (w i = 1)) (referenceUV_toSquareTorus T (s • P.chartTranspose (x i))))
    let D := -nativeUVC3TopBandCovariance T hT top 0 M
    let C := Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
    let E₀ := (gmt20NativeRestrictModes b c L).comp phiEmbed
    E₀ (gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (U i)))) =
      (((g : ℂ) / (P.discriminant : ℂ))^r * ((s : ℂ) / (P.sqrtDisc : ℂ))^q) •
        E₀ (gaussianCovarianceJointCumulant D
          (fun i => referenceUV_externalSubstitution (J.comp (packet7C3FourierMask keep)) (V i))) := by
  intro s P N T hT b c m E e a keep J U V D C E₀
  let X i := gmt20NativeUVBareColourMap m (U i)
  have hU (i : Fin (r+q)) : ExteriorAlgebra.map (gmt20NativeUVExternalGen m) (X i) = U i := by
    refine Fin.addCases (motive := fun j =>
      ExteriorAlgebra.map (gmt20NativeUVExternalGen m) (X j) = U j) ?_ ?_ i
    · intro j
      simpa only [U, X, Fin.addCases_left] using packet7C3_restore_uvVertex G g L N
    · intro j
      simp only [U, X, Fin.addCases_right, map_mul]
      exact congrArg₂ (· * ·) (packet7C3_restore_pointField G L N true (w j) (x j))
        (packet7C3_restore_pointField G L N false (w j) (x j))
  let g₀ := (g : ℂ) / (P.discriminant : ℂ)
  let d₀ := (s : ℂ) / (P.sqrtDisc : ℂ)
  let a₀ : Fin (r+q) → ℂ := Fin.addCases (fun _ => g₀) (fun _ => d₀)
  let V' i := a₀ i • V i
  have hV (i : Fin (r+q)) :
      ExteriorAlgebra.map (packet7C3SignedFieldEmbedding e a) (X i) =
        ExteriorAlgebra.map (packet7C3FourierMask keep) (V' i) := by
    refine Fin.addCases (motive := fun j =>
      ExteriorAlgebra.map (packet7C3SignedFieldEmbedding e a) (X j) =
        ExteriorAlgebra.map (packet7C3FourierMask keep) (V' j)) ?_ ?_ i
    · intro j
      have h := packet7C3_bareVertex_eq_maskedTorusInteraction G L hL k hs hk top M htop g
      dsimp only at h
      rw [referenceDensityTorusInteraction_eq_smul] at h
      simpa only [U, V', V, X, a₀, Fin.addCases_left] using h
    · intro j
      simpa only [U, V', V, X, a₀, Fin.addCases_right, map_smul] using
        packet7C3_bareDensity_eq_maskedTorusDensity G L hL k hs hk top M htop (w j) (x j)
  have h := packet7C3_uvJointCumulant_eq_canonicalProjection G L hL k hs hk top M htop X
  change E₀ (gaussianCovarianceJointCumulant C
    (fun i => splitAlg (substitute (ExteriorAlgebra.map (gmt20NativeUVExternalGen m) (X i))))) =
      E₀ (gaussianCovarianceJointCumulant D
        (fun i => referenceUV_externalSubstitution J (ExteriorAlgebra.map (packet7C3SignedFieldEmbedding e a) (X i)))) at h
  simp_rw [hU, hV] at h
  rw [h, packet7C3_topCumulant_map_fourierMask T hT top M hM J V']
  let Z i := referenceUV_externalSubstitution (J.comp (packet7C3FourierMask keep)) (V i)
  have hZ (i : Fin (r+q)) :
      referenceUV_externalSubstitution (J.comp (packet7C3FourierMask keep)) (V' i) = a₀ i • Z i :=
    map_smul _ _ _
  change E₀ (gaussianCovarianceJointCumulant D
    (fun i => referenceUV_externalSubstitution (J.comp (packet7C3FourierMask keep)) (V' i))) =
      (g₀^r * d₀^q) • E₀ (gaussianCovarianceJointCumulant D Z)
  rw [funext hZ, ← firstSourceCumulantMultilinear_gaussian D (fun i => a₀ i • Z i),
    ← firstSourceCumulantMultilinear_gaussian D Z, MultilinearMap.map_smul_univ, map_smul, Fin.prod_univ_add]
  have hl (j : Fin r) : a₀ (Fin.castAdd q j) = g₀ := Fin.addCases_left j
  have hr (j : Fin q) : a₀ (Fin.natAdd r j) = d₀ := Fin.addCases_right j
  simp only [hl, hr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end TiltedIsing.Impl.Reference
