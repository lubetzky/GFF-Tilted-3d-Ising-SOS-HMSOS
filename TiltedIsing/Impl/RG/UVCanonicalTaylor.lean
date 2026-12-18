-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVPhysicalTaylor
public import TiltedIsing.Impl.RG.UVCanonicalPlaneWave
import TiltedIsing.Impl.Reference.C3WardTestedCumulant
import TiltedIsing.Impl.Reference.C3WardFiniteMoments
import TiltedIsing.Impl.RG.FirstSourcesRepeatedInputs
import Mathlib.Tactic

/-! # Physical finite-cutoff Taylor coefficients in canonical units -/

public section

open MeasureTheory
open scoped TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.RG.Weak51

open Classical

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The finite logarithmic coefficient at labelled plane waves
uses the canonical UV band and modes. The projected exterior fields
remain in their original physical units. -/
theorem packet9UV_physicalTaylor_eq_canonicalCumulant
    {m : ℕ} (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius D / 2) (hk : (2 : ℝ)^k ≤ packet7InitialRadius D / 2)
    [Fact (0 < (packet7InitialRadius D / 2)*L)]
    (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (hN : packet7InitialRadius D ≤ gmt20NativeUVRadius ((M : ℤ)+k+1))
    (htop : ∀ n, (packet7C3Parameters D).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius D / 2)*L) top M n)
    (w : Fin m → ℤˣ) (n : Fin m → ℤ × ℤ) (r : ℕ)
    {S : Finset (Fin (4 * irDim (packet7InitialRadius D) L))} (hS : S.Nonempty) :
    let s := packet7InitialRadius D / 2
    let T := s*L
    let hT := mul_pos hs hL
    let P := packet7C3Parameters D
    let N : ℤ := (M : ℤ)+k+1
    let b := gmt20NativeUVRadius N
    let c := packet7InitialRadius D
    let d := irDim b L
    let E := referenceDensityTorusFieldModeEquiv T hT (M+1)
    let e := ((irEquiv b L).symm.toEmbedding.trans
      (packet7C3_uvMode_topEmbedding s L hs hL k hk M)).trans E.toEmbedding
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let Q := (phiGen.comp (gmt20NativeUVExternalGen d)).comp (packet7C3SignedFieldProjection e a)
    let keep i := nativeUVC3TopCutoff T top M (referenceDensityTorusDecode T hT (M+1) i).2.val ≠ 0
    let K := -nativeUVC3TopBandCovariance T hT top 0 M
    let R := (gmt20NativeRestrictModes b c L).comp phiEmbed
    let J := fun i => packet8UVPlaneWave L (w i) (packet8UVTransfer D L (n i))
    let raw g t :=
      coordV2 S (gmt20NativeRestrictModes c c L
        (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian g J L N t))
    let V (i : Fin (m+r)) :=
      if hi : i.val < r then referenceDensityTorusInteraction T hT (M+1) 1
        (referenceUV_potentialFourier T (nativeUVTorusPotential T s hT hs))
      else
        let j : Fin m := ⟨i.val-r, by omega⟩
        ∫ z : ReferenceUVSquareTorus T, referenceUV_densityPhase T (-n j) z •
          referenceUV_densityOnTorus T hT (M+1) (decide (w j = 1)) z
    let p (i : Fin (m+r)) : ℂ :=
      if i.val < r then (P.discriminant : ℂ)⁻¹
      else (s : ℂ)*(L : ℂ)^2/((P.sqrtDisc : ℂ)*(T : ℂ)^2)
    taylorV2 r raw = ((r.factorial : ℂ) * (m.factorial : ℂ))⁻¹ *
      ((∏ i, p i) * (basis _).coord S (R (gaussianCovarianceJointCumulant K
        (fun i => referenceUV_externalSubstitution (Q.comp (packet7C3FourierMask keep)) (V i))))) := by
  classical
  intro s T hT P N b c d E e a Q keep K R J raw V p
  let C := Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
  let U (i : Fin (m+r)) :=
    if hi : i.val < r then gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L N
    else gmt20NativeProfileInsertion P packet7C3UVProfile L N (J ⟨i.val-r, by omega⟩)
  let B := gmt20NativeUVBareColourMap d
  let X (i : Fin (m+r)) := B (U i)
  let Mask := ExteriorAlgebra.map (packet7C3FourierMask keep)
  let A := ExteriorAlgebra.map (packet7C3SignedFieldEmbedding e a)
  have hU (i : Fin (m+r)) : ExteriorAlgebra.map (gmt20NativeUVExternalGen d) (X i) = U i := by
    by_cases hi : i.val < r
    · simpa only [X, U, dite_eq_left hi, B] using packet7C3_restore_uvVertex D 1 L N
    · let j : Fin m := ⟨i.val-r, by omega⟩
      have h := packet9UV_planeWaveInsertion_eq_freeWardTest D hL N (w j) (n j)
      change gmt20NativeProfileInsertion P packet7C3UVProfile L N (J j) = _ at h
      have hUi : U i = gmt20NativeProfileInsertion P packet7C3UVProfile L N (J j) := dite_eq_right hi
      rw [show X i = B (U i) from rfl, hUi, h]
      exact packet7C3_restore_testedDensity D 0 L N (w j) (fun q => if q = n j then 1 else 0)
  have hV (i : Fin (m+r)) : A (X i) = Mask (p i • V i) := by
    by_cases hi : i.val < r
    · have h := packet7C3_bareVertex_eq_maskedTorusInteraction D L hL k hs hk top M htop 1
      dsimp only at h
      rw [referenceDensityTorusInteraction_eq_smul, one_div] at h
      simpa only [X, U, V, p, B, A, Mask, keep, dite_eq_left hi, ite_eq_left hi] using h
    · let j : Fin m := ⟨i.val-r, by omega⟩
      have h := packet9UV_planeWaveInsertion_eq_canonical D hL k hs hk top M htop (w j) (n j)
      change A (B (gmt20NativeProfileInsertion P packet7C3UVProfile L N (J j))) = _ at h
      simpa only [X, U, V, p, dite_eq_right hi, ite_eq_right hi, map_smul, Mask, keep] using h
  have hc := packet7C3_uvJointCumulant_eq_canonicalProjection D L hL k hs hk top M htop X
  change R (gaussianCovarianceJointCumulant C
      (fun i => splitAlg (substitute (ExteriorAlgebra.map (gmt20NativeUVExternalGen d) (X i))))) =
    R (gaussianCovarianceJointCumulant K (fun i => referenceUV_externalSubstitution Q (A (X i)))) at hc
  simp_rw [hU, hV] at hc
  rw [packet7C3_topCumulant_map_fourierMask T hT top M hM Q (fun i => p i • V i)] at hc
  simp only [map_smul] at hc
  rw [← firstSourceCumulantMultilinear_gaussian K, MultilinearMap.map_smul_univ,
    firstSourceCumulantMultilinear_gaussian, map_smul] at hc
  have ht := packet9UV_physicalTaylor_eq_nativeCumulant D hL N hN J r hS
  change taylorV2 r raw = _ * (basis _).coord S (R (gaussianCovarianceJointCumulant C
    (fun i => splitAlg (substitute (U i))))) at ht
  rw [ht, hc, map_smul, smul_eq_mul]

end TiltedIsing.Impl.RG.Weak51
