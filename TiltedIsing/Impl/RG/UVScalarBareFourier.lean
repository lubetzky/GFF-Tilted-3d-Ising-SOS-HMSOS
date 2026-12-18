-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVCanonicalBareCumulant
public import TiltedIsing.Impl.RG.UVCanonicalPlaneWave
public import TiltedIsing.Impl.Reference.UVNativeFourierCumulant
import TiltedIsing.Impl.Reference.C3WardTestedCumulant
import TiltedIsing.Impl.Reference.C3WardFiniteMoments
import TiltedIsing.Impl.Reference.NativeUVInputScaleBounds
import TiltedIsing.Impl.RG.SharpTwoEdgeWardScaleZeroReadout
import TiltedIsing.Impl.RG.TorusFirstStepImageWindowRow
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import all TiltedIsing.Impl.Reference.GMT20UVConnectedLog
import Mathlib.Tactic

/-! # Physical scalar cumulants as pinned native UV Fourier tests -/

public section

open MeasureTheory
open scoped TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference Grassmann TwoBlock GMT20Parameters

/-- The scalar cumulant with source flags is the native marked Fourier
test with the physical coupling and density factors. Field restriction
has no effect on its scalar coordinate. -/
theorem packet9UV_nativeScalarCumulant_eq_pinnedFourier
    {r m : ℕ} [Nonempty (Fin (r+m))] (anchor : Fin m)
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius D / 2) (hk : (2 : ℝ)^k ≤ packet7InitialRadius D / 2)
    [Fact (0 < (packet7InitialRadius D / 2)*L)] (hT₁ : 1 ≤ (packet7InitialRadius D / 2)*L)
    (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (htop : ∀ n, (packet7C3Parameters D).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius D / 2)*L) top M n)
    (w : Fin m → ℤˣ) (n : Fin m → ℤ × ℤ) :
    let s := packet7InitialRadius D / 2
    let T := s*L
    let hT := mul_pos hs hL
    let P := packet7C3Parameters D
    let N : ℤ := (M : ℤ)+k+1
    let C := Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile
      (packet7InitialRadius D) L N)
    let J := fun i => packet8UVPlaneWave L (w i) (packet8UVTransfer D L (n i))
    let U (i : Fin (m+r)) := if hi : i.val < r then
      gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L N
      else gmt20NativeProfileInsertion P packet7C3UVProfile L N (J ⟨i.val-r, by omega⟩)
    let p (i : Fin (m+r)) : ℂ := if i.val < r then (P.discriminant : ℂ)⁻¹
      else (s : ℂ)*(L : ℂ)^2/((P.sqrtDisc : ℂ)*(T : ℂ)^2)
    let μ := nativeUVC3TopFullCoefficient (r := r) T hT (nativeUVTorusPotential T s hT hs)
      top 0 M (fun i => decide (w i = 1)) (Fin.elim0 : Fin 0 → Bool × Bool) (.inr anchor)
    ((r.factorial : ℂ) * (m.factorial : ℂ))⁻¹ *
      grassmannScalarPart _ (gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (U i)))) =
        (∏ i, p i) * ∫ᵛ y, (∏ i, referenceUV_sourceFourierTest T (n i) (y (.inr i)))
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  classical
  intro s T hT P N C J U p μ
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
  let V := nativeUVTorusPotential T s hT hs
  let A (i : Fin (m+r)) := if hi : i.val < r then
    referenceDensityTorusInteraction T hT (M+1) 1 (referenceUV_potentialFourier T V)
    else let j : Fin m := ⟨i.val-r, by omega⟩
      ∫ z : ReferenceUVSquareTorus T, referenceUV_densityPhase T (-n j) z •
        referenceUV_densityOnTorus T hT (M+1) (decide (w j = 1)) z
  let X (i : Fin (m+r)) := gmt20NativeUVBareColourMap d (U i)
  let Mask := ExteriorAlgebra.map (packet7C3FourierMask keep)
  let Emb := ExteriorAlgebra.map (packet7C3SignedFieldEmbedding e a)
  have hX (i : Fin (m+r)) : ExteriorAlgebra.map (gmt20NativeUVExternalGen d) (X i) = U i := by
    by_cases hi : i.val < r
    · simpa only [X, U, dite_eq_left hi] using packet7C3_restore_uvVertex D 1 L N
    · let j : Fin m := ⟨i.val-r, by omega⟩
      have h := packet9UV_planeWaveInsertion_eq_freeWardTest D hL N (w j) (n j)
      change gmt20NativeProfileInsertion P packet7C3UVProfile L N (J j) = _ at h
      rw [show X i = gmt20NativeUVBareColourMap d (U i) from rfl,
        show U i = gmt20NativeProfileInsertion P packet7C3UVProfile L N (J j) from dite_eq_right hi, h]
      exact packet7C3_restore_testedDensity D 0 L N (w j) (fun q => if q = n j then 1 else 0)
  have hA (i : Fin (m+r)) : Emb (X i) = Mask (p i • A i) := by
    by_cases hi : i.val < r
    · have h := packet7C3_bareVertex_eq_maskedTorusInteraction D L hL k hs hk top M htop 1
      dsimp only at h
      rw [referenceDensityTorusInteraction_eq_smul, one_div] at h
      simpa only [X, U, A, p, Emb, Mask, keep, V, dite_eq_left hi, ite_eq_left hi] using h
    · let j : Fin m := ⟨i.val-r, by omega⟩
      have h := packet9UV_planeWaveInsertion_eq_canonical D hL k hs hk top M htop (w j) (n j)
      change Emb (gmt20NativeUVBareColourMap d
        (gmt20NativeProfileInsertion P packet7C3UVProfile L N (J j))) = _ at h
      simpa only [X, U, A, p, dite_eq_right hi, ite_eq_right hi, map_smul, Mask, keep] using h
  have hc := packet7C3_uvJointCumulant_eq_canonicalProjection D L hL k hs hk top M htop X
  let R := (gmt20NativeRestrictModes b c L).comp phiEmbed
  change R (gaussianCovarianceJointCumulant C
      (fun i => splitAlg (substitute (ExteriorAlgebra.map (gmt20NativeUVExternalGen d) (X i))))) =
    R (gaussianCovarianceJointCumulant K (fun i => referenceUV_externalSubstitution Q (Emb (X i)))) at hc
  simp_rw [hX, hA] at hc
  rw [packet7C3_topCumulant_map_fourierMask T hT top M hM Q (fun i => p i • A i)] at hc
  simp only [map_smul] at hc
  rw [← firstSourceCumulantMultilinear_gaussian K, MultilinearMap.map_smul_univ,
    firstSourceCumulantMultilinear_gaussian, map_smul] at hc
  have hScalar := congrArg scalarPart hc
  have hAug {d' : ℕ} (Z : Algebra d') :
      ExteriorAlgebra.algebraMapInv Z = grassmannScalarPart d' Z :=
    (DFunLike.congr_fun (grassmannScalarPart_eq_augmentation d') Z).symm
  simp only [R, AlgHom.comp_apply, map_smul, scalarPart_restrictModes, scalarPart_phiEmbed,
    smul_eq_mul, hAug] at hScalar
  let Q' := Q.comp (packet7C3FourierMask keep)
  change grassmannScalarPart _ (gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (U i)))) =
    (∏ i, p i) * grassmannScalarPart _
      (gaussianCovarianceJointCumulant K (fun i => referenceUV_externalSubstitution Q' (A i))) at hScalar
  obtain ⟨_, _, _, _, _, _, hPot⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
  have hV := hPot T hT hT₁
  have hInput := packet9UV_canonicalCumulant_eq_bareSpatialCumulant (r := r) T hT (M+1)
    V hV.continuous hV.even (fun j => decide (w j = 1)) n K Q'
  change gaussianCovarianceJointCumulant K
      (fun i => referenceUV_externalSubstitution Q' (A i)) = _ at hInput
  rw [hInput] at hScalar
  simp_rw [referenceUV_externalSubstitution_eq_map_id Q'] at hScalar
  rw [gaussianCovarianceJointCumulant_externalMap, grassmannScalarPart_exteriorMap] at hScalar
  let empty : Finset (Fin (2*0)) := ∅
  have hFourier := nativeUVC3TopFullCoefficient_pair_fourier_eq_bareCumulant (r := r)
    T hT top 0 M (M+1) (by positivity) le_rfl V hV.continuous (fun j => decide (w j = 1))
    empty (.inr anchor) (by exact Fin.elim0) (by exact Fin.elim0) n
  dsimp only at hFourier
  simp only [empty, Finset.card_empty, Nat.factorial_zero, Nat.cast_one, one_mul] at hFourier
  conv at hFourier =>
    lhs
    pattern referenceUV_externalSubstitution _ _
    rw [referenceUV_externalSubstitution_eq_map_id]
  rw [gaussianCovarianceJointCumulant_externalMap] at hFourier
  change _ * grassmannScalarPart _ (ExteriorAlgebra.map _ _) = _ at hFourier
  rw [grassmannScalarPart_exteriorMap] at hFourier
  rw [hScalar, mul_left_comm]
  apply congrArg (fun z : ℂ => (∏ i, p i) * z)
  refine hFourier.trans ?_
  apply VectorMeasure.integral_congr_ae
  filter_upwards with y
  let f (i : Fin 0) : ℂ :=
    Complex.exp (referenceDensityTorusRawFourierPhase T
      (Fin.elim0 i : ReferenceDensityRetainedMode T hT (M+1)).val
      (if (Fin.elim0 i : Bool × Bool).2 then y (.inl i) else -y (.inl i)))
  change (∏ i, referenceUV_sourceFourierTest T (n i) (y (.inr i))) * (∏ i, f i) = _
  rw [Fin.prod_univ_zero, mul_one]

end TiltedIsing.Impl.RG.Weak51
