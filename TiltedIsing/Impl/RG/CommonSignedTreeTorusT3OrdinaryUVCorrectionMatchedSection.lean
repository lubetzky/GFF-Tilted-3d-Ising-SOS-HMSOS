-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionMatchedActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedQuarticSection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterFastImages
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVQuarticSection
import TiltedIsing.Impl.RG.GaussianPartialProjection

/-! # The common finite quartic section on lifted primitive sites -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Filter Grassmann Lozenge Transfer
open scoped FirstSourceGaussianBanach Topology

local notation "Q[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

noncomputable local instance matchedSectionRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance matchedSectionSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

/-- The covariance on the lifted generator map uses the original
white-row and black-column positions, even when their site labels
coincide. -/
@[expose] noncomputable def physicalT3MatchedSiteCovariance {T : RGTorusShape} {n : ℕ}
    (y : Fin 3 → ℂ) (o : Q[T] → HexCoord) (loc : HexVertex → Fin n)
    (C : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (Fintype.card Q[T])) (Fin (Fintype.card Q[T])) ℂ :=
  fun i j =>
    let u := o (rgBerezinCoordinateIndex T i)
    let v := o (rgBerezinCoordinateIndex T j)
    torusFirstTreesWhiteSiteGauge y u * C (loc (whiteVertex u)) (loc (blackVertex v)) *
      torusFirstTreesBlackSiteGauge y v

/-- With the moving bare fast covariance, the common site pullback is
the zero-period entry of the physical fast line. The full torus
covariance has the additional signed fast images. -/
theorem physicalT3_matchedSiteCovariance_eq_principalFast
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {n : ℕ} (o : Q[T] → HexCoord) (loc : HexVertex → Fin n) (s : Fin n → Pt)
    (hs : ∀ u : Q[T], ∀ b : Bool, s (loc (o u, b)) = torusFirstStepModeCoordinates (o u)) :
    let fast : Matrix (Fin n) (Fin n) ℂ := fun a b =>
      dressedSourceFastSpatialMatrixElement S.family S.member (s a - s b)
    physicalT3MatchedSiteCovariance y o loc fast = fun i j =>
      physicalTorusOuterFastImage S (o (rgBerezinCoordinateIndex T i))
        (o (rgBerezinCoordinateIndex T j)) 0 := by
  intro fast
  ext i j
  change torusFirstTreesWhiteSiteGauge y (o (rgBerezinCoordinateIndex T i)) *
    fast (loc (whiteVertex (o (rgBerezinCoordinateIndex T i))))
      (loc (blackVertex (o (rgBerezinCoordinateIndex T j)))) *
    torusFirstTreesBlackSiteGauge y (o (rgBerezinCoordinateIndex T j)) = _
  simp only [fast, whiteVertex, blackVertex, hs, physicalTorusOuterFastImage,
    ZeroMemClass.coe_zero, add_zero, AddChar.map_zero_eq_one, one_mul]
  ring

/-- A common lifted finite section reads the absorbed torus and
successive plane quartics with the same receiving map, at every mixed
ordinary and compensator coefficient. The torus covariance here is the
pullback of the specified section covariance. The input is any even germ
based at the unit, allowing products of distinct or repeated tags. -/
theorem physicalT3_matchedSection_taggedQuartic_eq
    {T : RGTorusShape} {ι : Type*} [Fintype ι] [DecidableEq ι] {n m d k : ℕ}
    (y : Fin 3 → ℂ) (o : Q[T] → HexCoord) (loc : HexVertex → Fin n)
    (fast : Matrix (Fin n) (Fin n) ℂ) (C J : Matrix (Fin m) (Fin m) ℂ)
    (b w : Fin n → Fin m → ℂ) (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (Z : (Option ι → ℂ) → Algebra (Fintype.card Q[T]))
    (hZ : ContinuousAt Z 0) (hZ₀ : Z 0 = 1)
    (hEven : ∀ᶠ t in 𝓝 0, GrassmannEven (Z t))
    (I : Finset (Fin (2*d))) (hI : I.card = 4) (tags : Fin k → Option ι) :
    let L := physicalT3MatchedPrimitiveLift y o loc
    let P t := ExteriorAlgebra.map L (Z t)
    let A (z : ℂ) := 1 + (z • J).transpose * C
    let B (z : ℂ) := 1 + C * (z • J).transpose
    let K z := C * (A z)⁻¹
    let site z := fast + Matrix.of (fun i j => ∑ u, ∑ v, b i u * K z u v * w j v)
    let receive z := (emit.comp (firstStepGaussianLinearGeneratorMap
      ((B z)⁻¹ : Matrix (Fin m) (Fin m) ℂ)
      ((A z).transpose⁻¹ : Matrix (Fin m) (Fin m) ℂ))).comp
        (firstStepGaussianLinearGeneratorMap b w)
    let torus (t : Option ι → ℂ) := physicalT3SectionConnectedCoord I
      (finiteVolumeShellMoment (physicalT3MatchedSiteCovariance y o loc (site (t none)))
        LinearMap.id ((receive (t none)).comp L) (Z t))
    let plane (t : Option ι → ℂ) := physicalT3SectionConnectedCoord I
      (physicalT3UnabsorbedSectionMoment fast C (t none • J) b w emit (P t))
    let factorial : ℂ := ∏ tag : Option ι,
      ((Finset.univ.filter (fun j => tags j = tag)).card.factorial : ℂ)
    factorial⁻¹ * iteratedFDeriv ℂ k torus 0 (fun j => Pi.single (tags j) 1) =
      factorial⁻¹ * iteratedFDeriv ℂ k plane 0 (fun j => Pi.single (tags j) 1) := by
  intro L P A B K site receive torus plane factorial
  let Zp t := physicalT3AbsorbedSectionMoment fast C (t none • J) b w emit (P t)
  have hT (t : Option ι → ℂ) : torus t = physicalT3SectionConnectedCoord I (Zp t) :=
    congrArg (physicalT3SectionConnectedCoord I)
      (physicalT3_matchedPrimitiveLift_sectionMoment y o loc (site (t none)) (receive (t none)) (Z t))
  have hP : ContinuousAt P 0 := by
    let F := (ExteriorAlgebra.map L).toLinearMap.toContinuousLinearMap
    exact F.continuous.continuousAt.comp hZ
  have hP₀ : P 0 = 1 := by simp [P, hZ₀]
  have hZp := physicalT3_absorbedSection_augmentation_ne_zero_near_of_based fast C J b w emit P hP hP₀
  have hdet : Continuous (fun t : Option ι → ℂ => (A (t none)).det) := by
    apply Continuous.matrix_det
    unfold A
    fun_prop
  have hA := hdet.continuousAt.eventually_ne (show (A ((0 : Option ι → ℂ) none)).det ≠ 0 by simp [A])
  have hAgreement : torus =ᶠ[𝓝 0] plane := by
    filter_upwards [hEven, hA, hZp] with t ht ha hz
    rw [hT t]
    have hc := checkpointQuarticSection fast C (t none • J) b w emit (P t)
      (grassmannEven_exteriorMap L ht) ha hz I hI
    exact hc.symm
  rw [(hAgreement.iteratedFDeriv ℂ k).eq_of_nhds]

end TiltedIsing.Impl.RG.Packet3
