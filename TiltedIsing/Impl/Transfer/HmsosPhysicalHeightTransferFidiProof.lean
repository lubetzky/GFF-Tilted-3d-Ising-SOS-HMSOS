-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferStatement
public import TiltedIsing.Impl.Transfer.HmsosDiagonalFrozenPairingPalmLimit
public import TiltedIsing.Impl.Transfer.HmsosFiniteVectorScalarSlutsky
public import TiltedIsing.Impl.Transfer.HmsosPhysicalHeightTransferPullback
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeReferenceCoordinateProposition
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmReferenceLaw
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmSlopes
import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeFrozenPairingL1

import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Tactic

/-! # Finite-dimensional physical height transfer

This module proves the finite-test form of Proposition 6.6 [`prop:physical-height-transfer`]. Its diagonal
random variables are the frozen scalar cell pairings. Interpolation and coordinate-change
errors are compared as real scalar variables before the finite-vector Slutsky step, so the
interpolation residual never needs a pointwise realization of an L²-valued integral
(the proof of Theorem 5.58 [`thm:dimer-height-gff`]; §6.1 [`sec:quantitative-coordinate-change`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology ProbabilityTheory
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Lozenge
open scoped ContDiff ENNReal NNReal

/-- The continuous linear form of the product-coordinate identification already used by the
frozen pairing. -/
noncomputable def hmsosPhysicalProductCoordinateEquiv :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] DiagonalPoint :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

/-- A physical test written in the product coordinates used by the diagonal chart. -/
noncomputable def hmsosPhysicalTestInDiagonalCoordinates
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) : DiagonalPoint → ℝ :=
  fun t => f ((hmsosPhysicalProductCoordinateEquiv).symm t)

/-- Pulling a physical test back through the reference chart, in diagonal coordinates. -/
noncomputable def hmsosDiagonalPullbackTest
    (L : StationaryErgodicLozengeLaw)
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) : DiagonalPoint → ℝ :=
  fun t => f (A ((hmsosPhysicalProductCoordinateEquiv).symm t))

/-- The product measurable equivalence in the cell API is the underlying map of the continuous
linear coordinate equivalence. -/
theorem hmsosPhysicalProductCoordinateEquiv_apply (x : EuclideanSpace ℝ (Fin 2)) :
    coordinateChangeEuclideanProductMeasurableEquiv x =
      hmsosPhysicalProductCoordinateEquiv x := by
  simp [coordinateChangeEuclideanProductMeasurableEquiv,
    hmsosPhysicalProductCoordinateEquiv, EuclideanSpace.equiv]

/-- The affine chart's linear part is the source coordinate map `A`, in the product
identification used by the frozen tests. -/
theorem hmsosPhysicalProductCoordinateEquiv_linearBase
    (L : StationaryErgodicLozengeLaw)
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hA : HmsosPhysicalCoordinateMap L A) (t : DiagonalPoint) :
    coordinateChangeLinearBase (coordinateChangeAlpha L) t =
      hmsosPhysicalProductCoordinateEquiv (A
        ((hmsosPhysicalProductCoordinateEquiv).symm t)) := by
  have h0 := hA ((hmsosPhysicalProductCoordinateEquiv).symm t) 0
  have h1 := hA ((hmsosPhysicalProductCoordinateEquiv).symm t) 1
  rcases t with ⟨t₁, t₂⟩
  apply Prod.ext
  · change t₁ - (lozengeOrientationDensity L 0 * t₁ +
      lozengeOrientationDensity L 1 * t₂) = _
    simpa [hmsosPhysicalProductCoordinateEquiv, EuclideanSpace.equiv] using h0.symm
  · change t₂ - (lozengeOrientationDensity L 0 * t₁ +
      lozengeOrientationDensity L 1 * t₂) = _
    simpa [hmsosPhysicalProductCoordinateEquiv, EuclideanSpace.equiv] using h1.symm

/-- The diagonal test corresponding to a physical test is exactly its pullback by `A` when
converted back to the frozen Euclidean coordinates. -/
theorem hmsosDiagonalPullbackTest_product
    (L : StationaryErgodicLozengeLaw)
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hA : HmsosPhysicalCoordinateMap L A)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    coordinateChangeProductTest (hmsosDiagonalPullbackTest L A f) =
      fun x => f (A x) := by
  funext x
  unfold coordinateChangeProductTest hmsosDiagonalPullbackTest
  rw [hmsosPhysicalProductCoordinateEquiv_apply]
  exact congrArg f (congrArg A
    (hmsosPhysicalProductCoordinateEquiv.symm_apply_apply x))

/-- The diagonal pullback of a smooth compactly supported zero-mean physical test is again an
admissible diagonal test. The product-coordinate identification is volume preserving. -/
theorem hmsosDiagonalPullbackTest_admissible
    (L : StationaryErgodicLozengeLaw)
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hcompact : HasCompactSupport f) (hzero : ∫ x, f x = 0) :
    ContDiff ℝ ∞ (hmsosDiagonalPullbackTest L A f) ∧
      HasCompactSupport (hmsosDiagonalPullbackTest L A f) ∧
      ∫ t, hmsosDiagonalPullbackTest L A f t = 0 := by
  let e := hmsosPhysicalProductCoordinateEquiv
  let fA : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => f (A x)
  have hfA : ContDiff ℝ ∞ fA := by
    dsimp [fA]
    exact ContDiff.comp_continuousLinearMap (f := f) (g := A.toContinuousLinearMap) hf
  have hcompactA : HasCompactSupport fA := by
    dsimp [fA]
    exact hcompact.comp_homeomorph A.toContinuousLinearEquiv.toHomeomorph
  have hzeroA : ∫ x, fA x = 0 := by
    dsimp [fA]
    let f₀ : HmsosSmoothTest := ⟨f, hf, hcompact⟩
    change ∫ x, (hmsosPullbackSmoothTest A f₀).1 x = 0
    exact hmsosPullbackSmoothTest_integral_zero A ⟨f₀, hzero⟩
  have hcont : ContDiff ℝ ∞ (fun t : DiagonalPoint => fA (e.symm t)) := by
    exact ContDiff.comp_continuousLinearMap (f := fA)
      (g := e.symm.toContinuousLinearMap) hfA
  have hcompact' : HasCompactSupport (fun t : DiagonalPoint => fA (e.symm t)) :=
    hcompactA.comp_homeomorph e.symm.toContinuousLinearEquiv.toHomeomorph
  have hzero' : ∫ t : DiagonalPoint, fA (e.symm t) = 0 := by
    have heq : (coordinateChangeEuclideanProductMeasurableEquiv.symm :
        DiagonalPoint → EuclideanSpace ℝ (Fin 2)) = e.symm := by
      funext t
      apply e.injective
      rw [← hmsosPhysicalProductCoordinateEquiv_apply
        (x := coordinateChangeEuclideanProductMeasurableEquiv.symm t)]
      simp
    rw [← hzeroA, ← heq]
    exact coordinateChangeEuclideanProduct_measurePreserving.symm.integral_comp
      coordinateChangeEuclideanProductMeasurableEquiv.symm.measurableEmbedding fA
  have htest : hmsosDiagonalPullbackTest L A f = fun t => fA (e.symm t) := by
    funext t
    rfl
  exact ⟨htest ▸ hcont, htest ▸ hcompact', htest ▸ hzero'⟩

/-- A physical smooth compactly supported zero-mean test, expressed in the product coordinates
accepted by the source coordinate-change event. -/
theorem hmsosPhysicalTestInDiagonalCoordinates_admissible
    (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hcompact : HasCompactSupport f) (hzero : ∫ x, f x = 0) :
    ContDiff ℝ ∞ (hmsosPhysicalTestInDiagonalCoordinates f) ∧
      HasCompactSupport (hmsosPhysicalTestInDiagonalCoordinates f) ∧
      ∫ t, hmsosPhysicalTestInDiagonalCoordinates f t = 0 := by
  let e := hmsosPhysicalProductCoordinateEquiv
  have hcont : ContDiff ℝ ∞ (fun t : DiagonalPoint => f (e.symm t)) := by
    exact ContDiff.comp_continuousLinearMap (f := f)
      (g := e.symm.toContinuousLinearMap) hf
  have hcompact' : HasCompactSupport (fun t : DiagonalPoint => f (e.symm t)) :=
    hcompact.comp_homeomorph e.symm.toContinuousLinearEquiv.toHomeomorph
  have hzero' : ∫ t : DiagonalPoint, f (e.symm t) = 0 := by
    have heq : (coordinateChangeEuclideanProductMeasurableEquiv.symm :
        DiagonalPoint → EuclideanSpace ℝ (Fin 2)) = e.symm := by
      funext t
      apply e.injective
      rw [← hmsosPhysicalProductCoordinateEquiv_apply
        (x := coordinateChangeEuclideanProductMeasurableEquiv.symm t)]
      simp
    rw [← hzero, ← heq]
    exact coordinateChangeEuclideanProduct_measurePreserving.symm.integral_comp
      coordinateChangeEuclideanProductMeasurableEquiv.symm.measurableEmbedding f
  have htest : hmsosPhysicalTestInDiagonalCoordinates f = fun t => f (e.symm t) := by
    funext t
    rfl
  exact ⟨htest ▸ hcont, htest ▸ hcompact', htest ▸ hzero'⟩

/-- A frozen pairing against a compactly supported test is a finite sum of measurable field
coordinates. -/
private theorem hmsosTestPairing_measurable_fidi
    (μ : Measure (ℤ × ℤ → ℤ)) (k : ℕ+)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (S : Finset (ℤ × ℤ))
    (hzero : ∀ x, x ∉ S →
      ∫ u in coordinateChangeFrozenEuclideanCell k x, f u = 0) :
    Measurable (fun h : ℤ × ℤ → ℤ => TiltedIsing.testPairing μ k f h) := by
  classical
  have hfinite (h : ℤ × ℤ → ℤ) : TiltedIsing.testPairing μ k f h =
      ∑ x ∈ S, ((h x : ℝ) - ∫ g, (g x : ℝ) ∂μ) *
        ∫ u in coordinateChangeFrozenEuclideanCell k x, f u := by
    unfold TiltedIsing.testPairing
    rw [tsum_eq_sum (s := S) (fun x hx => by
      have hz : ∫ u in coordinateChangeFrozenEuclideanCell k x, f u = 0 := by
        simpa [coordinateChangeFrozenEuclideanCell] using hzero x hx
      simp only [coordinateChangeFrozenEuclideanCell] at hz
      rw [hz]
      simp)]
    apply Finset.sum_congr rfl
    intro x hx
    rfl
  rw [show (fun h : ℤ × ℤ → ℤ => TiltedIsing.testPairing μ k f h) =
      fun h => ∑ x ∈ S, ((h x : ℝ) - ∫ g, (g x : ℝ) ∂μ) *
        ∫ u in coordinateChangeFrozenEuclideanCell k x, f u from by
        funext h
        exact hfinite h]
  apply Finset.measurable_sum
  intro x hx
  exact (((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
    (measurable_pi_apply x)).sub_const _).mul_const _

/-- The realization-wise continuum interpolation pairing is measurable in the matching. The
integral is an ordinary scalar parameter integral of the jointly measurable, locally bounded
surface height. -/
private theorem hmsosDiagonalSurfaceInterpolationPairing_measurable
    (L : StationaryErgodicLozengeLaw) (F : DiagonalPoint → ℝ)
    (hF : Continuous F) (k : ℝ) :
    Measurable (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
      hmsosDiagonalSurfaceInterpolationPairing L M F k) := by
  have hG : Measurable (fun p : DiagonalPoint × TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
      quantitativeCoordinateChangeG L p.2 p.1) := by
    change Measurable (Function.uncurry
      (fun t : DiagonalPoint => fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
        quantitativeCoordinateChangeG L M t))
    apply measurable_uncurry_of_continuous_of_measurable
    · intro M
      exact ((diagonalLiftHeight_continuous_forVolume M).add
        (continuous_const.mul continuous_fst)).add
        (continuous_const.mul continuous_snd)
    · intro t
      unfold quantitativeCoordinateChangeG
      exact (diagonalLiftHeight_measurable t).add_const _ |>.add_const _
  have hjoint : Measurable (fun p : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching × DiagonalPoint =>
      quantitativeCoordinateChangeG L p.1 p.2 * F (coordinateChangeRescale k p.2)) := by
    have hrescale : Continuous (coordinateChangeRescale k) := by
      unfold coordinateChangeRescale
      fun_prop
    exact (hG.comp measurable_swap).mul
      (hF.measurable.comp
        (hrescale.measurable.comp measurable_snd))
  have hint : StronglyMeasurable
      (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
      ∫ t : DiagonalPoint,
        quantitativeCoordinateChangeG L M t * F (coordinateChangeRescale k t)) :=
    hjoint.stronglyMeasurable.integral_prod_right'
  unfold hmsosDiagonalSurfaceInterpolationPairing
  exact measurable_const.mul hint.measurable

/-! ### Exact diagonal chart identity -/

/-- The chart's diagonal integral of a physical test is exactly the continuum diagonal surface
pairing with the pulled-back test. This is the unapproximated identity `X_k(F∘A)` in
§6.1 [`sec:quantitative-coordinate-change`]. -/
theorem hmsosReferenceIntegral_eq_diagonalSurfaceInterpolationPairing
    (L : StationaryErgodicLozengeLaw)
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (F : DiagonalPoint → ℝ) (k : ℝ) :
    coordinateChangeReferenceIntegral M (coordinateChangeAlpha L) F k =
      hmsosDiagonalSurfaceInterpolationPairing L M
        (fun t => F (coordinateChangeLinearBase (coordinateChangeAlpha L) t)) k := by
  have hlinear (t : DiagonalPoint) :
      coordinateChangeLinearBase (coordinateChangeAlpha L)
          (coordinateChangeRescale k t) =
        coordinateChangeRescale k
          (coordinateChangeLinearBase (coordinateChangeAlpha L) t) := by
    rcases t with ⟨t₁, t₂⟩
    apply Prod.ext <;>
      simp [coordinateChangeLinearBase, coordinateChangeRescale,
        coordinateChangeAlpha] <;> ring
  have hlinear' (t : DiagonalPoint) :
      coordinateChangeLinearBase
          (lozengeOrientationDensity L 0, lozengeOrientationDensity L 1)
          (coordinateChangeRescale k t) =
        coordinateChangeRescale k
          (coordinateChangeLinearBase
            (lozengeOrientationDensity L 0, lozengeOrientationDensity L 1) t) := by
    simpa [coordinateChangeAlpha] using hlinear t
  unfold coordinateChangeReferenceIntegral hmsosDiagonalSurfaceInterpolationPairing
  congr 2
  funext t
  simp only [quantitativeCoordinateChangeG, coordinateChangeAlpha]
  rw [hlinear' t]

/-- Every compactly supported diagonal test has an integer radius for its support-derived cell
cover. -/
theorem hmsosDiagonalTest_exists_supportNatRadius
    (F : DiagonalPoint → ℝ) (hcompact : HasCompactSupport F) :
    ∃ R : ℕ, ∀ t ∈ tsupport F, ‖t‖ ≤ (R : ℝ) := by
  obtain ⟨R₁, hR₁⟩ := hcompact.exists_bound_of_continuousOn
    continuous_fst.continuousOn
  obtain ⟨R₂, hR₂⟩ := hcompact.exists_bound_of_continuousOn
    continuous_snd.continuousOn
  let B : ℝ := max (max R₁ R₂) 1
  obtain ⟨R, hR⟩ := exists_nat_gt B
  refine ⟨R, ?_⟩
  intro t ht
  have h₁ : ‖t.1‖ ≤ B := (hR₁ t ht).trans
    (le_trans (le_max_left R₁ R₂) (le_max_left (max R₁ R₂) 1))
  have h₂ : ‖t.2‖ ≤ B := (hR₂ t ht).trans
    (le_trans (le_max_right R₁ R₂) (le_max_left (max R₁ R₂) 1))
  have htB : ‖t‖ ≤ B := by
    simpa [Prod.norm_def] using max_le h₁ h₂
  exact htB.trans hR.le

/-- Compact support in the diagonal chart confines a product-coordinate frozen pairing to the
finite support-cell cover, hence its sample-field dependence is measurable. -/
private theorem hmsosProductTestPairing_measurable
    (μ : Measure (ℤ × ℤ → ℤ)) (k : ℕ+)
    (F : DiagonalPoint → ℝ) (hF : Continuous F) (hcompact : HasCompactSupport F) :
    Measurable (fun h : ℤ × ℤ → ℤ =>
      TiltedIsing.testPairing μ k (coordinateChangeProductTest F) h) := by
  obtain ⟨R, hR⟩ := hmsosDiagonalTest_exists_supportNatRadius F hcompact
  let S := coordinateChangeSupportCellCover R (k : ℕ)
  have hzero : ∀ x, x ∉ S →
      ∫ u in coordinateChangeFrozenEuclideanCell k x,
        coordinateChangeProductTest F u = 0 := by
    intro x hx
    have hphysical : coordinateChangePhysicalHeightCellTestIntegral k
        (coordinateChangeProductTest F) x = 0 := by
      rw [coordinateChangeFrozenCellTestIntegral_eq_scaledUnitCell]
      rw [setIntegral_eq_zero_of_forall_eq_zero
        (hmsosDiagonal_scaledTest_cellzero_outside_cover k F R hR x hx)]
      simp
    simpa [coordinateChangeFrozenEuclideanCell,
      coordinateChangePhysicalHeightCellTestIntegral] using hphysical
  exact hmsosTestPairing_measurable_fidi μ k (coordinateChangeProductTest F) S hzero

private theorem hmsosMatchingEastStep_measurable_forFidi (p : HexCoord) :
    Measurable (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
      matchingEastStep M p) := by
  unfold matchingEastStep
  exact (measurable_of_countable (fun i : Fin 3 => if i = 0 then (-1 : ℤ) else 0)).comp
    ((measurable_pi_apply (blackVertex p)).comp measurable_subtype_coe)

private theorem hmsosMatchingNorthStep_measurable_forFidi (p : HexCoord) :
    Measurable (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
      matchingNorthStep M p) := by
  unfold matchingNorthStep
  exact (measurable_of_countable (fun i : Fin 3 => if i = 1 then (-1 : ℤ) else 0)).comp
    ((measurable_pi_apply (whiteVertex p)).comp measurable_subtype_coe)

private theorem hmsosIntegerIntegral_measurable_forFidi
    (f : ℤ → TiltedIsing.Impl.Dimers.PlaneHoneycombMatching → ℤ)
    (hf : ∀ z, Measurable (f z)) (z : ℤ) :
    Measurable (fun M => integerIntegral (fun q => f q M) z) := by
  induction z using Int.induction_on with
  | zero => simpa using
      (measurable_const : Measurable
        (fun _ : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching => (0 : ℤ)))
  | succ z ih =>
      have hrec : (fun M => integerIntegral (fun q => f q M) (z + 1)) =
          fun M => integerIntegral (fun q => f q M) z + f z M := by
        funext M
        exact integerIntegral_step (fun q => f q M) z
      rw [hrec]
      exact ih.add (hf z)
  | pred z ih =>
      have hrec : (fun M => integerIntegral (fun q => f q M) (-(z : ℤ) - 1)) =
          fun M => integerIntegral (fun q => f q M) (-(z : ℤ)) - f (-(z : ℤ) - 1) M := by
        funext M
        have hh := integerIntegral_step (fun q => f q M) (-(z : ℤ) - 1)
        have hidx : -(z : ℤ) - 1 + 1 = -(z : ℤ) := by omega
        rw [hidx] at hh
        omega
      rw [hrec]
      exact ih.sub (hf (-(z : ℤ) - 1))

private theorem hmsosMatchingHeight_measurable_forFidi (p : HexCoord) :
    Measurable (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
      matchingHeight M p) := by
  unfold matchingHeight
  exact (hmsosIntegerIntegral_measurable_forFidi
      (fun y M => matchingNorthStep M (0, y))
      (fun y => hmsosMatchingNorthStep_measurable_forFidi (0, y)) p.2).add
    (hmsosIntegerIntegral_measurable_forFidi
      (fun x M => matchingEastStep M (x, p.2))
      (fun x => hmsosMatchingEastStep_measurable_forFidi (x, p.2)) p.1)

private theorem hmsosMatchingHeightField_measurable_forFidi :
    Measurable (matchingHeight : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching →
      ℤ × ℤ → ℤ) := by
  apply measurable_pi_iff.mpr
  intro p
  exact hmsosMatchingHeight_measurable_forFidi p

/-- The root-indicator conditional mean is integration against the actual normalized Palm law.
This identity connects the scalar decorrelation statement to finite-dimensional convergence in
the law of the reference height field. -/
theorem coordinateChangePalmRootConditionalMean_eq_integral_transferPalm
    (L : StationaryErgodicLozengeLaw) [IsProbabilityMeasure L.measure]
    (Y : Lp ℝ 2 L.measure) :
    coordinateChangePalmRootConditionalMean L Y =
      ∫ M, Y M ∂hmsosTransferPalmMeasure L := by
  classical
  let A : Set TiltedIsing.Impl.Dimers.PlaneHoneycombMatching :=
    TiltedIsing.Impl.Transfer.coordinateChangePalmRootEvent
  have hA : MeasurableSet A := by
    dsimp [A, coordinateChangePalmRootEvent]
    exact (measurableSet_singleton 2).preimage
      ((measurable_pi_apply (TiltedIsing.Impl.Lozenge.blackVertex 0)).comp
        measurable_subtype_coe)
  have hind :
      (coordinateChangePalmRootIndicatorL2 L :
        TiltedIsing.Impl.Dimers.PlaneHoneycombMatching → ℝ) =ᵐ[L.measure]
        A.indicator (fun _ => (1 : ℝ)) := by
    simpa [coordinateChangePalmRootIndicatorL2, A,
      coordinateChangePalmRootEvent] using
        (MeasureTheory.indicatorConstLp_coeFn
          (p := (2 : ℝ≥0∞))
          (hs := orientation_event_measurable (TiltedIsing.Impl.Lozenge.blackVertex 0) 2)
          (hμs := measure_ne_top L.measure coordinateChangePalmRootEvent)
          (c := (1 : ℝ)))
  have hYint : Integrable (fun M => Y M) L.measure :=
    (Lp.memLp Y).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hinner : inner ℝ (coordinateChangePalmRootIndicatorL2 L) Y =
      ∫ M, A.indicator (fun _ => (1 : ℝ)) M * Y M ∂L.measure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hind] with M hM
    simp [hM, mul_comm]
  have hset :
      (∫ M, A.indicator (fun _ => (1 : ℝ)) M * Y M ∂L.measure) =
        ∫ M in A, Y M ∂L.measure := by
    calc
      _ = ∫ M, A.indicator (fun M => Y M) M ∂L.measure := by
        apply integral_congr_ae
        filter_upwards [] with M
        by_cases hM : M ∈ A <;> simp [hM]
      _ = _ := MeasureTheory.integral_indicator hA
  have hroot : A =ᵐ[L.measure] physicalPalmSection := by
    simpa [A, coordinateChangePalmRootEvent] using
      (physicalPalmSection_eq_rootEvent_ae L boundedBirkhoffInput_holds).symm
  have hsection :
      (∫ M in A, Y M ∂L.measure) =
        ∫ M in physicalPalmSection, Y M ∂L.measure := by
    rw [← MeasureTheory.integral_indicator hA,
      ← MeasureTheory.integral_indicator physicalPalmSection_measurable]
    apply integral_congr_ae
    filter_upwards [hroot] with M hM
    by_cases hA' : M ∈ A
    · have hS : M ∈ physicalPalmSection := hM.mp hA'
      simp [hA', hS]
    · have hS : M ∉ physicalPalmSection := fun hS => hA' (hM.mpr hS)
      simp [hA', hS]
  rw [coordinateChangePalmRootConditionalMean, hinner, hset, hsection,
    hmsosTransferPalmMeasure_eq_section]
  have hmass : (L.measure physicalPalmSection).toReal = lozengeOrientationDensity L 2 :=
    physicalPalmSection_measure_eq_orientationDensity L boundedBirkhoffInput_holds
  rw [MeasureTheory.integral_smul_measure]
  simp only [smul_eq_mul, ENNReal.toReal_inv, measureReal_def]
  rw [hmass]
  ring

/-- The actual physical Palm matching law is a probability measure. -/
theorem hmsosTransferPalmMeasure_isProbabilityMeasure
    (L : StationaryErgodicLozengeLaw) :
    IsProbabilityMeasure (hmsosTransferPalmMeasure L) := by
  have hreal : 0 < L.measure.real physicalPalmSection :=
    physicalPalmSection_measure_pos L boundedBirkhoffInput_holds
  have hmass := (ENNReal.toReal_pos_iff.mp hreal)
  refine ⟨?_⟩
  rw [hmsosTransferPalmMeasure_eq_section L]
  rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ]
  simp only [Set.univ_inter]
  exact ENNReal.inv_mul_cancel hmass.1.ne' (ne_of_lt hmass.2)

/-- The Palm height law used in the coordinate-change cell formula is the pushforward of the
normalized physical matching Palm law. -/
theorem coordinateChangePalmReferenceHeightMeasure_eq_hmsosTransferPalmMap
    (L : StationaryErgodicLozengeLaw) :
    coordinateChangePalmReferenceHeightMeasure L =
      (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight := by
  letI : IsProbabilityMeasure L.measure := L.probability
  let μr := L.measure.restrict physicalPalmSection
  have hfield : coordinateChangePalmReferenceHeightField =ᵐ[μr]
      physicalPalmReferenceHeight := by
    filter_upwards [ae_restrict_mem physicalPalmSection_measurable] with M hM
    exact coordinateChangePalmReferenceHeightField_eq_reference M hM
  have hmassReal : (L.measure physicalPalmSection).toReal =
      lozengeOrientationDensity L 2 :=
    physicalPalmSection_measure_eq_orientationDensity L boundedBirkhoffInput_holds
  have hmass : L.measure physicalPalmSection =
      ENNReal.ofReal (lozengeOrientationDensity L 2) := by
    calc
      _ = ENNReal.ofReal ((L.measure physicalPalmSection).toReal) := by
        symm
        exact ENNReal.ofReal_toReal (measure_ne_top L.measure physicalPalmSection)
      _ = _ := by rw [hmassReal]
  rw [coordinateChangePalmReferenceHeightMeasure, Measure.map_congr hfield,
    ← hmass, hmsosTransferPalmMeasure_eq_section L,
    Measure.map_smul _ hmsosPhysicalPalmReferenceHeight_measurable.aemeasurable]

/-- A high-mass set of good samples forces convergence in measure for any measurable scalar
error. The good set itself need not be measurable: disjointness from the measurable error tail
and finite additivity with that tail suffice. -/
private theorem hmsosTendstoInMeasure_of_highMassGoodSet
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (ρ : ℝ) (hρ : 0 < ρ) (hwhole : μ.real Set.univ = ρ)
    (X : ℕ → Ω → ℝ) (hX : ∀ n, Measurable (X n))
    (S I : ℝ → ℕ → Set Ω)
    (hS : ∀ ε, 0 < ε → Tendsto (fun n => μ.real (S ε n)) atTop (𝓝 ρ))
    (hI : ∀ ε n, MeasurableSet (I ε n))
    (hIbad : ∀ ε, 0 < ε →
      Tendsto (fun n => μ.real ((I ε n)ᶜ)) atTop (𝓝 0))
    (hgood : ∀ ε, 0 < ε → ∀ n x, x ∈ S ε n → x ∈ I ε n → ‖X n x‖ < ε) :
    TendstoInMeasure μ X atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  let G : ℕ → Set Ω := fun n => S ε n ∩ I ε n
  have hG_lower (n : ℕ) : μ.real (S ε n) - μ.real ((I ε n)ᶜ) ≤ μ.real (G n) := by
    have hadd := measureReal_inter_add_sdiff₀ (μ := μ) (s := S ε n)
      (t := I ε n) (hI ε n).nullMeasurableSet
    have hdiff : μ.real (S ε n \ I ε n) ≤ μ.real ((I ε n)ᶜ) :=
      measureReal_mono (by intro x hx; exact hx.2) (by finiteness)
    dsimp [G]
    linarith
  have hG_upper (n : ℕ) : μ.real (G n) ≤ ρ := by
    calc
      μ.real (G n) ≤ μ.real Set.univ :=
        measureReal_mono (Set.subset_univ _) (by finiteness)
      _ = ρ := hwhole
  have hG : Tendsto (fun n => μ.real (G n)) atTop (𝓝 ρ) := by
    have hlow : Tendsto (fun n => μ.real (S ε n) - μ.real ((I ε n)ᶜ)) atTop
        (𝓝 ρ) := by
      simpa using (hS ε hε).sub (hIbad ε hε)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
      (Filter.Eventually.of_forall hG_lower) (Filter.Eventually.of_forall hG_upper)
  let B : ℕ → Set Ω := fun n => {x | ε ≤ ‖X n x‖}
  have hB : ∀ n, MeasurableSet (B n) := by
    intro n
    exact measurableSet_le measurable_const (measurable_norm.comp (hX n))
  have hdisj (n : ℕ) : Disjoint (G n) (B n) := by
    refine Set.disjoint_left.mpr ?_
    intro x hxG hxB
    have hx := hgood ε hε n x hxG.1 hxG.2
    exact (not_lt_of_ge hxB) hx
  have hupper (n : ℕ) : μ.real (B n) ≤ ρ - μ.real (G n) := by
    have hu := measureReal_union (μ := μ) (hdisj n) (hB n)
    have hmono : μ.real (G n ∪ B n) ≤ ρ := by
      calc
        μ.real (G n ∪ B n) ≤ μ.real Set.univ :=
          measureReal_mono (Set.subset_univ _) (by finiteness)
        _ = ρ := hwhole
    linarith
  have hlim : Tendsto (fun n => μ.real (B n)) atTop (𝓝 0) := by
    have hright : Tendsto (fun n => ρ - μ.real (G n)) atTop (𝓝 0) := by
      simpa using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => ρ) atTop (𝓝 ρ)).sub hG
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ => measureReal_nonneg)
      (Filter.Eventually.of_forall hupper) hright
  simpa [B, Real.norm_eq_abs] using hlim

/-- Passing convergence in measure from the unnormalized Palm restriction to its normalized
probability law only multiplies every tail mass by the fixed reciprocal Palm mass. -/
private theorem hmsosScalarTendstoInMeasure_normalizedPalm
    (L : StationaryErgodicLozengeLaw)
    (X : ℕ → TiltedIsing.Impl.Dimers.PlaneHoneycombMatching → ℝ)
    (hX : TendstoInMeasure (L.measure.restrict physicalPalmSection) X atTop
      (fun _ => 0)) :
    TendstoInMeasure (hmsosTransferPalmMeasure L) X atTop (fun _ => 0) := by
  letI : IsProbabilityMeasure L.measure := L.probability
  letI : IsProbabilityMeasure (hmsosTransferPalmMeasure L) :=
    hmsosTransferPalmMeasure_isProbabilityMeasure L
  let μ := L.measure.restrict physicalPalmSection
  letI : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  let c : ℝ≥0∞ := (L.measure physicalPalmSection)⁻¹
  have hρ : lozengeOrientationDensity L 2 > 0 := L.density_positive 2
  have hc : c.toReal = (lozengeOrientationDensity L 2)⁻¹ := by
    dsimp [c]
    have hmassReal := physicalPalmSection_measure_eq_orientationDensity L
      boundedBirkhoffInput_holds
    have hmass : (L.measure physicalPalmSection).toReal =
        lozengeOrientationDensity L 2 := by
      simpa [Measure.real] using hmassReal
    rw [ENNReal.toReal_inv, hmass]
  have hmeasure : hmsosTransferPalmMeasure L = c • μ := by
    rw [hmsosTransferPalmMeasure_eq_section L]
  rw [tendstoInMeasure_iff_measureReal_norm] at hX ⊢
  intro ε hε
  have hh := hX ε hε
  have hscale : Tendsto (fun n => c.toReal * μ.real
      {M | ε ≤ ‖X n M - 0‖}) atTop (𝓝 0) := by
    simpa using hh.const_mul c.toReal
  have htail (n : ℕ) : (hmsosTransferPalmMeasure L).real
      {M | ε ≤ ‖X n M - 0‖} =
      c.toReal * μ.real {M | ε ≤ ‖X n M - 0‖} := by
    rw [hmeasure, measureReal_ennreal_smul_apply]
  have htailTendsto : Tendsto (fun n => (hmsosTransferPalmMeasure L).real
      {M | ε ≤ ‖X n M - 0‖}) atTop (𝓝 0) :=
    hscale.congr' (Filter.Eventually.of_forall fun n => (htail n).symm)
  simpa using htailTendsto

/-- The unconditioned bounded-Lipschitz means of a finite family of frozen scalar pairings
converge to their diagonal Gaussian means. The L² random variables are finite cell sums, whose
pointwise representatives are identified with the frozen scalar `testPairing`. -/
theorem hmsosDiagonalFrozenFiniteVector_unconditionedBL_tendsto
    (L : StationaryErgodicLozengeLaw) [IsProbabilityMeasure L.measure]
    (μd : ProbabilityMeasure (ℤ × ℤ → ℤ))
    (hμd : (μd : Measure (ℤ × ℤ → ℤ)) = L.measure.map matchingHeight)
    (σd : ℝ) (Ld : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hdiag : TiltedIsing.HasGFFScalingLimit μd σd Ld)
    (m : ℕ) (F : Fin m → DiagonalPoint → ℝ)
    (hF : ∀ i, Continuous (F i))
    (hcompact : ∀ i, HasCompactSupport (F i))
    (hzero : ∀ i, ∫ t, F i t = 0)
    (htests : ∀ i, ContDiff ℝ ∞ (coordinateChangeProductTest (F i)) ∧
      HasCompactSupport (coordinateChangeProductTest (F i)) ∧
      ∫ u, coordinateChangeProductTest (F i) u = 0)
    (C : ℝ≥0) (Ψ : (Fin m → ℝ) → ℝ) (hΨ : LipschitzWith C Ψ)
    (B : ℝ) (hB : 0 ≤ B) (hΨbound : ∀ x, |Ψ x| ≤ B) :
    Tendsto (fun n => ergodicCorrectionFieldMean
      (coordinateChangeFiniteVectorObservable L C Ψ hΨ
        (coordinateChangeFiniteVectorL2 L m
          (fun i => hmsosDiagonalFrozenTestPairingL2 L
            ⟨n + 1, Nat.succ_pos n⟩ (F i)
              (Classical.choose (hmsosDiagonalTest_exists_supportNatRadius
                (F i) (hcompact i))))))) atTop
    (𝓝 (∫ x, Ψ x ∂ProbabilityTheory.multivariateGaussian 0
        (Matrix.of fun i j => TiltedIsing.gffCovariance σd Ld
          (coordinateChangeProductTest (F i))
          (coordinateChangeProductTest (F j))) - Ψ 0)) := by
  classical
  let R : Fin m → ℕ := fun i => Classical.choose
    (hmsosDiagonalTest_exists_supportNatRadius (F i) (hcompact i))
  have hR : ∀ i t, t ∈ tsupport (F i) → ‖t‖ ≤ (R i : ℝ) := by
    intro i t ht
    exact Classical.choose_spec
      (hmsosDiagonalTest_exists_supportNatRadius (F i) (hcompact i)) t ht
  let T : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun i => coordinateChangeProductTest (F i)
  have hlimitTests := hdiag m T (by simpa [T] using htests)
  let Z (k : ℕ+) (h : ℤ × ℤ → ℤ) : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun i => TiltedIsing.testPairing
      (μd : Measure (ℤ × ℤ → ℤ)) k (T i) h)
  let kN : ℕ → ℕ+ := fun n => ⟨n + 1, Nat.succ_pos n⟩
  have hkN : Tendsto kN atTop atTop := by
    apply tendsto_atTop_atTop_of_monotone
    · intro a b hab
      exact Nat.succ_le_succ hab
    · intro a
      exact ⟨(a : ℕ), Nat.le_succ _⟩
  have hdist := hlimitTests.2
  have hprob := hdist.tendsto
  let ΨE : EuclideanSpace ℝ (Fin m) → ℝ := fun x => Ψ (WithLp.ofLp x)
  have hΨE : LipschitzWith C ΨE := by
    simpa only [ΨE, Function.comp_def, mul_one] using
      hΨ.comp (PiLp.lipschitzWith_ofLp
        (p := 2) (β := fun _ : Fin m => ℝ))
  have hΨEbound : ∀ x, |ΨE x| ≤ B := fun x => hΨbound (WithLp.ofLp x)
  have hosc : ∃ Cosc : ℝ, ∀ x y : EuclideanSpace ℝ (Fin m),
      dist (ΨE x) (ΨE y) ≤ Cosc := by
    refine ⟨2 * B, ?_⟩
    intro x y
    rw [Real.dist_eq]
    calc
      |ΨE x - ΨE y| ≤ |ΨE x| + |ΨE y| := abs_sub _ _
      _ ≤ B + B := add_le_add (hΨEbound x) (hΨEbound y)
      _ = 2 * B := by ring
  have hΨconvPlus : Tendsto
      (fun k : ℕ+ => ∫ x, ΨE x ∂(μd : Measure (ℤ × ℤ → ℤ)).map (Z k)) atTop
      (𝓝 (∫ x, ΨE x ∂ProbabilityTheory.multivariateGaussian 0
        (Matrix.of fun i j => TiltedIsing.gffCovariance σd Ld (T i) (T j)))) := by
    have hh :=
      (MeasureTheory.tendsto_iff_forall_lipschitz_integral_tendsto).mp hprob
        ΨE hosc ⟨C, hΨE⟩
    simpa [Z, T, ΨE, Measure.map_id] using hh
  have hΨconv : Tendsto
      (fun n => ∫ x, ΨE x ∂(μd : Measure (ℤ × ℤ → ℤ)).map (Z (kN n))) atTop
      (𝓝 (∫ x, ΨE x ∂ProbabilityTheory.multivariateGaussian 0
        (Matrix.of fun i j => TiltedIsing.gffCovariance σd Ld (T i) (T j)))) := by
    change Tendsto
      ((fun k : ℕ+ => ∫ x, ΨE x ∂(μd : Measure (ℤ × ℤ → ℤ)).map (Z k)) ∘ kN)
      atTop _
    exact hΨconvPlus.comp hkN
  let X : ℕ → Lp (Fin m → ℝ) 2 L.measure := fun n =>
    coordinateChangeFiniteVectorL2 L m (fun i =>
      hmsosDiagonalFrozenTestPairingL2 L (kN n) (F i) (R i))
  have hXcoe (n : ℕ) :
      (X n : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching → Fin m → ℝ) =ᵐ[L.measure]
        fun M i => TiltedIsing.testPairing
          (L.measure.map matchingHeight) (kN n) (T i) (matchingHeight M) := by
    have hvec := (MemLp.of_eval (fun i => Lp.memLp
      (hmsosDiagonalFrozenTestPairingL2 L (kN n) (F i) (R i)))).coeFn_toLp
    have hpair (i : Fin m) := hmsosDiagonalFrozenTestPairingL2_ae_eq_testPairing
      L (kN n) (F i) (R i) (hR i)
    have hpairAll : ∀ᵐ M ∂L.measure, ∀ i : Fin m,
        hmsosDiagonalFrozenTestPairingL2 L (kN n) (F i) (R i) M =
          TiltedIsing.testPairing (L.measure.map matchingHeight) (kN n)
            (coordinateChangeProductTest (F i)) (matchingHeight M) := by
      rw [ae_all_iff]
      intro i
      simpa only [Filter.EventuallyEq, T] using hpair i
    filter_upwards [hvec, hpairAll] with M hM hpair
    calc
      X n M = fun i => hmsosDiagonalFrozenTestPairingL2 L (kN n) (F i) (R i) M := hM
      _ = fun i => TiltedIsing.testPairing (L.measure.map matchingHeight) (kN n)
          (T i) (matchingHeight M) := by
        funext i
        simpa [T] using hpair i
  have hzL (n : ℕ) : AEMeasurable (fun M => Z (kN n) (matchingHeight M)) L.measure := by
    have hZ : AEMeasurable (Z (kN n)) (L.measure.map matchingHeight) := by
      rw [← hμd]
      exact hdist.forall_aemeasurable (kN n)
    exact hZ.comp_aemeasurable hmsosMatchingHeightField_measurable_forFidi.aemeasurable
  have hmap (n : ℕ) :
      L.measure.map (fun M => Z (kN n) (matchingHeight M)) =
        (μd : Measure (ℤ × ℤ → ℤ)).map (Z (kN n)) := by
    have hZL : AEMeasurable (Z (kN n)) (L.measure.map matchingHeight) := by
      rw [← hμd]
      exact hdist.forall_aemeasurable (kN n)
    calc
      L.measure.map (fun M => Z (kN n) (matchingHeight M)) =
          (L.measure.map matchingHeight).map (Z (kN n)) := by
            symm
            exact AEMeasurable.map_map_of_aemeasurable hZL
              hmsosMatchingHeightField_measurable_forFidi.aemeasurable
      _ = (μd : Measure (ℤ × ℤ → ℤ)).map (Z (kN n)) := by rw [← hμd]
  have hmean (n : ℕ) :
      ergodicCorrectionFieldMean
          (coordinateChangeFiniteVectorObservable L C Ψ hΨ (X n)) =
        (∫ x, ΨE x ∂(μd : Measure (ℤ × ℤ → ℤ)).map (Z (kN n))) - Ψ 0 := by
    rw [TiltedIsing.Impl.ergodicCorrectionFieldMean_eq_integral]
    have hobs := (coordinateChangeFiniteVectorCenteredFunction_lipschitz Ψ hΨ).coeFn_compLp
      (coordinateChangeFiniteVectorCenteredFunction_zero Ψ) (X n)
    have hcoe : coordinateChangeFiniteVectorObservable L C Ψ hΨ (X n) =ᵐ[L.measure]
        fun M => ΨE (Z (kN n) (matchingHeight M)) - Ψ 0 := by
      filter_upwards [hobs, hXcoe n] with M hobs hX
      change ((coordinateChangeFiniteVectorCenteredFunction_lipschitz Ψ hΨ).compLp
          (coordinateChangeFiniteVectorCenteredFunction_zero Ψ) (X n)) M = _ at hobs
      change ((coordinateChangeFiniteVectorCenteredFunction_lipschitz Ψ hΨ).compLp
          (coordinateChangeFiniteVectorCenteredFunction_zero Ψ) (X n)) M = _
      rw [hobs]
      change Ψ ((X n : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching → Fin m → ℝ) M) - Ψ 0 = _
      have hX' : ((X n : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching → Fin m → ℝ) M) =
          (Z (kN n) (matchingHeight M)).ofLp := by
        rw [← hμd] at hX
        simpa [Z] using hX
      rw [hX']
    have hΨmeas : AEStronglyMeasurable
        (fun M => ΨE (Z (kN n) (matchingHeight M))) L.measure :=
      (hΨE.continuous.measurable.comp_aemeasurable (hzL n)).aestronglyMeasurable
    have hΨint : Integrable (fun M => ΨE (Z (kN n) (matchingHeight M))) L.measure := by
      apply Integrable.of_bound hΨmeas B
      filter_upwards [] with M
      simpa [Real.norm_eq_abs, ΨE] using hΨbound (WithLp.ofLp (Z (kN n) (matchingHeight M)))
    calc
      _ = ∫ M, (ΨE (Z (kN n) (matchingHeight M)) - Ψ 0) ∂L.measure :=
        integral_congr_ae hcoe
      _ = (∫ M, ΨE (Z (kN n) (matchingHeight M)) ∂L.measure) - Ψ 0 := by
        rw [integral_sub hΨint (integrable_const (Ψ 0)), integral_const]
        simp [L.probability.measure_univ]
      _ = (∫ x, ΨE x ∂L.measure.map (fun M => Z (kN n) (matchingHeight M))) - Ψ 0 := by
        congr 1
        rw [← integral_map (hzL n) (hΨE.continuous.aestronglyMeasurable)]
      _ = _ := by rw [hmap n]
  have hlimit' : Tendsto
      (fun n => (∫ x, ΨE x ∂(μd : Measure (ℤ × ℤ → ℤ)).map (Z (kN n))) - Ψ 0) atTop
        (𝓝 ((∫ x, ΨE x ∂ProbabilityTheory.multivariateGaussian 0
          (Matrix.of fun i j => TiltedIsing.gffCovariance σd Ld (T i) (T j))) - Ψ 0)) := by
    exact hΨconv.sub_const (Ψ 0)
  have hlimit : Tendsto
      (fun n => ergodicCorrectionFieldMean
        (coordinateChangeFiniteVectorObservable L C Ψ hΨ (X n))) atTop
        (𝓝 ((∫ x, ΨE x ∂ProbabilityTheory.multivariateGaussian 0
          (Matrix.of fun i j => TiltedIsing.gffCovariance σd Ld (T i) (T j))) - Ψ 0)) := by
    simpa [hmean] using hlimit'
  simpa [X, kN, T, R, ΨE] using hlimit

/-- The product-coordinate representative of a physical smooth test is the test itself. -/
private theorem hmsosPhysicalProductTest_eq
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    coordinateChangeProductTest (hmsosPhysicalTestInDiagonalCoordinates f) = f := by
  funext x
  change f ((hmsosPhysicalProductCoordinateEquiv).symm
    (coordinateChangeEuclideanProductMeasurableEquiv x)) = f x
  rw [hmsosPhysicalProductCoordinateEquiv_apply]
  simp

/-- For a fixed smooth physical test, the actual Palm field pairing and its diagonal frozen
cell-pairing counterpart differ by a scalar that tends to zero in measure. The proof intersects
the coordinate-change high-probability event with the scalar interpolation-error event. -/
private theorem hmsosPhysicalTestCoordinateError_tendstoInMeasure_restrictPalm
    (L : StationaryErgodicLozengeLaw)
    (hMix : HmsosMixingLozengeLaw L) (hvar : HmsosDiagonalHeightSecondMoment L)
    (μd μφ : ProbabilityMeasure (ℤ × ℤ → ℤ))
    (hμd : (μd : Measure (ℤ × ℤ → ℤ)) = L.measure.map matchingHeight)
    (hμφ : (μφ : Measure (ℤ × ℤ → ℤ)) =
      (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight)
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hA : HmsosPhysicalCoordinateMap L A)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hcompact : HasCompactSupport f)
    (hzero : ∫ x, f x = 0) :
    TendstoInMeasure (L.measure.restrict physicalPalmSection)
      (fun n M =>
        TiltedIsing.testPairing (μφ : Measure (ℤ × ℤ → ℤ))
          ⟨n + 1, Nat.succ_pos n⟩ f (physicalPalmReferenceHeight M) -
        TiltedIsing.testPairing (μd : Measure (ℤ × ℤ → ℤ))
          ⟨n + 1, Nat.succ_pos n⟩ (fun x => f (A x)) (matchingHeight M))
      atTop (fun _ => 0) := by
  classical
  let Fp := hmsosPhysicalTestInDiagonalCoordinates f
  let Fd := hmsosDiagonalPullbackTest L A f
  have hFp := hmsosPhysicalTestInDiagonalCoordinates_admissible f hf hcompact hzero
  have hFd := hmsosDiagonalPullbackTest_admissible L A f hf hcompact hzero
  have hproductP := hmsosPhysicalProductTest_eq f
  have hproductD := hmsosDiagonalPullbackTest_product L A hA f
  have hchart (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) (k : ℝ) :
      coordinateChangeReferenceIntegral M (coordinateChangeAlpha L) Fp k =
        hmsosDiagonalSurfaceInterpolationPairing L M Fd k := by
    rw [hmsosReferenceIntegral_eq_diagonalSurfaceInterpolationPairing]
    congr 1
    funext t
    rw [hmsosPhysicalProductCoordinateEquiv_linearBase L A hA t]
    simp [Fp, Fd, hmsosPhysicalTestInDiagonalCoordinates,
      hmsosDiagonalPullbackTest]
  have hlaw : coordinateChangePalmReferenceHeightMeasure L =
      (μφ : Measure (ℤ × ℤ → ℤ)) := by
    rw [coordinateChangePalmReferenceHeightMeasure_eq_hmsosTransferPalmMap]
    exact hμφ.symm
  have hFdRad := hmsosDiagonalTest_exists_supportNatRadius Fd hFd.2.1
  let S : ℝ → ℕ → Set TiltedIsing.Impl.Dimers.PlaneHoneycombMatching := fun ε n =>
    physicalPalmSection ∩ coordinateChangeReferenceCoordinateSuccessEvent L
      (tsupport Fp) ⟨n + 1, Nat.succ_pos n⟩
      (((ContDiff.lipschitzWith_of_hasCompactSupport hFp.2.1 hFp.1
        (by simp)).choose : ℝ≥0) + 1) (ε / 2)
  let Ierr : ℕ → TiltedIsing.Impl.Dimers.PlaneHoneycombMatching → ℝ := fun n M =>
    hmsosDiagonalSurfaceInterpolationPairing L M Fd (n + 1 : ℝ) -
      TiltedIsing.testPairing (L.measure.map matchingHeight)
        ⟨n + 1, Nat.succ_pos n⟩ (coordinateChangeProductTest Fd) (matchingHeight M)
  let I : ℝ → ℕ → Set TiltedIsing.Impl.Dimers.PlaneHoneycombMatching := fun ε n =>
    {M | ‖Ierr n M‖ < ε / 2}
  let X : ℕ → TiltedIsing.Impl.Dimers.PlaneHoneycombMatching → ℝ := fun n M =>
    TiltedIsing.testPairing (μφ : Measure (ℤ × ℤ → ℤ))
        ⟨n + 1, Nat.succ_pos n⟩ f (physicalPalmReferenceHeight M) -
      TiltedIsing.testPairing (μd : Measure (ℤ × ℤ → ℤ))
        ⟨n + 1, Nat.succ_pos n⟩ (fun x => f (A x)) (matchingHeight M)
  let μ := L.measure.restrict physicalPalmSection
  letI : IsProbabilityMeasure L.measure := L.probability
  letI : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  let ρ := lozengeOrientationDensity L 2
  let Ctest : ℝ :=
    (((ContDiff.lipschitzWith_of_hasCompactSupport hFp.2.1 hFp.1
      (by simp)).choose : ℝ≥0) : ℝ) + 1
  have hCtest : 0 < Ctest := by dsimp [Ctest]; positivity
  have hK : IsCompact (tsupport Fp) := hFp.2.1
  have hsupport : ∀ x, x ∉ tsupport Fp → Fp x = 0 := by
    intro x hx
    by_contra hn
    exact hx (subset_tsupport Fp (by simpa [Function.mem_support] using hn))
  have hLipRaw : LipschitzWith
      (ContDiff.lipschitzWith_of_hasCompactSupport hFp.2.1 hFp.1
        (by simp)).choose Fp :=
    (ContDiff.lipschitzWith_of_hasCompactSupport hFp.2.1 hFp.1
      (by simp)).choose_spec
  have hLip : ∀ x y, |Fp x - Fp y| ≤ Ctest * max |x.1 - y.1| |x.2 - y.2| := by
    intro x y
    have hdist := hLipRaw.dist_le_mul x y
    have hmetric : dist x y = max |x.1 - y.1| |x.2 - y.2| := by
      simp [Prod.dist_eq, Real.dist_eq]
    rw [Real.dist_eq, hmetric] at hdist
    have hmax : 0 ≤ max |x.1 - y.1| |x.2 - y.2| := by positivity
    have hcoef : ((ContDiff.lipschitzWith_of_hasCompactSupport hFp.2.1 hFp.1
        (by simp)).choose : ℝ≥0) ≤ Ctest := by
      dsimp [Ctest]
      linarith
    exact hdist.trans (mul_le_mul_of_nonneg_right hcoef hmax)
  obtain ⟨_, ⟨Cloc, hCloc, hsuccess⟩, _⟩ :=
    prop_reference_coordinate_change L hMix hvar (tsupport Fp) hK Ctest hCtest
  have hρ : 0 < ρ := L.density_positive 2
  have hwhole : μ.real Set.univ = ρ := by
    dsimp [μ, ρ]
    rw [measureReal_restrict_apply_univ,
      physicalPalmSection_measure_eq_orientationDensity L boundedBirkhoffInput_holds]
  have hmass_inter (E : Set TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) :
      μ.real (physicalPalmSection ∩ E) = μ.real E := by
    have hleft : μ (physicalPalmSection ∩ E) =
        L.measure (physicalPalmSection ∩ (physicalPalmSection ∩ E)) := by
      dsimp [μ]
      rw [Measure.restrict_apply' physicalPalmSection_measurable]
      congr 1
      ext M
      simp [and_left_comm, and_assoc, and_comm]
    have hright : μ E = L.measure (physicalPalmSection ∩ E) := by
      dsimp [μ]
      rw [Measure.restrict_apply' physicalPalmSection_measurable]
      simp [Set.inter_comm]
    have hrestrict : μ (physicalPalmSection ∩ E) = μ E := by
      rw [hleft, hright]
      congr 1
      ext M
      simp [and_assoc, and_comm]
    simpa [Measure.real] using congrArg ENNReal.toReal hrestrict
  have hSmass : ∀ ε, 0 < ε → Tendsto (fun n => μ.real (S ε n)) atTop (𝓝 ρ) := by
    intro ε hε
    have hm := hsuccess (ε / 2) (by linarith)
    have hmρ := hm.mul_const ρ
    have hEq (n : ℕ) : μ.real (S ε n) / ρ =
        ((μ.real (coordinateChangeReferenceCoordinateSuccessEvent L (tsupport Fp)
          ⟨n + 1, Nat.succ_pos n⟩ Ctest (ε / 2))) / ρ) := by
      dsimp [S]
      exact congrArg (fun z : ℝ => z / ρ) (hmass_inter _)
    have hlim : Tendsto (fun n => μ.real (S ε n) / ρ) atTop (𝓝 1) := by
      exact hm.congr' (Filter.Eventually.of_forall fun n => (hEq n).symm)
    have hmul := hlim.mul_const ρ
    have hratio : Tendsto (fun n => (μ.real (S ε n) / ρ) * ρ)
        atTop (𝓝 (1 * ρ)) := hmul
    have hcancel (n : ℕ) : (μ.real (S ε n) / ρ) * ρ = μ.real (S ε n) := by
      field_simp [hρ.ne']
    simpa [hcancel] using hratio
  have hIerrMeas : ∀ n, Measurable (Ierr n) := by
    intro n
    have hsurf := hmsosDiagonalSurfaceInterpolationPairing_measurable L Fd
      hFd.1.continuous ((n : ℝ) + 1)
    have hpair := hmsosProductTestPairing_measurable
      (L.measure.map matchingHeight) ⟨n + 1, Nat.succ_pos n⟩ Fd
      hFd.1.continuous hFd.2.1
    have hmatch := hpair.comp hmsosMatchingHeightField_measurable_forFidi
    change Measurable (fun M =>
      hmsosDiagonalSurfaceInterpolationPairing L M Fd ((n : ℝ) + 1) -
        TiltedIsing.testPairing (L.measure.map matchingHeight)
          ⟨n + 1, Nat.succ_pos n⟩ (coordinateChangeProductTest Fd)
          (matchingHeight M))
    exact hsurf.sub hmatch
  have hInterp : TendstoInMeasure μ Ierr atTop (fun _ => 0) := by
    simpa [μ, Ierr] using
      hmsosDiagonalSurfaceInterpolationPairing_sub_testPairing_tendstoInMeasure_restrictPalm
        L hMix Fd hFd.1 hFd.2.1 hFd.2.2
  have hImeas : ∀ ε n, MeasurableSet (I ε n) := by
    intro ε n
    exact measurableSet_lt (measurable_norm.comp (hIerrMeas n)) measurable_const
  have hIbad : ∀ ε, 0 < ε → Tendsto
      (fun n => μ.real ((I ε n)ᶜ)) atTop (𝓝 0) := by
    intro ε hε
    have ht := (tendstoInMeasure_iff_measureReal_norm.mp hInterp)
      (ε / 2) (by linarith)
    have heq : (fun n => μ.real ((I ε n)ᶜ)) =
        fun n => μ.real {M | ε / 2 ≤ ‖Ierr n M‖} := by
      funext n
      congr 1
      ext M
      simp [I, not_lt]
    rw [heq]
    simpa [sub_zero] using ht
  have hXmeas : ∀ n, Measurable (X n) := by
    intro n
    have hphysProd := hmsosProductTestPairing_measurable
      (μφ : Measure (ℤ × ℤ → ℤ)) ⟨n + 1, Nat.succ_pos n⟩ Fp
      hFp.1.continuous hFp.2.1
    have hprod : Measurable (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
        TiltedIsing.testPairing (μφ : Measure (ℤ × ℤ → ℤ))
          ⟨n + 1, Nat.succ_pos n⟩ f (physicalPalmReferenceHeight M)) := by
      have hraw := hphysProd.comp hmsosPhysicalPalmReferenceHeight_measurable
      change Measurable (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
        TiltedIsing.testPairing (μφ : Measure (ℤ × ℤ → ℤ))
          ⟨n + 1, Nat.succ_pos n⟩
          (coordinateChangeProductTest (hmsosPhysicalTestInDiagonalCoordinates f))
          (physicalPalmReferenceHeight M)) at hraw
      rw [hproductP] at hraw
      exact hraw
    have hdiagProd := hmsosProductTestPairing_measurable
      (μd : Measure (ℤ × ℤ → ℤ)) ⟨n + 1, Nat.succ_pos n⟩ Fd
      hFd.1.continuous hFd.2.1
    have hdiag : Measurable (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
        TiltedIsing.testPairing (μd : Measure (ℤ × ℤ → ℤ))
          ⟨n + 1, Nat.succ_pos n⟩ (fun x => f (A x)) (matchingHeight M)) := by
      have hraw := hdiagProd.comp hmsosMatchingHeightField_measurable_forFidi
      change Measurable (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
        TiltedIsing.testPairing (μd : Measure (ℤ × ℤ → ℤ))
          ⟨n + 1, Nat.succ_pos n⟩
          (coordinateChangeProductTest (hmsosDiagonalPullbackTest L A f))
          (matchingHeight M)) at hraw
      rw [hproductD] at hraw
      exact hraw
    exact hprod.sub hdiag
  apply hmsosTendstoInMeasure_of_highMassGoodSet μ ρ hρ hwhole X hXmeas S I hSmass
    hImeas hIbad
  intro ε hε n M hS hI
  rcases hS with ⟨hsection, hsuccessM⟩
  have hsuccessValue := hsuccessM hsection Fp hFp.1 hFp.2.1 hFp.2.2
    (hsupport) hLip
  have hsuccessValue' :
      |TiltedIsing.testPairing (μφ : Measure (ℤ × ℤ → ℤ))
          ⟨n + 1, Nat.succ_pos n⟩ f (physicalPalmReferenceHeight M) -
        coordinateChangeReferenceIntegral M (coordinateChangeAlpha L) Fp
          ((n : ℝ) + 1)| < ε / 2 := by
    rw [hlaw, hproductP] at hsuccessValue
    simpa [Ctest] using hsuccessValue
  have hchart' := hchart M ((n : ℝ) + 1)
  have hI' : |Ierr n M| < ε / 2 := by
    have := hI
    simp only [I, Set.mem_setOf_eq, Real.norm_eq_abs] at this
    exact this
  have hIeq : Ierr n M =
      hmsosDiagonalSurfaceInterpolationPairing L M Fd ((n : ℝ) + 1) -
        TiltedIsing.testPairing (μd : Measure (ℤ × ℤ → ℤ))
          ⟨n + 1, Nat.succ_pos n⟩ (fun x => f (A x)) (matchingHeight M) := by
    dsimp [Ierr]
    rw [hμd, hproductD]
  have hIabs : |hmsosDiagonalSurfaceInterpolationPairing L M Fd ((n : ℝ) + 1) -
        TiltedIsing.testPairing (μd : Measure (ℤ × ℤ → ℤ))
          ⟨n + 1, Nat.succ_pos n⟩ (fun x => f (A x)) (matchingHeight M)| < ε / 2 := by
    rw [← hIeq]
    exact hI'
  have htri := abs_sub_le
    (TiltedIsing.testPairing (μφ : Measure (ℤ × ℤ → ℤ))
      ⟨n + 1, Nat.succ_pos n⟩ f (physicalPalmReferenceHeight M))
    (coordinateChangeReferenceIntegral M (coordinateChangeAlpha L) Fp ((n : ℝ) + 1))
    (TiltedIsing.testPairing (μd : Measure (ℤ × ℤ → ℤ))
      ⟨n + 1, Nat.succ_pos n⟩ (fun x => f (A x)) (matchingHeight M))
  have htri' : |X n M| ≤
      |TiltedIsing.testPairing (μφ : Measure (ℤ × ℤ → ℤ))
        ⟨n + 1, Nat.succ_pos n⟩ f (physicalPalmReferenceHeight M) -
        coordinateChangeReferenceIntegral M (coordinateChangeAlpha L) Fp ((n : ℝ) + 1)| +
      |hmsosDiagonalSurfaceInterpolationPairing L M Fd ((n : ℝ) + 1) -
        TiltedIsing.testPairing (μd : Measure (ℤ × ℤ → ℤ))
          ⟨n + 1, Nat.succ_pos n⟩ (fun x => f (A x)) (matchingHeight M)| := by
    have hEq : X n M =
        (TiltedIsing.testPairing (μφ : Measure (ℤ × ℤ → ℤ))
          ⟨n + 1, Nat.succ_pos n⟩ f (physicalPalmReferenceHeight M) -
          coordinateChangeReferenceIntegral M (coordinateChangeAlpha L) Fp ((n : ℝ) + 1)) +
    (hmsosDiagonalSurfaceInterpolationPairing L M Fd ((n : ℝ) + 1) -
          TiltedIsing.testPairing (μd : Measure (ℤ × ℤ → ℤ))
            ⟨n + 1, Nat.succ_pos n⟩ (fun x => f (A x)) (matchingHeight M)) := by
      dsimp [X]
      rw [hμd, hchart']
      ring
    rw [hEq]
    exact abs_add_le _ _
  have hbound : |X n M| < ε := by linarith [hsuccessValue', hIabs, htri']
  simpa [Real.norm_eq_abs] using hbound

/-- The diagonal frozen scalar pairings converge jointly under the physical Palm law. We first
transfer every bounded-Lipschitz expectation through the proved root-conditioning estimate, then
use the bounded-Lipschitz characterization of weak convergence in finite dimension. -/
private theorem hmsosDiagonalFrozenVector_tendstoInDistributionPalm
    (L : StationaryErgodicLozengeLaw) (hMix : HmsosMixingLozengeLaw L)
    (μP : ProbabilityMeasure TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hμP : (μP : Measure TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) =
      hmsosTransferPalmMeasure L)
    (μd : ProbabilityMeasure (ℤ × ℤ → ℤ))
    (hμd : (μd : Measure (ℤ × ℤ → ℤ)) = L.measure.map matchingHeight)
    (σd : ℝ) (Ld : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hdiag : TiltedIsing.HasGFFScalingLimit μd σd Ld)
    (m : ℕ) (F : Fin m → DiagonalPoint → ℝ)
    (hF : ∀ i, Continuous (F i)) (hcompact : ∀ i, HasCompactSupport (F i))
    (hzero : ∀ i, ∫ t, F i t = 0)
    (htests : ∀ i, ContDiff ℝ ∞ (coordinateChangeProductTest (F i)) ∧
      HasCompactSupport (coordinateChangeProductTest (F i)) ∧
      ∫ u, coordinateChangeProductTest (F i) u = 0) :
    TendstoInDistribution
      (fun n M => (WithLp.toLp 2 (fun i => TiltedIsing.testPairing
        (μd : Measure (ℤ × ℤ → ℤ)) ⟨n + 1, Nat.succ_pos n⟩
        (coordinateChangeProductTest (F i)) (matchingHeight M)) :
          EuclideanSpace ℝ (Fin m)))
      atTop id (fun _ => (μP : Measure TiltedIsing.Impl.Dimers.PlaneHoneycombMatching))
      (ProbabilityTheory.multivariateGaussian 0
        (Matrix.of fun i j => TiltedIsing.gffCovariance σd Ld
          (coordinateChangeProductTest (F i))
          (coordinateChangeProductTest (F j)))) := by
  classical
  letI : IsProbabilityMeasure L.measure := L.probability
  letI : IsProbabilityMeasure (hmsosTransferPalmMeasure L) :=
    hmsosTransferPalmMeasure_isProbabilityMeasure L
  let kN : ℕ → ℕ+ := fun n => ⟨n + 1, Nat.succ_pos n⟩
  let R : Fin m → ℕ := fun i => Classical.choose
    (hmsosDiagonalTest_exists_supportNatRadius (F i) (hcompact i))
  have hR : ∀ i t, t ∈ tsupport (F i) → ‖t‖ ≤ (R i : ℝ) := by
    intro i t ht
    exact Classical.choose_spec
      (hmsosDiagonalTest_exists_supportNatRadius (F i) (hcompact i)) t ht
  let X : ℕ → TiltedIsing.Impl.Dimers.PlaneHoneycombMatching →
      WithLp 2 (Fin m → ℝ) := fun n M =>
    WithLp.toLp 2 (fun i => TiltedIsing.testPairing
      (μd : Measure (ℤ × ℤ → ℤ)) (kN n)
      (coordinateChangeProductTest (F i)) (matchingHeight M))
  have hXmeas : ∀ n, Measurable (X n) := by
    intro n
    apply (PiLp.lipschitzWith_toLp (p := (2 : ℝ≥0∞))
      (β := fun _ : Fin m => ℝ)).continuous.measurable.comp
    apply measurable_pi_iff.mpr
    intro i
    have hpair := hmsosProductTestPairing_measurable
      (μd : Measure (ℤ × ℤ → ℤ)) (kN n) (F i) (hF i) (hcompact i)
    exact hpair.comp hmsosMatchingHeightField_measurable_forFidi
  let V : ℕ → Lp (Fin m → ℝ) 2 L.measure := fun n =>
    coordinateChangeFiniteVectorL2 L m (fun i =>
      hmsosDiagonalFrozenTestPairingL2 L (kN n) (F i) (R i))
  have hVcoe (n : ℕ) :
      (V n : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching → Fin m → ℝ) =ᵐ[L.measure]
        fun M i => TiltedIsing.testPairing
          (μd : Measure (ℤ × ℤ → ℤ)) (kN n)
          (coordinateChangeProductTest (F i)) (matchingHeight M) := by
    have hvec := (MemLp.of_eval (fun i => Lp.memLp
      (hmsosDiagonalFrozenTestPairingL2 L (kN n) (F i) (R i)))).coeFn_toLp
    have hpair (i : Fin m) := hmsosDiagonalFrozenTestPairingL2_ae_eq_testPairing
      L (kN n) (F i) (R i) (hR i)
    have hpairAll : ∀ᵐ M ∂L.measure, ∀ i : Fin m,
        hmsosDiagonalFrozenTestPairingL2 L (kN n) (F i) (R i) M =
          TiltedIsing.testPairing (μd : Measure (ℤ × ℤ → ℤ)) (kN n)
            (coordinateChangeProductTest (F i)) (matchingHeight M) := by
      rw [ae_all_iff]
      intro i
      filter_upwards [hpair i] with M hM
      simpa [hμd] using hM
    filter_upwards [hvec, hpairAll] with M hM hpair
    calc
      V n M = fun i => hmsosDiagonalFrozenTestPairingL2 L (kN n) (F i) (R i) M := hM
      _ = fun i => TiltedIsing.testPairing (μd : Measure (ℤ × ℤ → ℤ)) (kN n)
          (coordinateChangeProductTest (F i)) (matchingHeight M) := by
        funext i
        exact hpair i
  let νG : ProbabilityMeasure (WithLp 2 (Fin m → ℝ)) :=
    ⟨ProbabilityTheory.multivariateGaussian 0
      (Matrix.of fun i j => TiltedIsing.gffCovariance σd Ld
        (coordinateChangeProductTest (F i))
        (coordinateChangeProductTest (F j))), inferInstance⟩
  have hweak : Tendsto (fun n => μP.map (X n)) atTop (𝓝 νG) := by
    rw [MeasureTheory.tendsto_iff_forall_lipschitz_integral_tendsto]
    intro ψ hψbound hψlip
    obtain ⟨B, hBbound⟩ := hψbound
    obtain ⟨C, hψ⟩ := hψlip
    have hB : 0 ≤ B := by
      have h := hBbound (0 : EuclideanSpace ℝ (Fin m)) 0
      simpa using h
    let Ψ : (Fin m → ℝ) → ℝ := fun x =>
      ψ (WithLp.toLp 2 x) - ψ 0
    let CΨ : ℝ≥0 := C * ((Fintype.card (Fin m) : ℝ≥0) ^
      (1 / (2 : ℝ≥0∞)).toReal)
    have hΨ : LipschitzWith CΨ Ψ := by
      have hraw : LipschitzWith CΨ
          (ψ ∘ WithLp.toLp 2) := by
        have hcomp := hψ.comp (PiLp.lipschitzWith_toLp
          (p := (2 : ℝ≥0∞)) (β := fun _ : Fin m => ℝ))
        exact hcomp
      apply LipschitzWith.of_dist_le_mul
      intro x y
      change dist (ψ (WithLp.toLp 2 x) - ψ 0)
        (ψ (WithLp.toLp 2 y) - ψ 0) ≤ (CΨ : ℝ) * dist x y
      simpa [Ψ, Real.dist_eq] using hraw.dist_le_mul x y
    have hΨbound : ∀ x, |Ψ x| ≤ B := by
      intro x
      have h := hBbound (WithLp.toLp 2 x) 0
      simpa [Ψ, Real.dist_eq] using h
    have hUncond := hmsosDiagonalFrozenFiniteVector_unconditionedBL_tendsto
      L μd hμd σd Ld hdiag m F hF hcompact hzero htests CΨ Ψ hΨ B hB hΨbound
    have hUncond' : Tendsto (fun n => ergodicCorrectionFieldMean
        (coordinateChangeFiniteVectorObservable L CΨ Ψ hΨ
          (coordinateChangeFiniteVectorL2 L m (fun i =>
            hmsosDiagonalFrozenTestPairingL2 L (kN n) (F i) (R i))))) atTop
        (𝓝 (∫ x, Ψ x ∂ProbabilityTheory.multivariateGaussian 0
          (Matrix.of fun i j => TiltedIsing.gffCovariance σd Ld
            (coordinateChangeProductTest (F i))
            (coordinateChangeProductTest (F j))))) := by
      simpa [Ψ, kN, R, WithLp.toLp_ofLp, WithLp.ofLp_toLp] using hUncond
    have hPalmMean := hmsosDiagonalFrozenFiniteVectorPalmMean_tendsto_to_limit
      L hMix m F hF hcompact hzero R hR CΨ Ψ hΨ B hB hΨbound _ hUncond'
    have hcenterInt : ∀ n, Integrable (fun x : EuclideanSpace ℝ (Fin m) =>
        ψ x - ψ 0) (μP.map (X n)) := by
      intro n
      apply Integrable.of_bound
        ((hψ.continuous.sub continuous_const).measurable.aestronglyMeasurable)
        B
      filter_upwards [] with x
      have hh := hBbound x 0
      simpa [Real.norm_eq_abs, Real.dist_eq] using hh
    have hcenterGauss : Integrable (fun x : EuclideanSpace ℝ (Fin m) =>
        ψ x - ψ 0) (νG : Measure (EuclideanSpace ℝ (Fin m))) := by
      apply Integrable.of_bound
        ((hψ.continuous.sub continuous_const).measurable.aestronglyMeasurable)
        B
      filter_upwards [] with x
      have hh := hBbound x 0
      simpa [Real.norm_eq_abs, Real.dist_eq] using hh
    have hmeanEq (n : ℕ) :
        coordinateChangePalmRootConditionalMean L
          (coordinateChangeFiniteVectorObservable L CΨ Ψ hΨ (V n)) =
        ∫ x, (ψ x - ψ 0) ∂(μP.map (X n)) := by
      have hobs := (coordinateChangeFiniteVectorCenteredFunction_lipschitz Ψ hΨ).coeFn_compLp
        (coordinateChangeFiniteVectorCenteredFunction_zero Ψ) (V n)
      have hobsAE :
          (coordinateChangeFiniteVectorObservable L CΨ Ψ hΨ (V n) :
            TiltedIsing.Impl.Dimers.PlaneHoneycombMatching → ℝ) =ᵐ[L.measure]
            fun M => ψ (X n M) - ψ 0 := by
        filter_upwards [hobs, hVcoe n] with M hobs hV
        simpa [coordinateChangeFiniteVectorObservable,
          coordinateChangeFiniteVectorCenteredFunction, Ψ, X, kN, hV,
          WithLp.ofLp_toLp] using hobs
      have hobsPalm :
          (coordinateChangeFiniteVectorObservable L CΨ Ψ hΨ (V n) :
            TiltedIsing.Impl.Dimers.PlaneHoneycombMatching → ℝ) =ᵐ[(μP : Measure _)]
            fun M => ψ (X n M) - ψ 0 := by
        have hobsPalmRaw :
            (coordinateChangeFiniteVectorObservable L CΨ Ψ hΨ (V n) :
              TiltedIsing.Impl.Dimers.PlaneHoneycombMatching → ℝ) =ᵐ[hmsosTransferPalmMeasure L]
              fun M => ψ (X n M) - ψ 0 := by
          rw [hmsosTransferPalmMeasure_eq_section L]
          exact Measure.ae_smul_measure (ae_restrict_of_ae hobsAE) _
        rw [hμP]
        exact hobsPalmRaw
      calc
        _ = ∫ M, coordinateChangeFiniteVectorObservable L CΨ Ψ hΨ (V n) M
              ∂hmsosTransferPalmMeasure L :=
                coordinateChangePalmRootConditionalMean_eq_integral_transferPalm L _
        _ = ∫ M, ψ (X n M) - ψ 0 ∂(μP : Measure _) := by
              rw [← hμP]
              exact integral_congr_ae hobsPalm
        _ = _ := by
          exact (integral_map (hXmeas n).aemeasurable
            ((hψ.continuous.sub continuous_const).aestronglyMeasurable)).symm
    have hrawCenter n :
        (∫ x, ψ x ∂((μP.map (X n) : ProbabilityMeasure _) : Measure _)) =
          (∫ x, (ψ x - ψ 0) ∂((μP.map (X n) : ProbabilityMeasure _) : Measure _)) + ψ 0 := by
      have hψint : Integrable ψ ((μP.map (X n) : ProbabilityMeasure _) : Measure _) := by
        have hsum := (hcenterInt n).add (integrable_const (ψ 0))
        convert hsum using 1 <;> ext x <;> simp
      rw [integral_sub hψint (integrable_const (ψ 0)), integral_const]
      simp
    have hrawCenterLimit :
        (∫ x, ψ x ∂(νG : Measure (EuclideanSpace ℝ (Fin m))) ) =
          (∫ x, (ψ x - ψ 0) ∂(νG : Measure (EuclideanSpace ℝ (Fin m)))) + ψ 0 := by
      have hψint : Integrable ψ (νG : Measure (EuclideanSpace ℝ (Fin m))) := by
        have hsum := hcenterGauss.add (integrable_const (ψ 0))
        convert hsum using 1 <;> ext x <;> simp
      rw [integral_sub hψint (integrable_const (ψ 0)), integral_const]
      letI : IsProbabilityMeasure (νG : Measure (EuclideanSpace ℝ (Fin m))) := νG.property
      simp [measure_univ]
    have hcenterTendsto : Tendsto (fun n => ∫ x, (ψ x - ψ 0) ∂(μP.map (X n)))
        atTop (𝓝 (∫ x, (ψ x - ψ 0) ∂(νG : Measure (EuclideanSpace ℝ (Fin m))))) := by
      simpa [hmeanEq, V, kN, νG] using hPalmMean
    have hrawTendsto := hcenterTendsto.add_const (ψ 0)
    simpa only [hrawCenter, hrawCenterLimit] using hrawTendsto
  refine ⟨?_, measurable_id.aemeasurable, ?_⟩
  · intro n
    simpa [X, kN] using (hXmeas n).aemeasurable
  · simpa [X, kN, νG, ProbabilityMeasure.map, Measure.map_id] using hweak

/-- Transfer the diagonal finite-dimensional limit to the actual Palm reference-height law.
The cell interpolation comparison is applied coordinatewise as a scalar convergence-in-measure
statement; the finite-vector Slutsky theorem then gives the physical test vector. -/
theorem hmsosPhysicalReferenceHasGFFScalingLimit
    (L : StationaryErgodicLozengeLaw) (hMix : HmsosMixingLozengeLaw L)
    (hvar : HmsosDiagonalHeightSecondMoment L)
    (μd μφ : ProbabilityMeasure (ℤ × ℤ → ℤ))
    (hμd : (μd : Measure (ℤ × ℤ → ℤ)) = L.measure.map matchingHeight)
    (hμφ : (μφ : Measure (ℤ × ℤ → ℤ)) =
      (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight)
    (σd : ℝ) (Ld A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hA : HmsosPhysicalCoordinateMap L A)
    (hdiag : TiltedIsing.HasGFFScalingLimit μd σd Ld) :
    TiltedIsing.HasGFFScalingLimit μφ
      (σd / lozengeOrientationDensity L 2) (A.symm.trans Ld) := by
  classical
  letI : IsProbabilityMeasure L.measure := L.probability
  letI : IsProbabilityMeasure (hmsosTransferPalmMeasure L) :=
    hmsosTransferPalmMeasure_isProbabilityMeasure L
  intro m f hf
  let F : Fin m → DiagonalPoint → ℝ := fun i => hmsosDiagonalPullbackTest L A (f i)
  have hFinfo (i : Fin m) := hmsosDiagonalPullbackTest_admissible L A (f i)
    (hf i).1 (hf i).2.1 (hf i).2.2
  have hprod (i : Fin m) : coordinateChangeProductTest (F i) =
      fun x => f i (A x) := by
    exact hmsosDiagonalPullbackTest_product L A hA (f i)
  have htests (i : Fin m) :
      ContDiff ℝ ∞ (coordinateChangeProductTest (F i)) ∧
        HasCompactSupport (coordinateChangeProductTest (F i)) ∧
        ∫ x, coordinateChangeProductTest (F i) x = 0 := by
    rw [hprod i]
    exact ⟨ContDiff.comp_continuousLinearMap (f := f i)
        (g := A.toContinuousLinearMap) (hf i).1,
      (hf i).2.1.comp_homeomorph A.toContinuousLinearEquiv.toHomeomorph,
      hmsosPullbackSmoothTest_integral_zero A
        ⟨⟨f i, (hf i).1, (hf i).2.1⟩, (hf i).2.2⟩⟩
  have hdiagTests := hdiag m (fun i => coordinateChangeProductTest (F i)) htests
  have hcov : Matrix.of (fun i j => TiltedIsing.gffCovariance σd Ld
      (coordinateChangeProductTest (F i)) (coordinateChangeProductTest (F j))) =
      Matrix.of (fun i j => TiltedIsing.gffCovariance
        (σd / lozengeOrientationDensity L 2) (A.symm.trans Ld) (f i) (f j)) := by
    ext i j
    change TiltedIsing.gffCovariance σd Ld
      (coordinateChangeProductTest (F i)) (coordinateChangeProductTest (F j)) = _
    rw [hprod i, hprod j]
    exact hmsos_reference_gffCovariance_pullback_function L σd Ld A hA (f i) (f j)
  have hpsd : (Matrix.of (fun i j => TiltedIsing.gffCovariance
      (σd / lozengeOrientationDensity L 2) (A.symm.trans Ld) (f i) (f j))).PosSemidef := by
    rw [← hcov]
    exact hdiagTests.1
  let μP : ProbabilityMeasure TiltedIsing.Impl.Dimers.PlaneHoneycombMatching :=
    ⟨hmsosTransferPalmMeasure L, hmsosTransferPalmMeasure_isProbabilityMeasure L⟩
  have hμP : (μP : Measure TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) =
      hmsosTransferPalmMeasure L := rfl
  let X : ℕ → TiltedIsing.Impl.Dimers.PlaneHoneycombMatching →
      EuclideanSpace ℝ (Fin m) := fun n M => WithLp.toLp 2 (fun i =>
        TiltedIsing.testPairing (μd : Measure (ℤ × ℤ → ℤ))
          ⟨n + 1, Nat.succ_pos n⟩ (coordinateChangeProductTest (F i))
          (matchingHeight M))
  let YHeight : ℕ → (ℤ × ℤ → ℤ) → EuclideanSpace ℝ (Fin m) := fun n h =>
    WithLp.toLp 2 (fun i => TiltedIsing.testPairing (μφ : Measure (ℤ × ℤ → ℤ))
      ⟨n + 1, Nat.succ_pos n⟩ (f i) h)
  let Y : ℕ → TiltedIsing.Impl.Dimers.PlaneHoneycombMatching →
      EuclideanSpace ℝ (Fin m) := fun n M => YHeight n (physicalPalmReferenceHeight M)
  have hXdist := hmsosDiagonalFrozenVector_tendstoInDistributionPalm
    L hMix μP hμP μd hμd σd Ld hdiag m F
    (fun i => (hFinfo i).1.continuous) (fun i => (hFinfo i).2.1)
    (fun i => (hFinfo i).2.2) htests
  have hcoord : ∀ i : Fin m, TendstoInMeasure (hmsosTransferPalmMeasure L)
      (fun n M => (WithLp.ofLp (Y n M - X n M)) i) atTop (fun _ => 0) := by
    intro i
    have herr := hmsosPhysicalTestCoordinateError_tendstoInMeasure_restrictPalm
      L hMix hvar μd μφ hμd hμφ A hA (f i) (hf i).1 (hf i).2.1 (hf i).2.2
    have hpalm := hmsosScalarTendstoInMeasure_normalizedPalm L
      (fun n M => TiltedIsing.testPairing (μφ : Measure (ℤ × ℤ → ℤ))
          ⟨n + 1, Nat.succ_pos n⟩ (f i) (physicalPalmReferenceHeight M) -
        TiltedIsing.testPairing (μd : Measure (ℤ × ℤ → ℤ))
          ⟨n + 1, Nat.succ_pos n⟩ (fun x => f i (A x)) (matchingHeight M)) herr
    simpa [Y, YHeight, X, hprod i, WithLp.ofLp_toLp] using hpalm
  letI : IsProbabilityMeasure (hmsosTransferPalmMeasure L) :=
    hmsosTransferPalmMeasure_isProbabilityMeasure L
  have herror := hmsosFiniteVectorTendstoInMeasure_of_coordinateErrors
    (hmsosTransferPalmMeasure L) m X Y hcoord
  have hYmeas : ∀ n, Measurable (Y n) := by
    intro n
    apply (PiLp.lipschitzWith_toLp (p := (2 : ℝ≥0∞))
      (β := fun _ : Fin m => ℝ)).continuous.measurable.comp
    apply measurable_pi_iff.mpr
    intro i
    let Fp := hmsosPhysicalTestInDiagonalCoordinates (f i)
    have hFp := hmsosPhysicalTestInDiagonalCoordinates_admissible
      (f i) (hf i).1 (hf i).2.1 (hf i).2.2
    have hpair := hmsosProductTestPairing_measurable
      (μφ : Measure (ℤ × ℤ → ℤ)) ⟨n + 1, Nat.succ_pos n⟩ Fp
      hFp.1.continuous hFp.2.1
    have hpair' := hpair.comp hmsosPhysicalPalmReferenceHeight_measurable
    change Measurable (fun M => TiltedIsing.testPairing
      (μφ : Measure (ℤ × ℤ → ℤ)) ⟨n + 1, Nat.succ_pos n⟩ (f i)
      (physicalPalmReferenceHeight M))
    simpa [Fp, Function.comp_def, hmsosPhysicalProductTest_eq] using hpair'
  let νG : ProbabilityMeasure (EuclideanSpace ℝ (Fin m)) :=
    ⟨ProbabilityTheory.multivariateGaussian 0
      (Matrix.of fun i j => TiltedIsing.gffCovariance σd Ld
        (coordinateChangeProductTest (F i)) (coordinateChangeProductTest (F j))),
      inferInstance⟩
  have hslut := hmsosFiniteVectorTendstoInDistribution_of_vectorError
    (hmsosTransferPalmMeasure L) X Y id νG hXdist herror
    (fun n => (hYmeas n).aemeasurable)
  letI : IsProbabilityMeasure (μφ : Measure (ℤ × ℤ → ℤ)) := μφ.property
  have hheightmeas : ∀ n, Measurable (YHeight n) := by
    intro n
    apply (PiLp.lipschitzWith_toLp (p := (2 : ℝ≥0∞))
      (β := fun _ : Fin m => ℝ)).continuous.measurable.comp
    apply measurable_pi_iff.mpr
    intro i
    let Fp := hmsosPhysicalTestInDiagonalCoordinates (f i)
    have hFp := hmsosPhysicalTestInDiagonalCoordinates_admissible
      (f i) (hf i).1 (hf i).2.1 (hf i).2.2
    have hpair := hmsosProductTestPairing_measurable
      (μφ : Measure (ℤ × ℤ → ℤ)) ⟨n + 1, Nat.succ_pos n⟩ Fp
      hFp.1.continuous hFp.2.1
    simpa [Fp, hmsosPhysicalProductTest_eq] using hpair
  have hLaw (n : ℕ) :
      ((μφ : Measure (ℤ × ℤ → ℤ)).map (YHeight n)) =
        ((μP : Measure TiltedIsing.Impl.Dimers.PlaneHoneycombMatching).map (Y n)) := by
    rw [hμφ, ← hμP]
    rw [Measure.map_map (hheightmeas n)
      hmsosPhysicalPalmReferenceHeight_measurable]
    rfl
  have hseq : (fun n => (μφ : ProbabilityMeasure (ℤ × ℤ → ℤ)).map (YHeight n)) =
      fun n => μP.map (Y n) := by
    funext n
    apply Subtype.ext
    exact hLaw n
  have hseqT : (fun n =>
      (⟨Measure.map (YHeight n) (μφ : Measure (ℤ × ℤ → ℤ)), inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin m)))) =
      fun n =>
      (⟨Measure.map (Y n) (hmsosTransferPalmMeasure L), inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin m))) := by
    funext n
    apply Subtype.ext
    simpa [μP] using hLaw n
  have hlimit : TendstoInDistribution YHeight atTop id
      (fun _ => (μφ : Measure (ℤ × ℤ → ℤ)))
      (ProbabilityTheory.multivariateGaussian 0
        (Matrix.of fun i j => TiltedIsing.gffCovariance
          (σd / lozengeOrientationDensity L 2) (A.symm.trans Ld) (f i) (f j))) := by
    refine ⟨fun n => (hheightmeas n).aemeasurable,
      measurable_id.aemeasurable, ?_⟩
    have hT := hslut.tendsto
    rw [← hseqT] at hT
    have hν : (ProbabilityTheory.multivariateGaussian 0
        (Matrix.of fun i j => TiltedIsing.gffCovariance σd Ld
          (coordinateChangeProductTest (F i)) (coordinateChangeProductTest (F j)))) =
        ProbabilityTheory.multivariateGaussian 0
          (Matrix.of fun i j => TiltedIsing.gffCovariance
            (σd / lozengeOrientationDensity L 2) (A.symm.trans Ld) (f i) (f j)) := by
      rw [hcov]
    simpa [νG, hν, ProbabilityMeasure.map, Measure.map_id] using hT
  let YPlus : ℕ+ → (ℤ × ℤ → ℤ) → EuclideanSpace ℝ (Fin m) := fun k h =>
    WithLp.toLp 2 (fun i => TiltedIsing.testPairing
      (μφ : Measure (ℤ × ℤ → ℤ)) k (f i) h)
  have hPlusMeas : ∀ k, Measurable (YPlus k) := by
    intro k
    apply (PiLp.lipschitzWith_toLp (p := (2 : ℝ≥0∞))
      (β := fun _ : Fin m => ℝ)).continuous.measurable.comp
    apply measurable_pi_iff.mpr
    intro i
    let Fp := hmsosPhysicalTestInDiagonalCoordinates (f i)
    have hFp := hmsosPhysicalTestInDiagonalCoordinates_admissible
      (f i) (hf i).1 (hf i).2.1 (hf i).2.2
    have hpair := hmsosProductTestPairing_measurable
      (μφ : Measure (ℤ × ℤ → ℤ)) k Fp hFp.1.continuous hFp.2.1
    simpa [YPlus, Fp, hmsosPhysicalProductTest_eq] using hpair
  have hPlus : TendstoInDistribution YPlus atTop id
      (fun _ => (μφ : Measure (ℤ × ℤ → ℤ)))
      (ProbabilityTheory.multivariateGaussian 0
        (Matrix.of fun i j => TiltedIsing.gffCovariance
          (σd / lozengeOrientationDensity L 2) (A.symm.trans Ld) (f i) (f j))) := by
    refine ⟨fun k => (hPlusMeas k).aemeasurable,
      measurable_id.aemeasurable, ?_⟩
    have ht := hlimit.tendsto.comp OrderIso.pnatIsoNat.tendsto_atTop
    have hscale (k : ℕ+) :
        (⟨OrderIso.pnatIsoNat k + 1, Nat.succ_pos _⟩ : ℕ+) = k := by
      apply PNat.coe_inj.mp
      change OrderIso.pnatIsoNat k + 1 = (k : ℕ)
      change PNat.natPred k + 1 = (k : ℕ)
      exact PNat.natPred_add_one k
    have hseq : (fun k : ℕ+ => YHeight (OrderIso.pnatIsoNat k)) = YPlus := by
      funext k
      funext h
      apply congrArg (WithLp.toLp 2)
      funext i
      change TiltedIsing.testPairing (μφ : Measure (ℤ × ℤ → ℤ))
        ⟨OrderIso.pnatIsoNat k + 1, Nat.succ_pos _⟩ (f i) h =
        TiltedIsing.testPairing (μφ : Measure (ℤ × ℤ → ℤ)) k (f i) h
      rw [hscale k]
    have hmapseq :
        (fun k : ℕ+ =>
          (⟨Measure.map (YHeight (OrderIso.pnatIsoNat k))
            (μφ : Measure (ℤ × ℤ → ℤ)), inferInstance⟩ :
            ProbabilityMeasure (EuclideanSpace ℝ (Fin m)))) =
        fun k =>
          (⟨Measure.map (YPlus k) (μφ : Measure (ℤ × ℤ → ℤ)), inferInstance⟩ :
            ProbabilityMeasure (EuclideanSpace ℝ (Fin m))) := by
      funext k
      apply Subtype.ext
      exact congrArg (fun g => Measure.map g
        (μφ : Measure (ℤ × ℤ → ℤ))) (congrFun hseq k)
    change Tendsto (fun k : ℕ+ =>
      (⟨Measure.map (YHeight (OrderIso.pnatIsoNat k))
        (μφ : Measure (ℤ × ℤ → ℤ)), inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin m)))) atTop _ at ht
    rw [hmapseq] at ht
    exact ht
  simpa [YPlus] using And.intro hpsd hPlus

end TiltedIsing.Impl.Transfer

end
