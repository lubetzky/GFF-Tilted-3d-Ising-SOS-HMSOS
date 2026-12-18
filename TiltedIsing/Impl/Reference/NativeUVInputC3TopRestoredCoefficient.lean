-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopFourierBand
import all TiltedIsing.Impl.RG.ReferenceUVTorusLabeledFourierUniqueness
import Mathlib.Tactic
import TiltedIsing.Impl.RG.ReferenceUVDensityPairing
import TiltedIsing.Impl.RG.ReferenceUVKernelTestPairing
import TiltedIsing.Impl.RG.ReferenceUVTorusBareLift
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientRestore
import TiltedIsing.Impl.RG.ReferenceUVTorusContractionSigns
import TiltedIsing.Impl.RG.ReferenceUVTorusRestoredTests
import TiltedIsing.Impl.RG.ReferenceUVTorusSignedRestoration
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellTwist
import TiltedIsing.Impl.Reference.NativeUVInputC3BandSplit
import TiltedIsing.Impl.Reference.NativeUVInputC3BareRestoration
import TiltedIsing.Impl.Reference.NativeUVInputC3SelectedFourier
import all TiltedIsing.Impl.Reference.NativeUVInputC3LiftSigns
import all TiltedIsing.Impl.Reference.NativeUVInputC3MarkedExpansion
import all TiltedIsing.Impl.Reference.NativeUVInputC3RestoredCoefficient
import all TiltedIsing.Impl.Reference.NativeUVInputC3RestoredMeasure

/-! # Signed Haar restoration with the transported upper cutoff -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Each finite-band term has the same antiperiodic character, so a change
of lift acts on the C.3 band by the exact image sign. -/
theorem nativeUVC3TopSpatialBand_add_image (L : ℝ) (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (χ : Bool) (x : ℝ × ℝ) (a : ℤ × ℤ) :
    nativeUVC3TopSpatialBand L hL top h M χ (x + referenceUV_imageDisplacement L a) =
      referenceDensityTorusImageSign a * nativeUVC3TopSpatialBand L hL top h M χ x := by
  have hd : referenceUV_imageDisplacement L a = (L * (a.1 : ℝ), L * (a.2 : ℝ)) := rfl
  simp only [nativeUVC3TopSpatialBand, hd, referenceTorus_rawPhase_add_image L hL]
  rw [mul_left_comm (referenceDensityTorusImageSign a)]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_left_comm]

/-- A lift change multiplies the black row and white column by separate
image signs. Both signs are present before any BBF determinant is expanded. -/
theorem nativeUVC3TopOccurrenceCovariance_add_images {q : ℕ}
    (L : ℝ) (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (χ χ' : Fin q → Bool)
    (x y : Fin q → ℝ × ℝ) (a b : Fin q → ℤ × ℤ) (i j : Fin q) :
    nativeUVC3TopOccurrenceCovariance L hL top h M χ χ'
      (fun k => x k + referenceUV_imageDisplacement L (a k))
      (fun k => y k + referenceUV_imageDisplacement L (b k)) i j =
      referenceDensityTorusImageSign (a i) *
        nativeUVC3TopOccurrenceCovariance L hL top h M χ χ' x y i j *
        referenceDensityTorusImageSign (b j) := by
  simp only [nativeUVC3TopOccurrenceCovariance, Matrix.of_apply]
  split_ifs
  · have hshift : (x i + referenceUV_imageDisplacement L (a i)) -
          (y j + referenceUV_imageDisplacement L (b j)) =
        (x i-y j) + referenceUV_imageDisplacement L (a i-b j) := by
      ext <;> simp only [referenceUV_imageDisplacement, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, Int.cast_sub] <;> ring
    rw [hshift, nativeUVC3TopSpatialBand_add_image, imageSign_sub]
    ring
  · simp

/-- Each signed BBF mark retains the product of the image signs of all
contracted endpoints. The residue and the explicit tree edges together
account for every endpoint exactly once. -/
theorem nativeUVC3TopMarkedDensity_add_images
    {V : Type*} [Fintype V] [LinearOrder V] {q d t : ℕ}
    (A : GaussianOccurrenceFamily V (q+q+t)) (e : Fin t → GeneratorSpace d)
    (u : Finset (Fin (2*d))) (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length)
    (L : ℝ) (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (χ χ' : Fin q → Bool)
    (x y : Fin q → ℝ × ℝ) (a b : Fin q → ℤ × ℤ) :
    let C := nativeUVC3TopOccurrenceCovariance L hL top h M χ χ' x y
    let D := nativeUVC3TopOccurrenceCovariance L hL top h M χ χ'
      (fun k => x k + referenceUV_imageDisplacement L (a k))
      (fun k => y k + referenceUV_imageDisplacement L (b k))
    referenceUV_markedDensity A id id e D u S H =
      ((∏ i, referenceDensityTorusImageSign (a i)) * ∏ j, referenceDensityTorusImageSign (b j)) *
        referenceUV_markedDensity A id id e C u S H := by
  intro C D
  let F := (∏ i, referenceDensityTorusImageSign (a i)) * ∏ j, referenceDensityTorusImageSign (b j)
  let K := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
  have hcontract :
      contractionCovarianceProduct D H *
        (∫ s in K, (wickResidualMatrix S A.blackVertex A.whiteVertex D s H).det) =
      F * (contractionCovarianceProduct C H *
        ∫ s in K, (wickResidualMatrix S A.blackVertex A.whiteVertex C s H).det) := by
    simp only [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
    intro s _
    exact referenceUV_bbfContraction_mul_endpointFactors S H A.blackVertex A.whiteVertex
      C D _ _ (nativeUVC3TopOccurrenceCovariance_add_images L hL top h M χ χ' x y a b) s
  change referenceUV_markedDensity A id id e D u S H =
    F * referenceUV_markedDensity A id id e C u S H
  simp only [referenceUV_markedDensity, Matrix.submatrix_id_id, map_smul, smul_eq_mul]
  rw [mul_assoc (A.wickSign * (contractionHistorySign H : ℂ)), hcontract]
  ring

/-- One marked tree density of the actual selected C.3 band coefficient. -/
noncomputable def nativeUVC3TopBareMarkedDensity
    {r q f : ℕ} (L : ℝ) (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (S : Finset (ForestPair (Fin (r+q))))
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) (x : ReferenceUVBarePositions r q) : ℂ :=
  let A := referenceUV_bareSelectedCoefficient L v χ s j
  referenceUV_markedDensity A.occurrences id id (A.retainedProbes x)
    (nativeUVC3TopOccurrenceCovariance L hL top h M A.blackChirality A.whiteChirality
      (A.blackPosition x) (A.whitePosition x)) A.monomial S H

/-- Each bare density contributes two occurrences at its site. The
contracted endpoint phases therefore give the outgoing character,
with the retained slots counted separately even at equal positions. -/
theorem nativeUVC3TopBareMarkedDensity_add_siteImages
    {r q f : ℕ} (L : ℝ) (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (S : Finset (ForestPair (Fin (r+q))))
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length)
    (x : ReferenceUVBarePositions r q) (a : Fin (2*r+q) → ℤ × ℤ) :
    nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H
      (fun i => x i + referenceUV_imageDisplacement L (a i)) =
      referenceUV_liftSign (a ∘ referenceUV_bareOutputSites s) *
        nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H x := by
  let role := referenceUV_bareRole s.val
  let k := firstTreeRoleCount role .fastBlack
  have hs := (Finset.mem_filter.mp s.property).2
  let e := (firstTreeBalancedRoleEnum role hs.1).trans
    (jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm
  let site := referenceUV_bareSite ∘ e
  let b := fun i : Fin k => site (Fin.castAdd _ (Fin.castAdd k i))
  let w := fun i : Fin k => site (Fin.castAdd _ (Fin.natAdd k i))
  let B := ∏ i : Fin k, referenceDensityTorusImageSign (a (b i))
  let W := ∏ i : Fin k, referenceDensityTorusImageSign (a (w i))
  let E := ∏ i : Fin f, referenceDensityTorusImageSign
    (a (referenceUV_bareSite (referenceUV_bareRetainedSlot s i)))
  have hprod : B * W * E = 1 := by
    have hp := (Fintype.prod_equiv e _ (fun (z : JetKernelOneStepInputSlots
      (referenceUV_bareDegree r q)) => referenceDensityTorusImageSign
        (a (referenceUV_bareSite z))) (fun _ => rfl)).trans (referenceUV_bareSiteSign_prod a)
    rw [Fin.prod_univ_add, Fin.prod_univ_add] at hp
    have he : (∏ i : Fin (firstTreeRoleCount role .external),
        referenceDensityTorusImageSign (a (site (Fin.natAdd (k+k) i)))) = E := by
      apply Fintype.prod_equiv (finCongr hs.2)
      intro i
      simp only [referenceUV_bareRetainedSlot, Function.comp_apply, site, e,
        Equiv.trans_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
      rfl
    change B * W * (∏ i : Fin (firstTreeRoleCount role .external),
      referenceDensityTorusImageSign (a (site (Fin.natAdd (k+k) i)))) = 1 at hp
    rw [he] at hp
    exact hp
  have he : E ^ 2 = 1 := by
    rw [show E ^ 2 =
        ∏ i : Fin f, referenceDensityTorusImageSign
          (a (referenceUV_bareSite (referenceUV_bareRetainedSlot s i))) ^ 2 by
      simp only [E, pow_two, Finset.prod_mul_distrib]]
    simp [referenceUV_imageSign_sq]
  have hsign : B * W = E := by
    calc
      B * W = (B * W) * E ^ 2 := by rw [he, mul_one]
      _ = (B * W * E) * E := by ring
      _ = E := by rw [hprod, one_mul]
  dsimp only [nativeUVC3TopBareMarkedDensity]
  rw [show referenceUV_liftSign (a ∘ referenceUV_bareOutputSites s) = E from rfl]
  rw [← hsign]
  exact nativeUVC3TopMarkedDensity_add_images _ _ _ S H L hL top h M _ _
    (x ∘ b) (x ∘ w) (a ∘ b) (a ∘ w)

/-- Restoring the common torus translation preserves all relative
covariances and gives the product of the retained image signs. -/
theorem nativeUVC3TopBareMarkedDensity_restoreLift
    {r q f : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (S : Finset (ForestPair (Fin (r+q))))
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length)
    (p : ReferenceUVSquareTorus L × ReferenceUVBarePositions r q) :
    nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H (referenceUV_restoreLift L p) =
      referenceUV_liftSign (referenceUV_restoreLiftImages L p ∘ referenceUV_bareOutputSites s) *
        nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H p.2 := by
  let A := referenceUV_bareSelectedCoefficient L v χ s j
  let t := referenceUV_squareCellLift L p.1
  let y := fun i => p.2 i + t
  let a := referenceUV_restoreLiftImages L p
  have he : referenceUV_restoreLift L p = fun i => y i + referenceUV_imageDisplacement L (a i) :=
    funext (referenceUV_restoreLift_apply_eq_add_image L p)
  rw [he, nativeUVC3TopBareMarkedDensity_add_siteImages]
  congr 1
  have hc : nativeUVC3TopOccurrenceCovariance L hL top h M A.blackChirality A.whiteChirality
        (A.blackPosition y) (A.whitePosition y) =
      nativeUVC3TopOccurrenceCovariance L hL top h M A.blackChirality A.whiteChirality
        (A.blackPosition p.2) (A.whitePosition p.2) := by
    ext i k
    simp only [nativeUVC3TopOccurrenceCovariance, Matrix.of_apply]
    split_ifs
    · have hd : A.blackPosition y i - A.whitePosition y k =
          A.blackPosition p.2 i - A.whitePosition p.2 k :=
        add_sub_add_right_eq_sub _ _ _
      rw [hd]
    · rfl
  change referenceUV_markedDensity A.occurrences id id (A.retainedProbes y)
      (nativeUVC3TopOccurrenceCovariance L hL top h M A.blackChirality A.whiteChirality
        (A.blackPosition y) (A.whitePosition y)) A.monomial S H = _
  rw [hc]
  rfl

/-- The C.3 band is a finite sum of continuous Fourier phases. -/
theorem nativeUVC3TopSpatialBand_continuous (L : ℝ) (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (ω : Bool) :
    Continuous (nativeUVC3TopSpatialBand L hL top h M ω) := by
  unfold nativeUVC3TopSpatialBand
  refine continuous_const.mul (continuous_finsetSum _ fun k _ => continuous_const.mul ?_)
  apply Complex.continuous_exp.comp
  unfold referenceDensityTorusRawFourierPhase
  fun_prop

/-- The marked density is continuous even where some of its sites coincide. -/
theorem nativeUVC3TopBareMarkedDensity_continuous
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    Continuous (nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H) := by
  let A := referenceUV_bareSelectedCoefficient L v χ s j
  let C := fun x => nativeUVC3TopOccurrenceCovariance L hL top h M A.blackChirality A.whiteChirality
    (A.blackPosition x) (A.whitePosition x)
  have hc (i k : Fin A.contractedPairs) : Continuous (fun x => C x i k) := by
    have hb : Continuous (fun x => A.blackPosition x i) := continuous_apply _
    have hw : Continuous (fun x => A.whitePosition x k) := continuous_apply _
    simp only [C, nativeUVC3TopOccurrenceCovariance, Matrix.of_apply]
    split_ifs
    · exact ((nativeUVC3TopSpatialBand_continuous L hL top h M _).comp (hb.sub hw)).neg
    · exact continuous_const
  exact referenceUV_markedDensity_continuous A.occurrences (A.retainedProbes 0)
    A.monomial C hc S hS H

/-- The actual marked density is integrable against its potential-weighted
bare Haar measure. -/
theorem nativeUVC3TopSelectedMarkedDensity_integrable
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    (referenceUV_bareSelectedCoefficient L v χ s j).measure.Integrable
      (nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H) :=
  barePinnedMeasure_integrable L hL v hv (referenceUV_bareOutputSites s j) _
    (nativeUVC3TopBareMarkedDensity_continuous L hL v χ s j top h M S hS H)

/-- The actual pinned marked pushforward uses the product of its
potential and Gaussian BBF densities. Its retained anchor is already
zero on the pinned Haar measure. -/
theorem nativeUVC3TopSelectedMarkedPushforward_eq_densityPushforward
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (χ : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    let A := referenceUV_bareSelectedCoefficient L v χ s j
    let u := referenceUV_bareOutputSites s
    let P := referenceUV_barePotentialDensity L v
    let D := nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H
    ((A.measure.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map
        (referenceUV_reanchor j ∘ A.positions)) =
      ((referenceUV_bareHaarOnLift L (u j)).withDensityᵥ (fun x => P x * D x)).map
        (fun x => x ∘ u) := by
  intro a₀ u P D
  let m := referenceUV_bareHaarOnLift L (u j)
  let F := fun x => P x * D x
  let p := fun x : ReferenceUVBarePositions r q => x ∘ u
  have hP := barePotential_continuous (r := r) (q := q) L v hv
  have hD := nativeUVC3TopBareMarkedDensity_continuous L hL v χ s j top h M S hS H
  have hI := nativeUVC3TopSelectedMarkedDensity_integrable L hL v hv χ s j top h M S hS H
  have hF : Integrable F m := bareHaarOnLift_integrable_of_continuous L hL (u j) F (hP.mul hD)
  have hPD : a₀.measure.withDensity D (ContinuousLinearMap.mul ℝ ℂ) = m.withDensityᵥ F :=
    referenceUV_withDensityᵥ_mul m P D
      (bareHaarOnLift_integrable_of_continuous L hL (u j) P hP) hD.measurable hI hF
  have hpin : ∀ᵐ x ∂m, x (u j) = 0 := by
    let m₀ (i : Fin (2*r+q)) : Measure (ℝ × ℝ) :=
      if i = u j then Measure.dirac 0 else volume.restrict (Metric.closedBall 0 (L/2))
    have hm (i : Fin (2*r+q)) : IsFiniteMeasure (m₀ i) := by
      unfold m₀
      split_ifs
      · infer_instance
      · exact isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
    change ∀ᵐ x ∂Measure.pi m₀, x (u j) = 0
    have hi : ∀ᵐ x ∂m₀ (u j), x = 0 := by simp [m₀, ae_dirac_eq]
    exact Measure.tendsto_eval_ae_ae.eventually hi
  have hp : Measurable p := Measurable.of_eval fun i => measurable_pi_apply (u i)
  have hQ : (m.withDensityᵥ F).map p = (m.withDensityᵥ F).map (referenceUV_reanchor j ∘ p) := by
    ext T hT
    have hcomp := (referenceUV_reanchor_measurable j).comp hp
    rw [VectorMeasure.map_apply _ hp hT, VectorMeasure.map_apply _ hcomp hT,
      withDensityᵥ_apply hF (hp hT), withDensityᵥ_apply hF (hcomp hT)]
    congr 1
    apply Measure.restrict_congr_set
    filter_upwards [hpin] with x hx
    have he : referenceUV_reanchor j (p x) = p x := by
      funext i
      change x (u i) - x (u j) = x (u i)
      rw [hx, sub_zero]
    simp [Set.mem_preimage, Function.comp_apply, he]
  change (a₀.measure.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor j ∘ p) =
    (m.withDensityᵥ F).map p
  rw [hPD, hQ]

/-- The product density is integrable on the pinned Haar chart. -/
theorem nativeUVC3TopBareMarkedDensity_pinned_integrable
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    Integrable (fun x => referenceUV_barePotentialDensity L v x *
      nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H x)
      (referenceUV_bareHaarOnLift L (referenceUV_bareOutputSites s j)) :=
  bareHaarOnLift_integrable_of_continuous L hL _ _
    ((barePotential_continuous L v hv).mul
      (nativeUVC3TopBareMarkedDensity_continuous L hL v χ s j top h M S hS H))

/-- The direct position coefficient equals the signed sum of BBF marked
pushforwards on the bare pin, with the original factorials and labels. -/
theorem nativeUVC3TopOrderedCoefficient_eq_markedTrees
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (j : Fin f ⊕ Fin q) :
    nativeUVC3TopOrderedCoefficient (r := r) L hL v top h M χ α j =
      (((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹) •
        ∑ s ∈ Finset.univ.filter
          (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
            referenceUV_bareRetainedWord χ s = α),
          let A := referenceUV_bareSelectedCoefficient L v χ s j
          ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
            A.occurrences.blackVertex A.occurrences.whiteVertex,
            (A.measure.withDensity (nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H)
              (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor j ∘ A.positions) := by
  classical
  unfold nativeUVC3TopOrderedCoefficient
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  let A := referenceUV_bareSelectedCoefficient L v χ s j
  let C := fun x => nativeUVC3TopOccurrenceCovariance L hL top h M A.blackChirality A.whiteChirality
    (A.blackPosition x) (A.whitePosition x)
  have hp : Measurable (referenceUV_reanchor j ∘ A.positions) :=
    (referenceUV_reanchor_measurable j).comp
      (Measurable.of_eval fun i => measurable_pi_apply (referenceUV_bareOutputSites s i))
  have hi (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
      (H : ContractionHistory A.contractedPairs S.toList.length) :
      A.measure.Integrable (nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H) :=
    barePinnedMeasure_integrable L hL v hv (referenceUV_bareOutputSites s j) _
      (nativeUVC3TopBareMarkedDensity_continuous L hL v χ s j top h M S hS H)
  have htree := referenceUV_gaussianLog_pushforward_eq_markedTrees A.occurrences id id
    A.retainedProbes C A.monomial A.evenWords A.measure
    (referenceUV_reanchor j ∘ A.positions) hp (fun S hS H _ => hi S hS H)
  simp_rw [referenceUV_gaussianPartitionSeries_log_coeff] at htree
  exact htree

/-- The unpinned measure of one selected C.3 marked density, before
summing over the retained-leg selections or the BBF histories. -/
noncomputable def nativeUVC3TopFullMarkedMeasure
    {r q f : ℕ} (L : ℝ) (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (S : Finset (ForestPair (Fin (r+q))))
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  ((Measure.pi (fun _ : Fin (2*r+q) => volume.restrict (Metric.closedBall 0 (L/2)))).withDensityᵥ
    (fun x => referenceUV_barePotentialDensity L v x *
      nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H x)).map
      (fun x => x ∘ referenceUV_bareOutputSites s)

/-- Restoring the Haar translation and the outgoing character recovers
the direct full-cell pushforward of the signed mark, with the same
collision mass. -/
theorem nativeUVC3TopFullMarkedMeasure_eq_signedRestoration
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    let u := referenceUV_bareOutputSites s
    let F := fun x => referenceUV_barePotentialDensity L v x *
      nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H x
    let m := (volume : Measure (ReferenceUVSquareTorus L)).prod (referenceUV_bareHaarOnLift L (u j))
    nativeUVC3TopFullMarkedMeasure L hL v χ s j top h M S H =
      (m.withDensityᵥ (fun p =>
        referenceUV_liftSign (referenceUV_restoreLiftImages L p ∘ u) * F p.2)).map
          (fun p => referenceUV_restoreLift L p ∘ u) := by
  intro u F m
  let keep := fun x : ReferenceUVBarePositions r q => x ∘ u
  have hkeep : Measurable keep := Measurable.of_eval fun i => measurable_pi_apply (u i)
  have hF (p : ReferenceUVSquareTorus L × ReferenceUVBarePositions r q) :
      F (referenceUV_restoreLift L p) =
        referenceUV_liftSign (referenceUV_restoreLiftImages L p ∘ u) * F p.2 := by
    dsimp only [F]
    rw [referenceUV_barePotentialDensity_restoreLift, nativeUVC3TopBareMarkedDensity_restoreLift]
    exact mul_left_comm _ _ _
  have hcontP : Continuous (referenceUV_barePotentialDensity (r := r) (q := q) L v) := by
    unfold referenceUV_barePotentialDensity
    apply continuous_finsetProd
    intro k _
    have hQ : Continuous (referenceUV_toSquareTorus L) :=
      ((AddCircle.continuous_mk' L).comp continuous_fst).prodMk
        ((AddCircle.continuous_mk' L).comp continuous_snd)
    exact (hv.comp hQ).comp ((continuous_apply _).sub (continuous_apply _))
  let B := Metric.closedBall (0 : ℝ × ℝ) (L/2)
  let μ := volume.restrict B
  let full := Measure.pi (fun _ : Fin (2*r+q) => μ)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  have hB : ∀ᵐ x ∂full, x ∈ Set.univ.pi (fun _ : Fin (2*r+q) => B) := by
    have hm : ∀ᵐ z ∂μ, z ∈ B := ae_restrict_mem Metric.isClosed_closedBall.measurableSet
    have he (i : Fin (2*r+q)) : ∀ᵐ x ∂full, x i ∈ B :=
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin (2*r+q) => μ) (i := i)).eventually hm
    filter_upwards [Filter.eventually_all.mpr he] with x hx
    exact fun i _ => hx i
  have hFi : Integrable F full := by
    rw [← Measure.restrict_eq_self_of_ae_mem hB]
    exact (hcontP.mul (nativeUVC3TopBareMarkedDensity_continuous
      L hL v χ s j top h M S hS H)).continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  have restore {n : ℕ} (a : Fin n)
      (π : (Fin n → ℝ × ℝ) → ((Fin f ⊕ Fin q) → ℝ × ℝ)) (hπ : Measurable π)
      (G : (Fin n → ℝ × ℝ) → ℂ)
      (hG : Integrable G (Measure.pi fun _ : Fin n => μ)) :
      let p := (volume : Measure (ReferenceUVSquareTorus L)).prod (referenceUV_bareHaarOnLift L a)
      (p.withDensityᵥ (G ∘ referenceUV_restoreLift L)).map (π ∘ referenceUV_restoreLift L) =
        ((Measure.pi fun _ : Fin n => μ).withDensityᵥ G).map π := by
    cases n with
    | zero => exact Fin.elim0 a
    | succ n => exact referenceUV_restoreLift_weightedPushforward L a π hπ G hG
  have hh := restore (u j) keep hkeep F hFi
  simp_rw [Function.comp_def, hF] at hh
  exact hh.symm

/-- A traced product of phases with the character can be paired on
the full common lift or on the pinned chart. The covariance supplies
exactly the same character, so the tested density is invariant. -/
theorem nativeUVC3TopBareMarkedTest_fullLift_eq_area_mul_pinned
    {r q f : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (S : Finset (ForestPair (Fin (r+q))))
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length)
    (T : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ)
    (hT : ∀ z t a, T (fun i => z i + t + referenceUV_imageDisplacement L (a i)) =
      referenceUV_liftSign a * T z) :
    let u := referenceUV_bareOutputSites s
    let P := referenceUV_barePotentialDensity (r := r) (q := q) L v
    let D := nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H
    let F := fun x => T (x ∘ u) * (P x * D x)
    let full := Measure.pi fun _ : Fin (2*r+q) => volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    Integrable F full →
      (∫ x, F x ∂full) = (L : ℂ)^2 * ∫ x, F x ∂referenceUV_bareHaarOnLift L (u j) := by
  dsimp only
  intro hF
  let u := referenceUV_bareOutputSites s
  let P := referenceUV_barePotentialDensity (r := r) (q := q) L v
  let D := nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H
  let F := fun x => T (x ∘ u) * (P x * D x)
  have hInv (p : ReferenceUVSquareTorus L × ReferenceUVBarePositions r q) :
      F (referenceUV_restoreLift L p) = F p.2 := by
    let a := referenceUV_restoreLiftImages L p ∘ u
    have hP : P (referenceUV_restoreLift L p) = P p.2 :=
      referenceUV_barePotentialDensity_restoreLift L v p
    have hD : D (referenceUV_restoreLift L p) = referenceUV_liftSign a * D p.2 :=
      nativeUVC3TopBareMarkedDensity_restoreLift L hL v χ s j top h M S H p
    have ht : T (referenceUV_restoreLift L p ∘ u) = referenceUV_liftSign a * T (p.2 ∘ u) := by
      rw [show referenceUV_restoreLift L p ∘ u =
        fun i => (p.2 ∘ u) i + referenceUV_squareCellLift L p.1 +
          referenceUV_imageDisplacement L (a i) from
        funext fun i => referenceUV_restoreLift_apply_eq_add_image L p (u i)]
      exact hT _ _ _
    change T (referenceUV_restoreLift L p ∘ u) *
      (P (referenceUV_restoreLift L p) * D (referenceUV_restoreLift L p)) = _
    rw [hP, hD, ht]
    calc
      _ = (referenceUV_liftSign a * referenceUV_liftSign a) * F p.2 := by dsimp [F]; ring
      _ = _ := by rw [liftSign_mul_self, one_mul]
  exact referenceUV_integral_fullLift_eq_area_mul_pinned_of_invariant L (u j) F hF hInv

/-- The direct full-cell pushforward is independent of the site used
to pin the corresponding bare coefficient. -/
theorem nativeUVC3TopFullMarkedMeasure_anchor_eq
    {r q f : ℕ} (L : ℝ) (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j k : Fin f ⊕ Fin q)
    (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (S : Finset (ForestPair (Fin (r+q))))
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    nativeUVC3TopFullMarkedMeasure L hL v χ s j top h M S H =
      nativeUVC3TopFullMarkedMeasure L hL v χ s k top h M S H := rfl

/-- The full-cell mark is the signed Haar restoration used by the C.3
block contraction, applied to its relative pinned density pushforward. -/
theorem nativeUVC3TopFullMarkedMeasure_eq_restoreCoefficient_of_integrable
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length)
    (hF : Integrable (fun x => referenceUV_barePotentialDensity L v x *
      nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H x)
      (referenceUV_bareHaarOnLift L (referenceUV_bareOutputSites s j))) :
    let u := referenceUV_bareOutputSites s
    let F := fun x => referenceUV_barePotentialDensity L v x *
      nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H x
    nativeUVC3TopFullMarkedMeasure L hL v χ s j top h M S H =
      referenceUV_restoreCoefficient L
        (((referenceUV_bareHaarOnLift L (u j)).withDensityᵥ F).map fun x => x ∘ u) := by
  intro u F
  let m := referenceUV_bareHaarOnLift L (u j)
  let T := ReferenceUVSquareTorus L
  let K := (Fin f ⊕ Fin q) → ℝ × ℝ
  let p := fun (x : ReferenceUVBarePositions r q) => x ∘ u
  let R := fun (a : T × K) => referenceUV_liftSign (referenceUV_restoreLiftImages L a)
  let b := Prod.map (id : T → T) p
  let B := ContinuousLinearMap.mul ℝ ℂ
  let τ := (referenceUV_haarCoefficient L).prod (m.withDensityᵥ F) B
  have hm (i : Fin (2*r+q)) : IsFiniteMeasure
      (if i = u j then Measure.dirac (0 : ℝ × ℝ) else volume.restrict (Metric.closedBall 0 (L/2))) := by
    split_ifs
    · infer_instance
    · exact isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  have : IsFiniteMeasure m := by unfold m referenceUV_bareHaarOnLift; infer_instance
  have : IsFiniteMeasure (m.withDensityᵥ F).variation := by
    rw [Measure.variation_withDensityᵥ hF]
    constructor
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ]
    simpa only [Measure.restrict_univ] using
      (show (∫⁻ x, ‖F x‖ₑ ∂m) < ⊤ from hF.2)
  have : IsFiniteMeasure (referenceUV_haarCoefficient L).variation := by rw [haarCoefficient_variation]; infer_instance
  have : IsFiniteMeasure τ.variation := by unfold τ; infer_instance
  have hp : Measurable p := Measurable.of_eval fun i => measurable_pi_apply (u i)
  have hb : Measurable b := measurable_id.prodMap hp
  have hR : Measurable R := liftRestorationSign_measurable L
  have h1 (x : T × K) : ‖R x‖ ≤ 1 := by
    apply le_of_eq
    simpa using congrArg ENNReal.toReal
      (referenceUV_liftSign_enorm (referenceUV_restoreLiftImages L x))
  have hprod : τ = ((volume : Measure T).prod m).withDensityᵥ (fun x => F x.2) := by
    unfold τ referenceUV_haarCoefficient
    simpa only [one_mul] using referenceUV_coefficientProduct_of_densities
      (volume : Measure T) m (fun _ => (1 : ℂ)) F (integrable_const _) hF
  have hI : τ.Integrable (R ∘ b) :=
    Integrable.of_bound (hR.comp hb).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => h1 (b x))
  have hBase : Integrable (fun x : T × ReferenceUVBarePositions r q => F x.2)
      ((volume : Measure T).prod m) := by
    simpa only [one_mul] using
      (integrable_const (1 : ℂ) (μ := (volume : Measure T))).mul_prod hF
  have hFI := hBase.mul_bdd (c := 1) (hR.comp hb).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => h1 (b x))
  have hd := referenceUV_withDensityᵥ_mul ((volume : Measure T).prod m) (fun x => F x.2)
    (R ∘ b) hBase (hR.comp hb) (hprod ▸ hI) hFI
  rw [nativeUVC3TopFullMarkedMeasure_eq_signedRestoration L hL v hv χ s j top h M S hS H]
  unfold referenceUV_restoreCoefficient
  change _ = (((referenceUV_haarCoefficient L).prod ((m.withDensityᵥ F).map p) B).withDensity R B).map
    (referenceUV_restoreLift L)
  rw [product_map_right _ _ p hp, referenceUV_map_withDensity_pullback τ b hb R hR 1 h1, hprod, hd]
  let η := ((volume : Measure T).prod m).withDensityᵥ (fun x => F x.2 * (R ∘ b) x)
  have hz : (η.map b).map (referenceUV_restoreLift L) = η.map (referenceUV_restoreLift L ∘ b) := by
    ext A hA
    have hr := referenceUV_restoreLift_measurable (I := Fin f ⊕ Fin q) L
    rw [VectorMeasure.map_apply _ hr hA, VectorMeasure.map_apply _ hb (hr hA),
      VectorMeasure.map_apply _ (hr.comp hb) hA]
    rfl
  change _ = (η.map b).map (referenceUV_restoreLift L)
  rw [hz]
  change ((((volume : Measure T).prod m).withDensityᵥ
    (fun x => (R ∘ b) x * F x.2)).map (referenceUV_restoreLift L ∘ b)) = _
  have he : (fun x : T × ReferenceUVBarePositions r q => (R ∘ b) x * F x.2) =
      fun x => F x.2 * (R ∘ b) x := by
    funext x
    exact mul_comm _ _
  rw [he]

/-- The full-cell coefficient obtained by summing the signed bare marks
with the same ordering, chirality labels, and factorials as the pinned
coefficient. -/
noncomputable def nativeUVC3TopFullOrderedCoefficient
    {r q f : ℕ} (L : ℝ) (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ := by
  classical
  exact (((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹) •
    ∑ s ∈ Finset.univ.filter
      (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
        referenceUV_bareRetainedWord χ s = α),
      let A := referenceUV_bareSelectedCoefficient L v χ s j
      ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
        A.occurrences.blackVertex A.occurrences.whiteVertex,
        nativeUVC3TopFullMarkedMeasure L hL v χ s j top h M S H

/-- The full-cell expansion is precisely the signed Haar restoration of
the actual ordered coefficient. The equality is of vector measures and
retains terms concentrated on coincidence sets. -/
theorem nativeUVC3TopFullOrderedCoefficient_eq_restoreCoefficient
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    nativeUVC3TopFullOrderedCoefficient (r := r) L hL v top h M χ α j =
      referenceUV_restoreCoefficient L (nativeUVC3TopOrderedCoefficient (r := r) L hL v top h M χ α j) := by
  classical
  let U := {s // s ∈ referenceUV_bareSelections r q f}
  let A := Finset.univ.filter (fun s : U => referenceUV_bareRetainedWord χ s = α)
  let a := fun s : U => referenceUV_bareSelectedCoefficient L v χ s j
  let history := fun (s : U) (S : Finset (ForestPair (Fin (r+q)))) =>
    compatibleContractionHistories S.toList (a s).occurrences.blackVertex (a s).occurrences.whiteVertex
  let P := fun (s : U) (S : Finset (ForestPair (Fin (r+q))))
      (H : ContractionHistory (a s).contractedPairs S.toList.length) =>
    ((a s).measure.withDensity (nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H)
      (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor j ∘ (a s).positions)
  let c := ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹
  have hf (s : U) (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
      (H : ContractionHistory (a s).contractedPairs S.toList.length) :
      IsFiniteMeasure (P s S H).variation := by
    have hi := nativeUVC3TopSelectedMarkedDensity_integrable L hL v hv χ s j top h M S hS H
    have := referenceUV_withComplexDensity_finiteVariation _ _ hi
    unfold P a
    infer_instance
  have hH (s : U) (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees) :
      IsFiniteMeasure (∑ H ∈ history s S, P s S H).variation :=
    finiteVariation_sum (history s S) (P s S) (fun H _ => hf s S hS H)
  have hS (s : U) :
      IsFiniteMeasure (∑ S ∈ wickSpanningTrees, ∑ H ∈ history s S, P s S H).variation :=
    finiteVariation_sum _ _ (fun S hs => hH s S hs)
  have := finiteVariation_sum A _ (fun s _ => hS s)
  rw [nativeUVC3TopOrderedCoefficient_eq_markedTrees L hL v hv top h M χ α j]
  change c • (∑ s ∈ A, ∑ S ∈ wickSpanningTrees, ∑ H ∈ history s S,
    nativeUVC3TopFullMarkedMeasure L hL v χ s j top h M S H) =
      referenceUV_restoreCoefficient L
        (c • (∑ s ∈ A, ∑ S ∈ wickSpanningTrees, ∑ H ∈ history s S, P s S H))
  rw [referenceUV_restoreCoefficient_smul L,
    referenceUV_restoreCoefficient_finsetSum L A _ (fun s _ => hS s)]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [referenceUV_restoreCoefficient_finsetSum L wickSpanningTrees _ (fun S hs => hH s S hs)]
  refine Finset.sum_congr rfl fun S hs => ?_
  rw [referenceUV_restoreCoefficient_finsetSum L (history s S) _ (fun H _ => hf s S hs H)]
  refine Finset.sum_congr rfl fun H _ => ?_
  unfold P a
  rw [nativeUVC3TopSelectedMarkedPushforward_eq_densityPushforward L hL v hv χ s j top h M S hs H]
  exact nativeUVC3TopFullMarkedMeasure_eq_restoreCoefficient_of_integrable L hL v hv χ s j top h M S hs H
    (nativeUVC3TopBareMarkedDensity_pinned_integrable L hL v hv χ s j top h M S hs H)

/-- The ordered signed coefficient is a finite-variation measure on
the pinned positions, with all collision contributions included. -/
theorem nativeUVC3TopOrderedCoefficient_finiteVariation
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (j : Fin f ⊕ Fin q) :
    IsFiniteMeasure (nativeUVC3TopOrderedCoefficient (r := r) L hL v top h M χ α j).variation := by
  classical
  rw [nativeUVC3TopOrderedCoefficient_eq_markedTrees L hL v hv top h M χ α j]
  have H (s : {s // s ∈ referenceUV_bareSelections r q f}) :
      let A := referenceUV_bareSelectedCoefficient L v χ s j
      IsFiniteMeasure (∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
        A.occurrences.blackVertex A.occurrences.whiteVertex,
        (A.measure.withDensity (nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H)
          (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor j ∘ A.positions)).variation := by
    dsimp only
    apply finiteVariation_sum
    intro S hS
    apply finiteVariation_sum
    intro H _
    have hi := nativeUVC3TopSelectedMarkedDensity_integrable L hL v hv χ s j top h M S hS H
    have := referenceUV_withComplexDensity_finiteVariation _ _ hi
    infer_instance
  have := finiteVariation_sum (Finset.univ.filter
    (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
      referenceUV_bareRetainedWord χ s = α)) _ (fun s _ => H s)
  infer_instance

/-- Symmetrization of the direct full-cell coefficient uses the
same signed permutations as the pinned position coefficient. -/
noncomputable def nativeUVC3TopFullCoefficient
    {r q f : ℕ} (L : ℝ) (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  referenceUV_symmetrizeCoefficient (nativeUVC3TopFullOrderedCoefficient (r := r) L hL v top h M) χ α j

/-- The bare pin has no effect once the full translation measure has
been restored. This also holds after the signed permutations. -/
theorem nativeUVC3TopFullCoefficient_anchor_eq
    {r q f : ℕ} (L : ℝ) (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j k : Fin f ⊕ Fin q) :
    nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ α j =
      nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ α k := rfl

/-- The restoration in the C.3 shell contraction is exactly the
symmetrized sum of full-cell signed marks. -/
theorem nativeUVC3TopFullCoefficient_eq_restoreCoefficient
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (w : ℝ) (hw : 0 < w)
    (hv : Continuous (nativeUVTorusPotential L w hL hw)) (top : NativeUVC3TopDilation) (h M : ℕ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    nativeUVC3TopFullCoefficient (r := r) L hL (nativeUVTorusPotential L w hL hw) top h M χ α j =
      referenceUV_restoreCoefficient L (nativeUVC3TopCoefficient L w hL hw top h M r χ α j) := by
  classical
  let v := nativeUVTorusPotential L w hL hw
  let W := fun (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) =>
    nativeUVC3TopOrderedCoefficient (r := r) L hL v top h M (χ ∘ t.symm) (α ∘ p.symm)
      ((p.sumCongr t) j)
  let A := fun (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) =>
    (p.sign : ℂ) • (W p t).map (fun x => x ∘ p.sumCongr t)
  have hf (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) :
      IsFiniteMeasure (W p t).variation :=
    nativeUVC3TopOrderedCoefficient_finiteVariation L hL v hv top h M _ _ _
  have ha (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) : IsFiniteMeasure (A p t).variation := by
    have := hf p t
    unfold A
    infer_instance
  have ht (p : Equiv.Perm (Fin f)) : IsFiniteMeasure (∑ t, A p t).variation :=
    finiteVariation_sum _ _ (fun t _ => ha p t)
  have := finiteVariation_sum Finset.univ _ (fun p _ => ht p)
  unfold nativeUVC3TopFullCoefficient nativeUVC3TopCoefficient referenceUV_symmetrizeCoefficient
  rw [referenceUV_restoreCoefficient_smul L, referenceUV_restoreCoefficient_finsetSum L _ _ (fun p _ => ht p)]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [referenceUV_restoreCoefficient_finsetSum L _ _ (fun t _ => ha p t)]
  refine Finset.sum_congr rfl fun t _ => ?_
  have := hf p t
  change _ = referenceUV_restoreCoefficient L (A p t)
  unfold A
  rw [referenceUV_restoreCoefficient_smul L, referenceUV_restoreCoefficient_map_permutations L p t]
  change (p.sign : ℂ) •
    (nativeUVC3TopFullOrderedCoefficient L hL v top h M (χ ∘ t.symm) (α ∘ p.symm)
      ((p.sumCongr t) j)).map (fun x => x ∘ p.sumCongr t) = _
  rw [nativeUVC3TopFullOrderedCoefficient_eq_restoreCoefficient L hL v hv]

/-- A selected C.3 logarithmic integrand reads the same signed tree
densities as the position coefficient, with one surviving exterior
coordinate evaluated on the chosen field probes. -/
theorem nativeUVC3TopBareSelectedLogDensity_eq_markedSum
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (top : NativeUVC3TopDilation) (M : ℕ) (h : ℤ) (u : Finset (Fin (2*d)))
    (E : ReferenceUVBarePositions r q → ReferenceUVBareSlot r q → GeneratorSpace d)
    (s : {s // s ∈ referenceUV_bareSelections r q u.card}) (j : Fin u.card ⊕ Fin q)
    (x : ReferenceUVBarePositions r q) :
    let B := referenceUV_bareSelectedCoefficient_withProbes L v χ u E s j
    nativeUVC3TopBareSelectedLogDensity L hL v χ top M h u E s j x =
      ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
        B.occurrences.blackVertex B.occurrences.whiteVertex,
        nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H x *
          (monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ B.retainedSlots (B.retainedProbes x)) := by
  intro B
  let A := referenceUV_bareSelectedCoefficient L v χ s j
  let C := nativeUVC3TopOccurrenceCovariance L hL top h M B.blackChirality B.whiteChirality
    (B.blackPosition x) (B.whitePosition x)
  have hA := coord_selectedBlackWedge L v χ s j x
  change (monomialBasis d).coord u (gaussianCovarianceJointCumulant C
    (B.occurrences.insertion (gaussianPhysicalSourceVectors id id (B.retainedProbes x)))) = _
  refine (congrArg ((monomialBasis d).coord u)
    (B.occurrences.physical_tree_expansion id id (B.retainedProbes x) C B.evenWords)).trans ?_
  refine (map_sum ((monomialBasis d).coord u) _ _).trans ?_
  refine Finset.sum_congr rfl fun S _ => ?_
  refine (map_sum ((monomialBasis d).coord u) _ _).trans ?_
  refine Finset.sum_congr rfl fun H _ => ?_
  simp only [nativeUVC3TopBareMarkedDensity, referenceUV_markedDensity, map_smul, smul_eq_mul]
  rw [show (monomialBasis A.probeSize).coord A.monomial
    (ExteriorAlgebra.ιMulti ℂ A.retainedSlots (A.retainedProbes x)) = 1 from hA, mul_one]
  exact ((monomialBasis d).coord u).map_smul _ _

/-- The signed Haar representation is concentrated on the chosen
central representatives for every retained occurrence. -/
theorem nativeUVC3TopFullCoefficient_ae_central
    {r q f : ℕ} [Nonempty (Fin (r+q))] (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (j : Fin f ⊕ Fin q) :
    ∀ᵐ x ∂(nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ α j).variation,
      ∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i := by
  classical
  let E := {x : (Fin f ⊕ Fin q) → ℝ × ℝ |
    ∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i}ᶜ
  have hE : MeasurableSet E := (referenceUV_centralLift_measurableSet L).compl
  have hOrdered (χ' : Fin q → Bool) (α' : Fin f → Bool × Bool) (j' : Fin f ⊕ Fin q) :
      (nativeUVC3TopFullOrderedCoefficient (r := r) L hL v top h M χ' α' j').variation E =
        0 := by
    unfold nativeUVC3TopFullOrderedCoefficient
    rw [VectorMeasure.variation_smul, Measure.smul_apply]
    apply smul_eq_zero_of_right
    refine sum_variation_null _ _ _ fun s _ => ?_
    refine sum_variation_null _ _ _ fun S hS => ?_
    refine sum_variation_null _ _ _ fun H _ => ?_
    rw [nativeUVC3TopFullMarkedMeasure_eq_signedRestoration L hL v hv χ' s j' top h M S hS H]
    refine map_variation_null _ (fun p => referenceUV_restoreLift L p ∘ referenceUV_bareOutputSites s)
      (Measurable.of_eval fun i => (measurable_pi_apply (referenceUV_bareOutputSites s i)).comp
        (referenceUV_restoreLift_measurable L)) E hE ?_
    have hpre : (fun p => referenceUV_restoreLift L p ∘ referenceUV_bareOutputSites s) ⁻¹' E =
        ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      apply hp
      intro i
      exact congrArg (referenceUV_squareCellLift L) (referenceUV_squareCellLift_quotient L _)
    rw [hpre, measure_empty]
  rw [ae_iff]
  change (nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ α j).variation E = 0
  unfold nativeUVC3TopFullCoefficient referenceUV_symmetrizeCoefficient
  rw [VectorMeasure.variation_smul, Measure.smul_apply]
  apply smul_eq_zero_of_right
  refine sum_variation_null _ _ _ fun p _ => ?_
  refine sum_variation_null _ _ _ fun t _ => ?_
  dsimp only
  rw [VectorMeasure.variation_smul, Measure.smul_apply]
  apply smul_eq_zero_of_right
  let e := p.sumCongr t
  refine map_variation_null _ (fun x => x ∘ e) (Measurable.of_eval fun i =>
    measurable_pi_apply (e i)) E hE ?_
  have hpre : (fun (x : (Fin f ⊕ Fin q) → ℝ × ℝ) => x ∘ e) ⁻¹' E = E := by
    ext x
    apply not_congr
    change (∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x (e i))) =
      x (e i)) ↔ ∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i
    constructor
    · intro hx i
      obtain ⟨k, rfl⟩ := e.surjective i
      exact hx k
    · intro hx i
      exact hx (e i)
  rw [hpre, hOrdered]

end TiltedIsing.Impl.Reference
