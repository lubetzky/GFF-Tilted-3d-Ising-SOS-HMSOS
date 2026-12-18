-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowReferenceConnectedSampling
public import TiltedIsing.Impl.RG.ReferenceConstantHistoryCancellationBridge
public import TiltedIsing.Impl.RG.CriticalFlowReferenceWickValence
import TiltedIsing.Impl.RG.JetKernelOneStepConservation
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! # Determinant scaling of the reference graph coefficients

See the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]. In relative positions each Wick line contributes the inverse
Jacobian of its Fourier transform and each integrated vertex contributes the
opposite Jacobian. External directional Taylor weights transform by the dual map.
-/

public section
open MeasureTheory
open scoped FourierTransform ContDiff SchwartzMap Topology
namespace TiltedIsing.Impl.RG

private theorem referenceIntegral_comp_equiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (T : E ≃L[ℝ] E) (f : E → ℂ) :
    (∫ x, f (T x) ∂μ) = (|(T.toLinearEquiv.toLinearMap.det)|⁻¹ : ℝ) • ∫ x, f x ∂μ := by
  have hdet : T.toLinearEquiv.toLinearMap.det ≠ 0 :=
    LinearEquiv.coe_det T.toLinearEquiv ▸ (LinearEquiv.det T.toLinearEquiv).ne_zero
  calc
    _ = ∫ x, f x ∂Measure.map T.toLinearEquiv.toLinearMap μ :=
      (integral_map_equiv T.toHomeomorph.toMeasurableEquiv f).symm
    _ = _ := by
      rw [Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet, integral_smul_measure,
        abs_inv, ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _))]

private noncomputable def referenceDualChange (T : ReferenceSamplingPlane ≃L[ℝ]
    ReferenceSamplingPlane) : ReferenceSamplingPlane ≃L[ℝ] ReferenceSamplingPlane :=
  LinearEquiv.toContinuousLinearEquiv
    { T.symm.toContinuousLinearMap.adjoint.toLinearMap with
      invFun := T.toContinuousLinearMap.adjoint
      left_inv := fun x => by
        change T.toContinuousLinearMap.adjoint (T.symm.toContinuousLinearMap.adjoint x) = x
        have h : T.symm.toContinuousLinearMap ∘L T.toContinuousLinearMap =
            ContinuousLinearMap.id ℝ ReferenceSamplingPlane := by ext y; simp
        simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
          congrArg (fun f : ReferenceSamplingPlane →L[ℝ] ReferenceSamplingPlane => f.adjoint x) h
      right_inv := fun x => by
        change T.symm.toContinuousLinearMap.adjoint (T.toContinuousLinearMap.adjoint x) = x
        have h : T.toContinuousLinearMap ∘L T.symm.toContinuousLinearMap =
            ContinuousLinearMap.id ℝ ReferenceSamplingPlane := by ext y; simp
        simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
          congrArg (fun f : ReferenceSamplingPlane →L[ℝ] ReferenceSamplingPlane => f.adjoint x) h }

private theorem referenceDualChange_inner (T : ReferenceSamplingPlane ≃L[ℝ]
    ReferenceSamplingPlane) (p x : ReferenceSamplingPlane) :
    inner ℝ (T p) (referenceDualChange T x) = inner ℝ p x := by
  change inner ℝ (T p) (T.symm.toContinuousLinearMap.adjoint x) = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp

private theorem referenceDualChange_det (T : ReferenceSamplingPlane ≃L[ℝ]
    ReferenceSamplingPlane) :
    (referenceDualChange T).toLinearEquiv.toLinearMap.det = T.toLinearEquiv.toLinearMap.det⁻¹ := by
  let b := stdOrthonormalBasis ℝ ReferenceSamplingPlane
  change (LinearMap.adjoint T.symm.toLinearEquiv.toLinearMap).det = _
  rw [← LinearMap.det_toMatrix b.toBasis, LinearMap.toMatrix_adjoint b b,
    Matrix.det_conjTranspose, LinearMap.det_toMatrix, star_trivial,
    ← LinearEquiv.coe_det]
  change (↑(LinearEquiv.det T.toLinearEquiv.symm) : ℝ) = _
  rw [LinearEquiv.det_symm, map_inv, Units.val_inv_eq_inv_val,
    LinearEquiv.coe_det]

private theorem referenceFourier_comp_equiv
    (T : ReferenceSamplingPlane ≃L[ℝ] ReferenceSamplingPlane)
    (f : ReferenceSamplingPlane → ℂ) (x : ReferenceSamplingPlane) :
    𝓕 (f ∘ T) x = (|T.toLinearEquiv.toLinearMap.det|⁻¹ : ℝ) •
      𝓕 f (referenceDualChange T x) := by
  rw [Real.fourier_eq', Real.fourier_eq']
  let F (p : ReferenceSamplingPlane) :=
    Complex.exp ((-2 * Real.pi * inner ℝ p (referenceDualChange T x) : ℝ) * Complex.I) • f p
  rw [← referenceIntegral_comp_equiv volume T F]
  congr 1
  funext p
  simp only [F, referenceDualChange_inner, Function.comp_apply]

private theorem referenceVertexJetWeight_change
    (T : ReferenceSamplingPlane ≃L[ℝ] ReferenceSamplingPlane)
    (vs : List ReferenceSamplingPlane) (x : ReferenceSamplingPlane) :
    referenceVertexJetWeight vs x =
      referenceVertexJetWeight (vs.map T) (referenceDualChange T x) := by
  induction vs with
  | nil => simp [referenceVertexJetWeight]
  | cons v vs ih =>
    change 2 * (Real.pi : ℂ) * Complex.I * (inner ℝ x v : ℂ) *
      referenceVertexJetWeight vs x =
      2 * (Real.pi : ℂ) * Complex.I * (inner ℝ (referenceDualChange T x) (T v) : ℂ) *
        referenceVertexJetWeight (vs.map T) (referenceDualChange T x)
    rw [real_inner_comm (T v) (referenceDualChange T x), referenceDualChange_inner,
      real_inner_comm v x, ih]

private theorem referencePositionChange_integral {n : ℕ}
    (T : ReferenceSamplingPlane ≃L[ℝ] ReferenceSamplingPlane)
    (F : (Fin n → ReferenceSamplingPlane) → ℂ) :
    (∫ x : Fin n → ReferenceSamplingPlane, F (fun i => referenceDualChange T (x i))) =
      (|T.toLinearEquiv.toLinearMap.det| ^ n : ℝ) • ∫ x, F x := by
  let U : (Fin n → ReferenceSamplingPlane) ≃L[ℝ] (Fin n → ReferenceSamplingPlane) :=
    ContinuousLinearEquiv.piCongrRight (fun _ => referenceDualChange T)
  have hU : U.toLinearEquiv.toLinearMap = LinearMap.pi (fun i =>
      (referenceDualChange T).toLinearEquiv.toLinearMap ∘ₗ LinearMap.proj i) := by
    ext x i
    rfl
  have hdet : |U.toLinearEquiv.toLinearMap.det|⁻¹ =
      |T.toLinearEquiv.toLinearMap.det| ^ n := by
    rw [hU, LinearMap.det_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, referenceDualChange_det,
      abs_pow, abs_inv, inv_pow, inv_inv]
  have hU_apply (x : Fin n → ReferenceSamplingPlane) :
      U x = fun i => referenceDualChange T (x i) := rfl
  simpa only [hdet, hU_apply] using referenceIntegral_comp_equiv volume U F

/-- The signed, rooted graph coefficient at common adapted momenta
(the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). The graph has `n + 1` integrated
vertices and `Fintype.card E` internal lines. The root stays at zero.
The lattice sums are the integrals against `referenceSamplingCounting`.
The valence and support conditions justify applying Poisson summation to
both graphs. The directional Taylor derivatives are compared after
transport of their directions by `T`. -/
private theorem referenceSampling_connectedGraphTaylor_determinant_scaling
    (C C' : AdaptedCutoffConvention) {n : ℕ} {E : Type*} [Fintype E]
    (line : E → ReferenceSamplingGraphLine C (n + 1))
    (line' : E → ReferenceSamplingGraphLine C' (n + 1))
    (T : ReferenceSamplingPlane ≃L[ℝ] ReferenceSamplingPlane)
    (hspec : ∀ e (p : ReferenceSamplingPlane),
      (line e).propagator.spectrum C p = (line' e).propagator.spectrum C' (T p))
    (htail : ∀ e, (line e).tail = (line' e).tail)
    (hhead : ∀ e, (line e).head = (line' e).head)
    (a : ℂ) (jets : Fin (n + 1) → List ReferenceSamplingPlane)
    (hsmall : 8 * C.s0.val * ‖(referenceEuclideanA C).symm.toContinuousLinearMap‖ < 2 * Real.pi)
    (hsmall' : 8 * C'.s0.val * ‖(referenceEuclideanA C').symm.toContinuousLinearMap‖ < 2 * Real.pi)
    (hc : ReferenceSamplingGraphLine.RootedConnected line)
    (hc' : ReferenceSamplingGraphLine.RootedConnected line')
    (hdeg : ∀ i : Fin (n + 1), ∃ s : Finset E,
      (∀ e, e ∈ s ↔ (line e).Incident i) ∧ s.card ≤ 4)
    (hdeg' : ∀ i : Fin (n + 1), ∃ s : Finset E,
      (∀ e, e ∈ s ↔ (line' e).Incident i) ∧ s.card ≤ 4) :
    let Δ := |T.toLinearEquiv.toLinearMap.det|
    let μ := Measure.pi (fun _ : Fin (n + 1) => referenceSamplingCounting)
    (∫ x, (a * ∏ e, (line e).amplitude x) *
      ∏ i, referenceVertexJetWeight (jets i) (x i) ∂μ) =
      ((Δ⁻¹ ^ Fintype.card E) * Δ ^ (n + 1) : ℝ) •
        (∫ x, (a * ∏ e, (line' e).amplitude x) *
          ∏ i, referenceVertexJetWeight ((jets i).map T) (x i) ∂μ) := by
  intro Δ μ
  let F (x : Fin (n + 1) → ReferenceSamplingPlane) :=
    (a * ∏ e, (line e).amplitude x) * ∏ i, referenceVertexJetWeight (jets i) (x i)
  let F' (x : Fin (n + 1) → ReferenceSamplingPlane) :=
    (a * ∏ e, (line' e).amplitude x) * ∏ i, referenceVertexJetWeight ((jets i).map T) (x i)
  change (∫ x, F x ∂μ) = _ • ∫ x, F' x ∂μ
  rw [show (∫ x, F x ∂μ) = ∫ x, F x from
    referenceSampling_connectedGraphTaylor_eq_integral C line a jets hsmall hc hdeg,
    show (∫ x, F' x ∂μ) = ∫ x, F' x from
    referenceSampling_connectedGraphTaylor_eq_integral C' line' a _ hsmall' hc' hdeg']
  let dual := referenceDualChange T
  have hline (e : E) (x : Fin (n + 1) → ReferenceSamplingPlane) :
      (line e).amplitude x = (Δ⁻¹ : ℝ) • (line' e).amplitude (fun i => dual (x i)) := by
    have hs : ((line e).propagator.spectrum C : ReferenceSamplingPlane → ℂ) =
        (line' e).propagator.spectrum C' ∘ T := funext (hspec e)
    have hpos (i : Option (Fin (n + 1))) :
        referenceSamplingGraphPosition (fun i => dual (x i)) i =
          dual (referenceSamplingGraphPosition x i) := by
      cases i <;> simp [referenceSamplingGraphPosition, dual]
    simp only [ReferenceSamplingGraphLine.amplitude, SchwartzMap.fourier_coe]
    rw [hs, referenceFourier_comp_equiv, htail, hhead, hpos, hpos, ← map_sub]
  have hF (x : Fin (n + 1) → ReferenceSamplingPlane) :
      F x = ((Δ⁻¹ ^ Fintype.card E : ℝ) : ℂ) * F' (fun i => dual (x i)) := by
    have hjets : (∏ i, referenceVertexJetWeight (jets i) (x i)) =
        ∏ i, referenceVertexJetWeight ((jets i).map T) (dual (x i)) :=
      Finset.prod_congr rfl fun i _ => referenceVertexJetWeight_change T (jets i) (x i)
    simp only [F, F', hline, Complex.real_smul, ← Complex.ofReal_pow,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hjets]
    ring
  simp_rw [hF]
  rw [integral_const_mul, referencePositionChange_integral T, Complex.real_smul,
    Complex.real_smul, Complex.ofReal_mul]
  ring

private theorem referenceEuclideanA_det (D : AdaptedInfraredCutoffData)
    (hdet : 0 < (D.A (1, 0)).1 * (D.A (0, 1)).2 -
      (D.A (0, 1)).1 * (D.A (1, 0)).2) :
    (referenceEuclideanA (D.cutoffConvention hdet)).toLinearEquiv.toLinearMap.det =
      D.A.toLinearEquiv.toLinearMap.det := by
  exact LinearMap.det_conj D.A.toLinearEquiv.toLinearMap
    referencePairCoordinates.symm.toLinearEquiv

/-- The physical chart margin supplies the four-valent no-alias bound
(the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]) in Euclidean coordinates. -/
theorem criticalReference_noAlias_of_adaptedChart
    (D : AdaptedInfraredCutoffData)
    (hdet : 0 < (D.A (1, 0)).1 * (D.A (0, 1)).2 -
      (D.A (0, 1)).1 * (D.A (1, 0)).2) :
    8 * D.shell.dStar.val *
      ‖(referenceEuclideanA (D.cutoffConvention hdet)).symm.toContinuousLinearMap‖ <
      2 * Real.pi := by
  let A := referenceEuclideanA (D.cutoffConvention hdet)
  have hnorm : ‖A.symm.toContinuousLinearMap‖ ≤ 2 * ‖D.A.symm.toContinuousLinearMap‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro p
    have hcoord (x : ReferenceSamplingPlane) :
        referencePairCoordinates (A x) = D.A (referencePairCoordinates x) := by
      simp [A, referenceEuclideanA]
      rfl
    have hinv : referencePairCoordinates (A.symm p) = D.A.symm (referencePairCoordinates p) := by
      apply D.A.injective
      rw [D.A.apply_symm_apply, ← hcoord, A.apply_symm_apply]
    have h₂ : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    change ‖A.symm p‖ ≤ _
    rw [← referencePairCoordinates_norm, hinv]
    calc
      _ ≤ Real.sqrt 2 * ‖D.A.symm (referencePairCoordinates p)‖ :=
        momentumNorm_le_sqrt_two_mul_productNorm _
      _ ≤ 2 * ‖D.A.symm (referencePairCoordinates p)‖ :=
        mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine (D.A.symm.toContinuousLinearMap.le_opNorm (referencePairCoordinates p)).trans ?_
        rw [← referencePairCoordinates_norm p]
        exact mul_le_mul_of_nonneg_left (momentumProductNorm_le _) (norm_nonneg _)
  have hrad : shellLocalRadius D.shell.toShellDispersionData 0 ≤ 1 / 2 := by
    let S := shellLocalRadiusSet D.shell.toShellDispersionData 0
    have hs : 0 < shellLocalRadius D.shell.toShellDispersionData 0 := shellLocalRadius_pos _ _
    change 0 < sSup S / 2 at hs
    have hS : S.Nonempty := by
      by_contra hn
      rw [Set.not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty, zero_div] at hs
      exact (lt_irrefl 0) hs
    have hu : sSup S ≤ 1 := csSup_le hS fun r hr => hr.2
    change sSup S / 2 ≤ 1 / 2
    linarith
  have hm := D.adapted_chart_margin.trans_le ((min_le_left _ _).trans hrad)
  calc
    _ ≤ 8 * D.shell.dStar.val * (2 * ‖D.A.symm.toContinuousLinearMap‖) :=
      mul_le_mul_of_nonneg_left hnorm (mul_nonneg (by norm_num) D.shell.dStar.property.le)
    _ = 8 * (2 * D.shell.dStar.val * ‖D.A.symm.toContinuousLinearMap‖) := by ring
    _ < 2 * Real.pi := by linarith [Real.pi_gt_three]

private theorem criticalReferenceSamplingFactor_move
    (D D' : AdaptedInfraredCutoffData)
    (hdet : 0 < (D.A (1, 0)).1 * (D.A (0, 1)).2 -
      (D.A (0, 1)).1 * (D.A (1, 0)).2)
    (hdet' : 0 < (D'.A (1, 0)).1 * (D'.A (0, 1)).2 -
      (D'.A (0, 1)).1 * (D'.A (1, 0)).2)
    (hs : D.shell.dStar = D'.shell.dStar) (hχ : D.shell.chi = D'.shell.chi)
    (z : ℕ → ℝ) (hz₀ : z 0 = 0) (hz : ∀ k, |z k| < 1)
    (j : ℕ) (w : Fin 2) (p : ReferenceSamplingPlane) :
    let C := D.cutoffConvention hdet
    let C' := D'.cutoffConvention hdet'
    let T := (referenceEuclideanA C).trans (referenceEuclideanA C').symm
    (criticalReferenceSamplingFactor D hdet z hz w j).multiplier C p =
      (criticalReferenceSamplingFactor D' hdet' z hz w j).multiplier C' (T p) := by
  intro C C' T
  have hcoord (A : AdaptedCutoffConvention) (x : ReferenceSamplingPlane) :
      referencePairCoordinates (referenceEuclideanA A x) = A.A (referencePairCoordinates x) := by
    simp [referenceEuclideanA]
  have hT : referenceEuclideanA C' (T p) = referenceEuclideanA C p :=
    (referenceEuclideanA C').apply_symm_apply _
  have hA : D.A (referencePairCoordinates ((2 * Real.pi) • p)) =
      D'.A (referencePairCoordinates ((2 * Real.pi) • T p)) := by
    have h := congrArg referencePairCoordinates hT
    rw [hcoord, hcoord] at h
    change D'.A (referencePairCoordinates (T p)) = D.A (referencePairCoordinates p) at h
    simp only [map_smul, h]
  have hs' (k : ℕ) : infraredScale D.shell k = infraredScale D'.shell k := by
    unfold infraredScale
    rw [hs]
  have hcut (k : ℕ) :
      adaptedInfraredCutoff D k (referencePairCoordinates ((2 * Real.pi) • p)) =
        adaptedInfraredCutoff D' k (referencePairCoordinates ((2 * Real.pi) • T p)) := by
    rw [adaptedInfraredCutoff, adaptedInfraredCutoff, map_smul D.A, map_smul D'.A, hs', hA, hχ]
  rw [criticalReferenceSamplingFactor_multiplier D hdet z hz₀ hz,
    criticalReferenceSamplingFactor_multiplier D' hdet' z hz₀ hz,
    criticalCausalShells_eq_outer D _ _ hz₀ rfl, criticalCausalShells_eq_outer D' _ _ hz₀ rfl]
  simp only [jetWickAdaptedRunningMultiplier, ite_true, adaptedInfraredShellCutoff,
    linearDispersion_eq_referenceIsotropicDirac, hA, hcut]

/-- The line on the second chart with both endpoint jets transported
from the first chart's physical momenta. -/
@[expose] noncomputable def criticalReferenceTransportedWickGraphLine
    (D : AdaptedInfraredCutoffData)
    (hdet : 0 < (D.A (1, 0)).1 * (D.A (0, 1)).2 -
      (D.A (0, 1)).1 * (D.A (1, 0)).2)
    (T : ReferenceSamplingPlane ≃L[ℝ] ReferenceSamplingPlane)
    (z : ℕ → ℝ) (hz : ∀ k, |z k| < 1) {n : ℕ}
    (tail head : Option (Fin n)) (shell : ℕ) (w : Fin 2)
    (m m' : JetMultiIndex) : ReferenceSamplingGraphLine (D.cutoffConvention hdet) n :=
  let q := fun p : ReferenceSamplingPlane =>
    referencePairCoordinates ((2 * Real.pi) • T.symm p)
  let hq : ContDiff ℝ ∞ q := referencePairCoordinates.toContinuousLinearMap.contDiff.comp
    (T.symm.toContinuousLinearMap.contDiff.const_smul (2 * Real.pi))
  let J := fun p => jetLegMultiplier (jetBlackLabel w) m (q p) *
    jetLegMultiplier (jetWhiteLabel w) m' (q p)
  ⟨tail, head, ((criticalReferenceSamplingFactor D hdet z hz w shell).withMultiplier
    J (((jetLegMultiplier_contDiff (jetBlackLabel w) m).comp hq).mul
      ((jetLegMultiplier_contDiff (jetWhiteLabel w) m').comp hq))).reverseMomentum⟩

/-- The transported derivative in a reinserted quadratic Taylor word
is a linear combination of the actual two coordinate-jet lines on the
target chart (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem criticalReferenceTransportedWickGraphLine_slope_amplitude
    (D : AdaptedInfraredCutoffData)
    (hdet : 0 < (D.A (1, 0)).1 * (D.A (0, 1)).2 -
      (D.A (0, 1)).1 * (D.A (1, 0)).2)
    (T : ReferenceSamplingPlane ≃L[ℝ] ReferenceSamplingPlane)
    (z : ℕ → ℝ) (hz : ∀ k, |z k| < 1) {n : ℕ}
    (tail head : Option (Fin n)) (shell : ℕ) (w a : Fin 2)
    (x : Fin n → ReferenceSamplingPlane) :
    let U := (referencePairCoordinates.symm.trans T.symm).trans referencePairCoordinates
    (criticalReferenceTransportedWickGraphLine D hdet T z hz tail head shell w
      JetMultiIndex.zero (JetMultiIndex.unit a)).amplitude x =
      ∑ b : Fin 2, (jetMomentumCoordinate (U (jetMomentumBasis b)) a : ℂ) *
        (criticalReferenceWickGraphLine D hdet z hz tail head shell w
          JetMultiIndex.zero (JetMultiIndex.unit b)).amplitude x := by
  intro U
  let C := D.cutoffConvention hdet
  let W (b : Fin 2) := criticalReferenceWickGraphLine D hdet z hz tail head shell w
    JetMultiIndex.zero (JetMultiIndex.unit b)
  let L := criticalReferenceTransportedWickGraphLine D hdet T z hz tail head shell w
    JetMultiIndex.zero (JetMultiIndex.unit a)
  let c (b : Fin 2) : ℂ := jetMomentumCoordinate (U (jetMomentumBasis b)) a
  have hcoordinate (q : ℝ × ℝ) :
      jetMomentumCoordinate (U q) a =
        jetMomentumCoordinate (U (jetMomentumBasis 0)) a * q.1 +
        jetMomentumCoordinate (U (jetMomentumBasis 1)) a * q.2 := by
    have hq : q.1 • jetMomentumBasis 0 + q.2 • jetMomentumBasis 1 = q := by
      ext <;> simp [jetMomentumBasis]
    conv_lhs => rw [← hq, map_add, map_smul, map_smul]
    fin_cases a <;> simp [jetMomentumCoordinate, mul_comm]
  have hs : L.propagator.spectrum C =
      c 0 • (W 0).propagator.spectrum C + c 1 • (W 1).propagator.spectrum C := by
    ext p
    simp only [L, W, criticalReferenceTransportedWickGraphLine, criticalReferenceWickGraphLine,
      add_apply, smul_apply, smul_eq_mul,
      ReferenceCutoffFactor.reverseMomentum_spectrum, ReferenceCutoffFactor.withMultiplier_spectrum,
      jetLegMultiplier_zero, jetLegMultiplier_white_unit, one_mul]
    let q := referencePairCoordinates ((2 * Real.pi) • (-p))
    have hq : U q = referencePairCoordinates ((2 * Real.pi) • T.symm (-p)) := by
      simp [U, q, map_smul]
    rw [← hq, hcoordinate q, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
    have hq₀ : jetMomentumCoordinate q 0 = q.1 := rfl
    have hq₁ : jetMomentumCoordinate q 1 = q.2 := by simp [jetMomentumCoordinate]
    rw [hq₀, hq₁]
    ring
  change L.amplitude x = ∑ b, c b * (W b).amplitude x
  rw [Fin.sum_univ_two]
  unfold ReferenceSamplingGraphLine.amplitude
  change 𝓕 (L.propagator.spectrum C) _ =
    c 0 * 𝓕 ((W 0).propagator.spectrum C) _ + c 1 * 𝓕 ((W 1).propagator.spectrum C) _
  rw [hs]
  change (SchwartzMap.fourierTransformCLM ℂ (_ + _)) _ = _
  rw [map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply]
  rfl

/-- The net Jacobian for a rooted graph of quartic and quadratic vertices
with one coupling factor per quartic vertex (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). The total number of field pairs equals the number of
vertices plus the number of quartic vertices. -/
private theorem referenceGraph_mixed_jacobian
    {Δ : ℝ} (hΔ : Δ ≠ 0) {vertices quartics internalPairs externalPairs : ℕ}
    (hvertices : 0 < vertices) (hpairs : 0 < externalPairs)
    (hvalence : internalPairs + externalPairs = vertices + quartics) :
    Δ ^ quartics * (Δ⁻¹ ^ internalPairs * Δ ^ (vertices - 1)) =
      Δ ^ (externalPairs - 1) := by
  calc
    _ = (Δ ^ internalPairs)⁻¹ * Δ ^ ((vertices - 1) + quartics) := by
      rw [inv_pow, pow_add]
      ring
    _ = _ := by
      rw [show (vertices - 1) + quartics = internalPairs + (externalPairs - 1) by omega,
        pow_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hΔ), one_mul]

/-- Determinant scaling for a connected term built from the actual causal
reference Wick pairings and their external Taylor weights (the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]).
The charts have the same radial cutoff and outer scale. `T` identifies their
adapted momenta. The count `hvalence` expresses that the `n + 2` original
vertices are quartic and the graph leaves `2 * externalPairs` fields free.
One factor of `Δ` per original coupling turns the combined Jacobian into
`Δ ^ (externalPairs - 1)`. In particular the scalar quadratic contribution
has factor one, and the quartic contribution has factor `Δ`. -/
theorem criticalReferenceWickGraphTaylor_determinant_scaling
    (D D' : AdaptedInfraredCutoffData)
    (hdet : 0 < (D.A (1, 0)).1 * (D.A (0, 1)).2 -
      (D.A (0, 1)).1 * (D.A (1, 0)).2)
    (hdet' : 0 < (D'.A (1, 0)).1 * (D'.A (0, 1)).2 -
      (D'.A (0, 1)).1 * (D'.A (1, 0)).2)
    (hs : D.shell.dStar = D'.shell.dStar) (hχ : D.shell.chi = D'.shell.chi)
    (z : ℕ → ℝ) (hz₀ : z 0 = 0) (hz : ∀ k, |z k| < 1)
    {n : ℕ} {E : Type*} [Fintype E]
    (tail head : E → Option (Fin (n + 1))) (shell : E → ℕ) (w : E → Fin 2)
    (a : ℂ) (jets : Fin (n + 1) → List ReferenceSamplingPlane)
    (externalPairs : ℕ) (hpairs : 0 < externalPairs)
    (hvalence : Fintype.card E + externalPairs = 2 * (n + 2))
    (hsmall : 8 * D.shell.dStar.val *
      ‖(referenceEuclideanA (D.cutoffConvention hdet)).symm.toContinuousLinearMap‖ < 2 * Real.pi)
    (hsmall' : 8 * D'.shell.dStar.val *
      ‖(referenceEuclideanA (D'.cutoffConvention hdet')).symm.toContinuousLinearMap‖ < 2 * Real.pi) :
    let C := D.cutoffConvention hdet
    let C' := D'.cutoffConvention hdet'
    let T := (referenceEuclideanA C).trans (referenceEuclideanA C').symm
    let Δ := |D.A.toLinearEquiv.toLinearMap.det| / |D'.A.toLinearEquiv.toLinearMap.det|
    let μ := Measure.pi (fun _ : Fin (n + 1) => referenceSamplingCounting)
    let line e := criticalReferenceWickGraphLine D hdet z hz (tail e) (head e)
      (shell e) (w e) JetMultiIndex.zero JetMultiIndex.zero
    let line' e := criticalReferenceWickGraphLine D' hdet' z hz (tail e) (head e)
      (shell e) (w e) JetMultiIndex.zero JetMultiIndex.zero
    ReferenceSamplingGraphLine.RootedConnected line →
    (∀ i : Fin (n + 1), ∃ s : Finset E, (∀ e, e ∈ s ↔ (line e).Incident i) ∧ s.card ≤ 4) →
    (∫ x, (((Δ : ℂ) ^ (n + 2) * a) * ∏ e, (line e).amplitude x) *
      ∏ i, referenceVertexJetWeight (jets i) (x i) ∂μ) =
      (Δ ^ (externalPairs - 1) : ℝ) •
        (∫ x, (a * ∏ e, (line' e).amplitude x) *
          ∏ i, referenceVertexJetWeight ((jets i).map T) (x i) ∂μ) := by
  intro C C' T Δ μ line line' hc hd
  have hT : |T.toLinearEquiv.toLinearMap.det| = Δ := by
    change |LinearMap.det
      (((referenceEuclideanA C').symm.toLinearEquiv.toLinearMap).comp
        (referenceEuclideanA C).toLinearEquiv.toLinearMap)| = _
    rw [LinearMap.det_comp, ← LinearEquiv.coe_det]
    change |(↑(LinearEquiv.det (referenceEuclideanA C').toLinearEquiv.symm) : ℝ) *
      (referenceEuclideanA C).toLinearEquiv.toLinearMap.det| = _
    rw [LinearEquiv.det_symm, map_inv, Units.val_inv_eq_inv_val, LinearEquiv.coe_det,
      referenceEuclideanA_det D, referenceEuclideanA_det D', abs_mul, abs_inv, mul_comm]
    rfl
  have hspec (e : E) (p : ReferenceSamplingPlane) :
      (line e).propagator.spectrum C p = (line' e).propagator.spectrum C' (T p) := by
    dsimp only [line, line', criticalReferenceWickGraphLine]
    rw [ReferenceCutoffFactor.reverseMomentum_spectrum, ReferenceCutoffFactor.reverseMomentum_spectrum,
      ReferenceCutoffFactor.withMultiplier_spectrum, ReferenceCutoffFactor.withMultiplier_spectrum]
    simp only [jetLegMultiplier_zero, one_mul]
    rw [← map_neg T p]
    exact criticalReferenceSamplingFactor_move D D' hdet hdet' hs hχ z hz₀ hz (shell e) (w e) (-p)
  have hgraph := referenceSampling_connectedGraphTaylor_determinant_scaling C C' line line' T
    hspec (fun _ => rfl) (fun _ => rfl) a jets hsmall hsmall' hc hc hd hd
  dsimp only at hgraph
  rw [hT] at hgraph
  have hΔ : Δ ≠ 0 := by
    rw [← hT]
    exact abs_ne_zero.mpr (LinearEquiv.coe_det T.toLinearEquiv ▸
      (LinearEquiv.det T.toLinearEquiv).ne_zero)
  have hfactor :
      Δ ^ (n + 2) * (Δ⁻¹ ^ Fintype.card E * Δ ^ (n + 1)) = Δ ^ (externalPairs - 1) := by
    exact referenceGraph_mixed_jacobian (vertices := n + 2) hΔ (by omega) hpairs (by omega)
  simp only [mul_assoc]
  rw [integral_const_mul]
  simp only [← mul_assoc a] at *
  rw [hgraph, ← Complex.ofReal_pow, ← Complex.real_smul, smul_smul, hfactor]

/-- Determinant scaling of a signed connected graph after the
reinsertion of local quadratic or quartic Taylor jets (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). The left side uses the actual causal Wick pairing with
the given endpoint multi-indices. The right side uses the same Fourier
polynomials in the transported physical momenta. External Taylor directions
are transported by the same linear map. Quadratic vertex coefficients
carry no determinant factor and quartic ones carry one each. -/
theorem criticalReferenceWickGraphTaylor_mixed_determinant_scaling
    (D D' : AdaptedInfraredCutoffData)
    (hdet : 0 < (D.A (1, 0)).1 * (D.A (0, 1)).2 -
      (D.A (0, 1)).1 * (D.A (1, 0)).2)
    (hdet' : 0 < (D'.A (1, 0)).1 * (D'.A (0, 1)).2 -
      (D'.A (0, 1)).1 * (D'.A (1, 0)).2)
    (hs : D.shell.dStar = D'.shell.dStar) (hχ : D.shell.chi = D'.shell.chi)
    (z : ℕ → ℝ) (hz₀ : z 0 = 0) (hz : ∀ k, |z k| < 1)
    {n : ℕ} {E : Type*} [Fintype E]
    (tail head : E → Option (Fin (n + 1))) (shell : E → ℕ) (w : E → Fin 2)
    (black white : E → JetMultiIndex)
    (a : ℂ) (jets : Fin (n + 1) → List ReferenceSamplingPlane)
    (quartics externalPairs : ℕ) (hpairs : 0 < externalPairs)
    (hvalence : Fintype.card E + externalPairs = n + 2 + quartics) :
    let C := D.cutoffConvention hdet
    let C' := D'.cutoffConvention hdet'
    let T := (referenceEuclideanA C).trans (referenceEuclideanA C').symm
    let Δ := |T.toLinearEquiv.toLinearMap.det|
    let μ := Measure.pi (fun _ : Fin (n + 1) => referenceSamplingCounting)
    let line e := criticalReferenceWickGraphLine D hdet z hz (tail e) (head e)
      (shell e) (w e) (black e) (white e)
    let line' e := criticalReferenceTransportedWickGraphLine D' hdet' T z hz
      (tail e) (head e) (shell e) (w e) (black e) (white e)
    ReferenceSamplingGraphLine.RootedConnected line →
    (∀ i : Fin (n + 1), ∃ s : Finset E, (∀ e, e ∈ s ↔ (line e).Incident i) ∧ s.card ≤ 4) →
    (∫ x, (((Δ : ℂ) ^ quartics * a) * ∏ e, (line e).amplitude x) *
      ∏ i, referenceVertexJetWeight (jets i) (x i) ∂μ) =
      (Δ ^ (externalPairs - 1) : ℝ) •
        (∫ x, (a * ∏ e, (line' e).amplitude x) *
          ∏ i, referenceVertexJetWeight ((jets i).map T) (x i) ∂μ) := by
  intro C C' T Δ μ line line' hc hd
  have hspec (e : E) (p : ReferenceSamplingPlane) :
      (line e).propagator.spectrum C p = (line' e).propagator.spectrum C' (T p) := by
    dsimp only [line, line', criticalReferenceWickGraphLine, criticalReferenceTransportedWickGraphLine]
    rw [ReferenceCutoffFactor.reverseMomentum_spectrum, ReferenceCutoffFactor.reverseMomentum_spectrum,
      ReferenceCutoffFactor.withMultiplier_spectrum, ReferenceCutoffFactor.withMultiplier_spectrum,
      ← map_neg T p, T.symm_apply_apply]
    exact congrArg (_ * ·)
      (criticalReferenceSamplingFactor_move D D' hdet hdet' hs hχ z hz₀ hz (shell e) (w e) (-p))
  have hgraph := referenceSampling_connectedGraphTaylor_determinant_scaling C C' line line' T
    hspec (fun _ => rfl) (fun _ => rfl) a jets
    (criticalReference_noAlias_of_adaptedChart D hdet)
    (criticalReference_noAlias_of_adaptedChart D' hdet') hc hc hd hd
  dsimp only at hgraph
  have hΔ : Δ ≠ 0 :=
    abs_ne_zero.mpr (LinearEquiv.isUnit_det' T.toLinearEquiv).ne_zero
  have hfactor : Δ ^ quartics * (Δ⁻¹ ^ Fintype.card E * Δ ^ (n + 1)) =
      Δ ^ (externalPairs - 1) :=
    referenceGraph_mixed_jacobian (vertices := n + 2) hΔ (by omega) hpairs hvalence
  simp only [mul_assoc]
  rw [integral_const_mul]
  simp only [← mul_assoc a] at *
  rw [hgraph, ← Complex.ofReal_pow, ← Complex.real_smul, smul_smul, hfactor]

/-- For nonzero actual reinserted Taylor words, count quartic vertices
using the partition of field occurrences before Wick pairing
(the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
private theorem criticalReference_localizedWick_pair_count
    [JetSamplingKernel] {n q k : ℕ}
    (G : GaussianOccurrenceFamily (Fin (n + 2)) (q + q + (k + k)))
    {p : Fin 2 → ℝ × ℝ} (s : Fin (n + 2) → ℝ) (l : Fin (n + 2) → JetLocalCoefficients)
    (b : (i : Fin (n + 2)) → Fin (G.words i).length → JetLeg)
    (x : (i : Fin (n + 2)) → Fin (G.words i).length → ℤ × ℤ)
    (h : ∀ i, (JetKernel.localize p (s i) (l i)).value (G.words i).length (b i) (x i) ≠ 0) :
    q + k = n + 2 + (Finset.univ.filter fun i => (G.words i).length = 4).card := by
  have hsum : (∑ i, (G.words i).length) = q + q + (k + k) := by
    simpa using jetKernelOneStep_sum_occurrences G (fun _ => (1 : ℕ))
  have hlen (i : Fin (n + 2)) :
      (G.words i).length = 2 + 2 * (if (G.words i).length = 4 then 1 else 0) := by
    rcases (JetKernel.localize_vertexSupport p (s i) (l i) _ (b i) (x i) (h i)).2 with h₂ | h₄
    · simp [h₂.1]
    · simp [h₄.1]
  have hlenSum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hlen i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Finset.sum_boole, nsmul_eq_mul] at hlenSum
  change (∑ i, (G.words i).length) =
    (n + 2) * 2 + 2 * (Finset.univ.filter fun i => (G.words i).length = 4).card at hlenSum
  rw [hsum] at hlenSum
  omega

/-- Fixed connected matching on nonzero local Taylor words. The
occurrence partition supplies the determinant exponent and valence bound
for Poisson summation (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). The root is
the occurrence owner indexed by zero. -/
theorem criticalReferenceLocalizedWickGraph_determinant_scaling
    [JetSamplingKernel] (D D' : AdaptedInfraredCutoffData)
    (hdet : 0 < (D.A (1, 0)).1 * (D.A (0, 1)).2 -
      (D.A (0, 1)).1 * (D.A (1, 0)).2)
    (hdet' : 0 < (D'.A (1, 0)).1 * (D'.A (0, 1)).2 -
      (D'.A (0, 1)).1 * (D'.A (1, 0)).2)
    (hs : D.shell.dStar = D'.shell.dStar) (hχ : D.shell.chi = D'.shell.chi)
    (z : ℕ → ℝ) (hz₀ : z 0 = 0) (hz : ∀ j, |z j| < 1)
    {n q k : ℕ} (hk : 0 < k)
    (G : GaussianOccurrenceFamily (Fin (n + 2)) (q + q + (k + k)))
    (σ : Equiv.Perm (Fin q)) (shell : Fin q → ℕ) (w : Fin q → Fin 2)
    (black white : Fin q → JetMultiIndex)
    (s : Fin (n + 2) → ℝ) (l : Fin (n + 2) → JetLocalCoefficients)
    (b : (i : Fin (n + 2)) → Fin (G.words i).length → JetLeg)
    (x : (i : Fin (n + 2)) → Fin (G.words i).length → ℤ × ℤ)
    (h : ∀ i, (JetKernel.localize D.shell.p (s i) (l i)).value
      (G.words i).length (b i) (x i) ≠ 0)
    (a : ℂ) (jets : Fin (n + 1) → List ReferenceSamplingPlane) :
    let T := (referenceEuclideanA (D.cutoffConvention hdet)).trans
      (referenceEuclideanA (D'.cutoffConvention hdet')).symm
    let Δ := |T.toLinearEquiv.toLinearMap.det|
    let μ := Measure.pi (fun _ : Fin (n + 1) => referenceSamplingCounting)
    let quartics := (Finset.univ.filter fun i => (G.words i).length = 4).card
    let root := finSuccEquiv' (0 : Fin (n + 2))
    let tail e := root (G.blackVertex e)
    let head e := root (G.whiteVertex (σ e))
    let line e := criticalReferenceWickGraphLine D hdet z hz (tail e) (head e)
      (shell e) (w e) (black e) (white e)
    let line' e := criticalReferenceTransportedWickGraphLine D' hdet' T z hz
      (tail e) (head e) (shell e) (w e) (black e) (white e)
    ReferenceSamplingGraphLine.RootedConnected line →
    (∫ y, (((Δ : ℂ) ^ quartics * a) * ∏ e, (line e).amplitude y) *
      ∏ i, referenceVertexJetWeight (jets i) (y i) ∂μ) =
      (Δ ^ (k - 1) : ℝ) •
        (∫ y, (a * ∏ e, (line' e).amplitude y) *
          ∏ i, referenceVertexJetWeight ((jets i).map T) (y i) ∂μ) := by
  classical
  intro T Δ μ quartics root tail head line line' hc
  have hcount : Fintype.card (Fin q) + k = n + 2 + quartics := by
    rw [Fintype.card_fin]
    exact criticalReference_localizedWick_pair_count G s l b x h
  apply criticalReferenceWickGraphTaylor_mixed_determinant_scaling D D' hdet hdet'
    hs hχ z hz₀ hz tail head shell w black white a jets quartics k hk hcount hc
  intro i
  let v := root.symm (some i)
  let E := Finset.univ.filter fun e : Fin q =>
    (G.blackVertex e = v ∧ G.whiteVertex (σ e) ≠ v) ∨
      (G.whiteVertex (σ e) = v ∧ G.blackVertex e ≠ v)
  refine ⟨E, ?_, (criticalReference_localizedWickVertex_valence G σ v D.shell.p
    (s v) (l v) (b v) (x v) (h v)).1⟩
  intro e
  change e ∈ E ↔ (tail e = some i ∧ head e ≠ some i) ∨
    (head e = some i ∧ tail e ≠ some i)
  have hroot (a : Fin (n + 2)) : root a = some i ↔ a = v := root.eq_symm_apply.symm
  simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, tail, head, Ne, hroot]

private theorem referenceLocalizedQuadratic_eq_taylor
    [JetSamplingKernel] {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (s : ℝ)
    (hs : s ≠ 0) (w : Fin 2)
    (L : (ℝ × ℝ) →L[ℝ] ℂ)
    (hL : HasFDerivAt (fun q => K.symbol 1 (jetQuadraticLabels w) (fun _ => q)) L 0)
    (q : ℝ × ℝ) :
    (JetKernel.localize p s (K.localReadout s)).symbol 1 (jetQuadraticLabels w)
      (fun _ => q) = K.symbol 1 (jetQuadraticLabels w) 0 + L q := by
  have hd (a : Fin 2) : (K.localReadout s).slope w a = L (jetMomentumBasis a) := by
    let f := fun q : ℝ × ℝ => K.symbol 1 (jetQuadraticLabels w) (fun _ => q)
    have hL' : HasFDerivAt f L ((0 : ℝ) • jetMomentumBasis a) := by
      simpa only [zero_smul] using hL
    change deriv (f ∘ fun t : ℝ => t • jetMomentumBasis a) 0 = _
    simpa only [one_smul] using
      (hL'.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).smul_const
        (jetMomentumBasis a))).deriv
  have hq : q.1 • jetMomentumBasis 0 + q.2 • jetMomentumBasis 1 = q := by
    ext <;> simp [jetMomentumBasis]
  rw [JetKernel.localize_quadratic_symbol, Fin.sum_univ_two, hd, hd]
  change (s : ℂ) * (K.symbol 1 (jetQuadraticLabels w) 0 / (s : ℂ)) +
      (L (jetMomentumBasis 0) * (q.1 : ℂ) + L (jetMomentumBasis 1) * (q.2 : ℂ)) = _
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs)]
  congr 1
  conv_rhs => rw [← hq, map_add, map_smul, map_smul]
  simp only [Complex.real_smul, mul_comm]

/-- Reinsertion of the actual affine quadratic Taylor symbol commutes
with a change of physical momentum coordinates (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). The two engineering scales can differ. The hypothesis
compares only the original quadratic germs and the conclusion compares
the full reinserted polynomials on diagonal momenta. -/
theorem criticalReferenceLocalizedQuadratic_move_of_symbol_germ
    [JetSamplingKernel] {p p' : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (K' : JetKernel p') {s s' : ℝ} (hs : s ≠ 0) (hs' : s' ≠ 0)
    (T : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) (w : Fin 2)
    (h : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ),
      K.symbol 1 (jetQuadraticLabels w) (fun _ => q) =
        K'.symbol 1 (jetQuadraticLabels w) (fun _ => T q))
    (h' : DifferentiableAt ℝ
      (fun q => K'.symbol 1 (jetQuadraticLabels w) (fun _ => q)) 0)
    (q : ℝ × ℝ) :
    (JetKernel.localize p s (K.localReadout s)).symbol 1 (jetQuadraticLabels w)
      (fun _ => q) =
      (JetKernel.localize p' s' (K'.localReadout s')).symbol 1 (jetQuadraticLabels w)
        (fun _ => T q) := by
  let f := fun q : ℝ × ℝ => K.symbol 1 (jetQuadraticLabels w) (fun _ => q)
  let f' := fun q : ℝ × ℝ => K'.symbol 1 (jetQuadraticLabels w) (fun _ => q)
  change f =ᶠ[𝓝 0] f' ∘ T at h
  have h₀ : K.symbol 1 (jetQuadraticLabels w) 0 = K'.symbol 1 (jetQuadraticLabels w) 0 := by
    have he := Filter.EventuallyEq.eq_of_nhds h
    simpa only [f, f', Function.comp_apply, map_zero, Pi.zero_def] using he
  have hd : HasFDerivAt f' (fderiv ℝ f' 0) 0 := h'.hasFDerivAt
  have hdT : HasFDerivAt f' (fderiv ℝ f' 0) (T 0) := by simpa only [map_zero] using hd
  have hDT : HasFDerivAt f ((fderiv ℝ f' 0).comp T.toContinuousLinearMap) 0 :=
    (hdT.comp 0 T.toContinuousLinearMap.hasFDerivAt).congr_of_eventuallyEq h
  rw [referenceLocalizedQuadratic_eq_taylor K s hs w _ hDT,
    referenceLocalizedQuadratic_eq_taylor K' s' hs' w _ hd, h₀]
  rfl

/-- Compare the actual causal readouts on two adapted charts
(§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). The readout comparisons are
tested on the one scalar history generated by the base chart.
The quartic readout is unrescaled in both charts. The normalization
recursion and the subtraction of the input coupling preserve the
same determinant factor in the project beta. -/
theorem normalizedPureReferenceBeta_determinant_scaling_of_base_readouts
    (D D₀ : AdaptedInfraredCutoffData) (u : ℝ)
    (hreadouts :
      let Δ := |D.A.toLinearEquiv.toLinearMap.det|
      let Δ₀ := |D₀.A.toLinearEquiv.toLinearMap.det|
      let l := fun _ : ℕ => Δ * u
      let l₀ := fun _ : ℕ => Δ₀ * u
      let R₀ := criticalCausalNormalization (criticalCanonicalNormalizationJet D₀ l₀)
      ∀ j,
        let U := criticalCanonicalReferenceUnrescaled D l R₀.z j
        let U₀ := criticalCanonicalReferenceUnrescaled D₀ l₀ R₀.z j
        criticalReferenceScalarReadout D j U = criticalReferenceScalarReadout D₀ j U₀ ∧
          (U.localReadout (infraredScale D.shell (j + 1))).quartic.re =
            (Δ / Δ₀) * (U₀.localReadout (infraredScale D₀.shell (j + 1))).quartic.re) :
    let Δ := |D.A.toLinearEquiv.toLinearMap.det|
    let Δ₀ := |D₀.A.toLinearEquiv.toLinearMap.det|
    normalizedPureReferenceBeta D (fun _ => Δ * u) =
      fun j => Δ * (normalizedPureReferenceBeta D₀ (fun _ => Δ₀ * u) j / Δ₀) := by
  let Δ := |D.A.toLinearEquiv.toLinearMap.det|
  let Δ₀ := |D₀.A.toLinearEquiv.toLinearMap.det|
  let l := fun _ : ℕ => Δ * u
  let l₀ := fun _ : ℕ => Δ₀ * u
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D l)
  let R₀ := criticalCausalNormalization (criticalCanonicalNormalizationJet D₀ l₀)
  have hstep (A : AdaptedInfraredCutoffData) (q : ℕ → ℝ) (j : ℕ) :
      let S := criticalCausalNormalization (criticalCanonicalNormalizationJet A q)
      S.z (j + 1) = criticalReferenceScalarReadout A j
        (criticalCanonicalReferenceUnrescaled A q S.z j) := by
    intro S
    have hf (x : ℕ → ℝ) (k : ℕ) (hk : k ≤ j) :
        criticalExtendPrefix (fun i : Fin (j + 1) => x i.val) k = x k := by
      simp only [criticalExtendPrefix, dite_eq_left (Nat.lt_succ_of_le hk)]
    rw [(S.step j).1]
    exact congrArg (criticalReferenceScalarReadout A j)
      (criticalCanonicalReferenceUnrescaled_congr_prefix A j (hf q) (hf S.z))
  have hz : R.z = R₀.z := by
    funext k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero => exact R.z_zero.trans R₀.z_zero.symm
      | succ j =>
        rw [show R.z (j + 1) = _ from hstep D l j,
          criticalCanonicalReferenceUnrescaled_congr_prefix D j (fun _ _ => rfl)
            (fun k hk => ih k (Nat.lt_succ_of_le hk)),
          show R₀.z (j + 1) = _ from hstep D₀ l₀ j]
        exact (hreadouts j).1
  have hΔ₀ : Δ₀ ≠ 0 :=
    abs_ne_zero.mpr (LinearEquiv.isUnit_det' D₀.A.toLinearEquiv).ne_zero
  change normalizedPureReferenceBeta D l = fun j => Δ * (normalizedPureReferenceBeta D₀ l₀ j / Δ₀)
  funext j
  simp only [normalizedPureReferenceBeta, sourceRGAction_localPart_mk]
  change (((criticalCanonicalReferenceUnrescaled D l R.z j).localReadout
      (infraredScale D.shell (j + 1))).quartic.re / (1 + R.z (j + 1)) ^ 2 - l j) =
    Δ * ((((criticalCanonicalReferenceUnrescaled D₀ l₀ R₀.z j).localReadout
      (infraredScale D₀.shell (j + 1))).quartic.re / (1 + R₀.z (j + 1)) ^ 2 - l₀ j) / Δ₀)
  rw [hz, (hreadouts j).2]
  dsimp only [l, l₀]
  rw [sub_div, mul_div_cancel_left₀ u hΔ₀, mul_sub]
  rw [div_eq_mul_inv, mul_assoc]
  ring

end TiltedIsing.Impl.RG
