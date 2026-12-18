-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSampledSourceWeight
public import TiltedIsing.Impl.RG.ReferencePlanarMarkBound
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedExterior
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkGeometry
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedContract
import TiltedIsing.Impl.RG.CommonSignedTreeMarksTaylorFirst
import TiltedIsing.Impl.RG.ReferencePlanarSamplerBound

/-! # Joined mass of the sampled ordinary endpoint before the Taylor trim -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem routeB_ordinaryCoverWeight_le_steiner {n : ℕ} (x : Fin (n+1) → Pt)
    {s κ τ : ℝ} (hs : 0 ≤ s) (hκ : 0 ≤ κ) (hRate : κ * Real.sqrt s ≤ 2*τ) :
    ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) ≤
      referencePlanar_steinerWeight τ (fun i => rgIntegerDisplacement (x i)) := by
  classical
  let S := Finset.univ.image (fun i => rgIntegerDisplacement (x i))
  have hS : S.Nonempty := Finset.univ_nonempty.image _
  have hSame : wickSpatialSites 1 x = S := by simp [wickSpatialSites, S]
  have hScale := wickSpatialLength_sites_scale_le hs one_pos x
  rw [div_one, hSame] at hScale
  unfold referencePlanar_steinerWeight referenceUV_steinerTupleWeight referenceUV_steinerWeight
  refine ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.mpr ?_).trans
    (le_mul_of_one_le_left (Real.exp_pos _).le (by
      have := Metric.diam_nonneg (s := (S : Set (ℝ × ℝ)))
      nlinarith)))
  let r := referenceUV_steinerLength S
  have hr : 0 ≤ r := referenceUV_steinerLength_nonneg _ hS
  calc
    _ ≤ κ * (Real.sqrt s * wickSpatialLength S) := mul_le_mul_of_nonneg_left hScale hκ
    _ ≤ κ * (Real.sqrt s * r) := by
      gcongr
      exact routeB_coverLength_le_steinerLength S hS
    _ = (κ * Real.sqrt s) * r := (mul_assoc ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hRate hr

/-- The actual ordered pretrim seed pays the joined spatial cover
weight from the stronger Steiner-weighted sampled row at each degree. -/
theorem routeB_ordinaryMark_joinedRelativeMass_le
    (p : Fin 2 → ℝ × ℝ) (k : ℝ × ℝ → ℂ)
    (μ : (n : ℕ) → (Fin (n + 1) → Fin 4) → VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ)
    (n : ℕ) {κ τ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hRate : κ * Real.sqrt s ≤ 2*τ) :
    wickJoinedRelativeMass (referencePlanar_markRelative p k μ) κ s n ≤
      ((n+1).factorial : ℝ≥0∞) * ∑ l : Fin (n+1) → Fin 4,
        ∑' y : RGAnchoredPositionTuple n,
          referencePlanar_steinerWeight τ (fun i => rgIntegerDisplacement (y.val i)) *
            ‖referencePlanar_sampledValue k (μ n l) y.val‖ₑ := by
  classical
  let F (a : Fin (n+1) → JetLeg) := ∑' y : RGAnchoredPositionTuple n,
    ‖referencePlanar_markRelative p k μ n a y‖ₑ *
      ENNReal.ofReal (s ^ jetWordOrder a * Real.exp (κ * wickSpatialLength (wickSpatialSites s y.val)))
  let labels (l : Fin (n+1) → Fin 4) : Fin (n+1) → JetLeg := fun i => (l i, JetMultiIndex.zero)
  have hInj : Function.Injective labels := fun _ _ h => funext fun i => congrArg Prod.fst (congrFun h i)
  have hSupport : Function.support F ⊆ Set.range labels := by
    intro a ha
    by_contra hbad
    have hz : ¬ ∀ i, (a i).2 = JetMultiIndex.zero := by
      intro h
      exact hbad ⟨fun i => (a i).1, funext fun i => Prod.ext rfl (h i).symm⟩
    exact ha (by simp [F, referencePlanar_markRelative, hz])
  change (∑' a, F a) ≤ _
  rw [← hInj.tsum_eq hSupport, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  unfold F
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun y => ?_
  have hOrder : jetWordOrder (labels l) = 0 := Finset.sum_eq_zero fun i _ => rfl
  have hPhase : ‖∏ i, renormalizedLatticeCharacter (referencePlanar_legMomentum p (l i))
      (y.val i)‖ₑ = 1 := by rw [← ofReal_norm, norm_prod]; simp
  have hFact : ‖((n+1).factorial : ℂ)‖ₑ = ((n+1).factorial : ℝ≥0∞) := by
    rw [← ofReal_norm, Complex.norm_natCast, ENNReal.ofReal_natCast]
  have hMark : referencePlanar_markRelative p k μ n (labels l) y =
      ((n+1).factorial : ℂ) * referencePlanar_sampledValue k (μ n l) y.val *
        ∏ i, renormalizedLatticeCharacter (referencePlanar_legMomentum p (l i)) (y.val i) := by
    unfold referencePlanar_markRelative
    exact ite_eq_left (show ∀ i, (labels l i).2 = JetMultiIndex.zero from fun _ => rfl)
  rw [hMark, hOrder, pow_zero, one_mul, enorm_mul, enorm_mul, hPhase, mul_one, hFact, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [mul_comm]
  exact mul_le_mul' (routeB_ordinaryCoverWeight_le_steiner y.val hs hκ hRate) le_rfl

/-- The inverse field divisor can be paid from the doubled input
degree price without changing the spatial cover. -/
theorem routeB_normalize_joinedNormAt_le_double {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    {κ b s : ℝ} {ζ : ℂ} (hb : 0 ≤ b) (hζ : ‖ζ⁻¹‖ ≤ 2) :
    wickJoinedNormAt (K.normalize ζ) κ b s ≤ wickJoinedNormAt K κ (2*b) s := by
  unfold wickJoinedNormAt
  refine ENNReal.tsum_le_tsum fun n => ?_
  have hPrice : ENNReal.ofReal ((2*b)^(n+2) * s^((n+2 : ℝ)/2-2)) =
      (2 : ℝ≥0∞)^(n+2) * ENNReal.ofReal (b^(n+2) * s^((n+2 : ℝ)/2-2)) := by
    rw [mul_pow, mul_assoc, ENNReal.ofReal_mul (pow_nonneg (by norm_num) _),
      ENNReal.ofReal_pow (by norm_num : 0 ≤ (2 : ℝ)), ENNReal.ofReal_ofNat]
  rw [hPrice, mul_assoc]
  simp only [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum fun z => ?_
  have hNorm : ‖ζ⁻¹ ^ ((n+2)/2)‖ₑ ≤ (2 : ℝ≥0∞)^(n+2) := by
    rw [← ofReal_norm, norm_pow, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_pow (by norm_num)]
    exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) hζ _).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.div_le_self _ _)))
  simp only [JetKernel.normalize, enorm_mul]
  let row := ENNReal.ofReal (b ^ (n+2) * s ^ ((n+2 : ℝ)/2-2)) *
    ((n+2).factorial : ℝ≥0∞)⁻¹ *
    ENNReal.ofReal (s ^ jetWordOrder a * Real.exp (κ * wickSpatialLength (wickSpatialSites s z.val))) *
    ‖K.value (n+2) a z.val‖ₑ
  calc
    _ = ‖ζ⁻¹ ^ ((n+2)/2)‖ₑ * row := by dsimp only [row]; ac_rfl
    _ ≤ (2 : ℝ≥0∞)^(n+2) * row := mul_le_mul' hNorm le_rfl
    _ = _ := by dsimp only [row]; ac_rfl

/-- The higher-degree part of the ordinary sampled input stays in the
Steiner budget after the Taylor trim. Only the quadratic and quartic
parts use the existing diameter-norm bound. -/
theorem routeB_ordinaryTrim_joinedNormAt_le_sampledRows [JetSamplingKernel]
    (D : InfraredShellData) (p phase : Fin 2 → ℝ × ℝ) (k : ℝ × ℝ → ℂ)
    (μ : (n : ℕ) → (Fin (n + 1) → Fin 4) → VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ)
    {κ τ b s : ℝ} {ζ : ℂ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hb : 0 ≤ b)
    (hRate : κ * Real.sqrt s ≤ 2*τ) (hζ : ‖ζ⁻¹‖ ≤ 2) :
    let K := ((JetKernel.ofRelative p (referencePlanar_markRelative phase k μ)).normalize ζ).trim D 0
    wickJoinedNormAt K κ b s ≤ K.normAt κ b s +
      ∑' n : ℕ, ENNReal.ofReal ((2*b)^(n+2) * s^((n+2 : ℝ)/2-2)) *
        ∑ l : Fin (n+2) → Fin 4, ∑' y : RGAnchoredPositionTuple (n+1),
          referencePlanar_steinerWeight τ (fun i => rgIntegerDisplacement (y.val i)) *
            ‖referencePlanar_sampledValue k (μ (n+1) l) y.val‖ₑ := by
  intro K
  let V := JetKernel.ofRelative p (referencePlanar_markRelative phase k μ)
  refine (wickJoinedNormAt_trim_le_normAt_add_high (V.normalize ζ) D 0 κ b s hs).trans
    (add_le_add le_rfl ?_)
  refine (wickJoinedHighMassAt_le_joinedNormAt _ _ _ _).trans
    ((routeB_normalize_joinedNormAt_le_double V hb hζ).trans
      ((wickJoinedNormAt_ofRelative_le p (referencePlanar_markRelative phase k μ) κ (2*b) s).trans ?_))
  refine ENNReal.tsum_le_tsum fun n => ?_
  have h := routeB_ordinaryMark_joinedRelativeMass_le phase k μ (n+1) hκ hs hRate
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ((mul_le_mul' le_rfl h).trans_eq ?_)
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero (n+2))
    (by simp), one_mul]

/-- At a fixed initial scale, one sampler factor per field slot bounds
the ordinary joined input by the trimmed diameter norm and the pinned
pretrim variation in physical position coordinates. -/
theorem routeB_ordinaryTrim_joinedNormAt_le_variation [JetSamplingKernel] :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (D : InfraredShellData), JetSamplingKernel.Valid D 0 →
      ∀ {κ τ b : ℝ}, 0 ≤ κ → 0 ≤ τ → 0 ≤ b →
        τ ≤ c * Real.sqrt (infraredScale D 0) / 4 →
        κ * Real.sqrt (infraredScale D 0) ≤ 2*τ →
      ∀ (p phase : Fin 2 → ℝ × ℝ) (ζ : ℂ)
        (μ : (n : ℕ) → (Fin (n+1) → Fin 4) → VectorMeasure (Fin (n+1) → ℝ × ℝ) ℂ),
      ‖ζ⁻¹‖ ≤ 2 →
      (∀ n l, IsFiniteMeasure (μ n l).variation) →
      (∀ n l, ∀ᵐ x ∂(μ n l).variation, x 0 = 0) →
      let s := infraredScale D 0
      let B := ENNReal.ofReal ((2 + 48 / (c * Real.sqrt s / 2)^4) * C)
      let k := JetSamplingKernel.kernel D 0
      let K := ((JetKernel.ofRelative p (referencePlanar_markRelative phase k μ)).normalize ζ).trim D 0
      wickJoinedNormAt K κ b s ≤ K.normAt κ b s +
        ∑' n : ℕ, ENNReal.ofReal ((2*b)^(n+2) * s^((n+2 : ℝ)/2-2)) *
          ∑ l : Fin (n+2) → Fin 4, B^(n+2) *
            ∫⁻ x, referencePlanar_steinerWeight τ x ∂(μ (n+1) l).variation := by
  obtain ⟨C, c, hC, hc, hSampler⟩ := referencePlanar_samplingKernel_steinerRow_le
  refine ⟨C, c, hC, hc, ?_⟩
  intro D hD κ τ b hκ hτ hb hCap hRate p phase ζ μ hζ hFin hPin s B k K
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  refine (routeB_ordinaryTrim_joinedNormAt_le_sampledRows D p phase k μ hκ hs.le hb hRate hζ).trans
    (add_le_add le_rfl (ENNReal.tsum_le_tsum fun n => mul_le_mul' le_rfl
      (Finset.sum_le_sum fun l _ => ?_)))
  haveI := hFin (n+1) l
  have hw (x : Fin (n+2) → ℝ × ℝ) :
      (letI : DecidableEq (ℝ × ℝ) := Classical.decEq _;
        ENNReal.ofReal (referenceUV_steinerTupleWeight τ x)) = referencePlanar_steinerWeight τ x := by
    unfold referencePlanar_steinerWeight referenceUV_steinerTupleWeight
    congr 2
    ext y
    simp
  simpa only [hw] using referencePlanar_sampledValue_weighted_le τ hτ k
    (JetSamplingKernel.continuous D 0).measurable B
    (hSampler D 0 hD τ hτ hCap) (n+1) (μ (n+1) l) (hPin (n+1) l)

end TiltedIsing.Impl.RG.Packet3
