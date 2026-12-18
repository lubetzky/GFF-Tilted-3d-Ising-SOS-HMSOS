-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Height.HeightSpectralTorus
public import TiltedIsing.Impl.RG.CoefficientRgBulkSourceCarrier
import Mathlib.Tactic

/-!
# The matrix spectral density of the edge-pair covariances

Plancherel on `ℤ²` for the second cumulants of the edge indicators of a stationary lozenge law
(§5.7.2 [`sec:height-covariance`] and Theorem 5.54 [`thm:height-spectral-density`]). By
`eq:bulk-response-decay` the covariances are `O((1+|x|)^{-3/2})`, hence square summable; the
covariance is positive definite, so the `L²` density is almost everywhere positive semidefinite.
Conventions: height momentum, `κ(e.1 - f.1) = (2π)^{-2} ∫ e^{ip·(e.1-f.1)} S(p)`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal ComplexConjugate ComplexOrder

namespace TiltedIsing.Impl.Height
open TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Dimers (PlaneHoneycombMatching)
open TiltedIsing.Impl.Lozenge (blackVertex)

noncomputable section

local instance haarMeasureSpaceEdge : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance haarProbabilityEdge : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private instance decidableEdgePairPartition (P : Finset (Finset (Fin 2))) :
    Decidable (IsCoefficientRgSetPartition P) := by
  unfold IsCoefficientRgSetPartition
  infer_instance

private theorem edgePairPartitions :
    ((Finset.univ : Finset (Finset (Finset (Fin 2)))).filter IsCoefficientRgSetPartition) =
      {{(Finset.univ : Finset (Fin 2))}, {{0}, {1}}} := by
  decide

private theorem edgeIndicator_measurable' (e : CoefficientRgEdge) :
    Measurable (fun M : PlaneHoneycombMatching => coefficientRgEdgeIndicator M e) := by
  have : (fun M : PlaneHoneycombMatching => coefficientRgEdgeIndicator M e) =
      ({M : PlaneHoneycombMatching | M.val (blackVertex e.1) = e.2} : Set _).indicator
        (fun _ => (1 : ℝ)) := by
    funext M
    simp [coefficientRgEdgeIndicator, Set.indicator]
  rw [this]
  exact measurable_const.indicator (orientation_event_measurable _ _)

private theorem edgeIndicator_abs_le (M : PlaneHoneycombMatching) (e : CoefficientRgEdge) :
    ‖coefficientRgEdgeIndicator M e‖ ≤ 1 := by
  simp only [coefficientRgEdgeIndicator]
  split_ifs <;> norm_num

/-- The second cumulant of two edge indicators is their covariance. -/
theorem coefficientRgEdgeCumulant_two_eq_cov (ν : StationaryErgodicLozengeLaw)
    (e f : CoefficientRgEdge) :
    coefficientRgEdgeCumulant ν 2 ![e, f] =
      (∫ M, coefficientRgEdgeIndicator M e * coefficientRgEdgeIndicator M f ∂ν.measure) -
        (∫ M, coefficientRgEdgeIndicator M e ∂ν.measure) *
          (∫ M, coefficientRgEdgeIndicator M f ∂ν.measure) := by
  have hpart (h : DecidablePred (@IsCoefficientRgSetPartition 2)) :
      @Finset.filter _ _ h Finset.univ = {{(Finset.univ : Finset (Fin 2))}, {{0}, {1}}} :=
    (@Finset.filter_congr_decidable _ _ _ h decidableEdgePairPartition).trans edgePairPartitions
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hparts_ne : ({(Finset.univ : Finset (Fin 2))} : Finset _) ≠ {{0}, {1}} := by decide
  have hblocks_ne : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  have hlabels_ne : (0 : Fin 2) ≠ 1 := by decide
  unfold coefficientRgEdgeCumulant
  rw [dite_eq_right (by decide : ¬ 2 = 0), hpart]
  rw [Finset.sum_pair hparts_ne, Finset.card_singleton, Finset.prod_singleton,
    Finset.card_pair_eq_two_iff.mpr hblocks_ne, Finset.prod_pair hblocks_ne]
  simp only [coefficientRgEdgeBlockMoment, huniv, Finset.prod_pair hlabels_ne,
    Finset.prod_singleton, show ![e, f] (0 : Fin 2) = e from rfl,
    show ![e, f] (1 : Fin 2) = f from rfl]
  norm_num
  ring

/-- The edge-pair covariance as a function of the displacement and the two edge types. -/
def edgeCovariance (ν : StationaryErgodicLozengeLaw) (x : ℤ × ℤ) (r s : Fin 3) : ℂ :=
  ((coefficientRgEdgeCumulant ν 2 ![((x : ℤ × ℤ), r), ((0 : (ℤ × ℤ)), s)] : ℝ) : ℂ)

/-- Translation covariance of the response data gives the covariance as a function of the
displacement. -/
theorem edgeCovariance_eq (ν : StationaryErgodicLozengeLaw)
    (B : CoefficientRgBulkSourceResponseData ν) (e f : CoefficientRgEdge) :
    ((coefficientRgEdgeCumulant ν 2 ![e, f] : ℝ) : ℂ) = edgeCovariance ν (e.1 - f.1) e.2 f.2 := by
  have h1 := B.cumulant_eq 2 (by norm_num) ![e, f]
  have h2 := B.translation_covariant 2 ![e, f] (-f.1)
  have h3 := B.cumulant_eq 2 (by norm_num) ![((e.1 - f.1 : ℤ × ℤ), e.2), ((0 : ℤ × ℤ), f.2)]
  have h4 : (fun i => ((![e, f] i).1 + -f.1, (![e, f] i).2)) =
      ![((e.1 - f.1 : ℤ × ℤ), e.2), ((0 : ℤ × ℤ), f.2)] := by
    funext i
    fin_cases i
    · simp [sub_eq_add_neg]
    · simp
  unfold edgeCovariance
  rw [h1, ← h2, h4, ← h3]

private def edgeCentered (ν : StationaryErgodicLozengeLaw) (e : CoefficientRgEdge)
    (M : PlaneHoneycombMatching) : ℝ :=
  coefficientRgEdgeIndicator M e - ∫ M', coefficientRgEdgeIndicator M' e ∂ν.measure

private theorem edgeCentered_measurable (ν : StationaryErgodicLozengeLaw) (e : CoefficientRgEdge) :
    Measurable (edgeCentered ν e) :=
  (edgeIndicator_measurable' e).sub measurable_const

private theorem edgeCentered_bound (ν : StationaryErgodicLozengeLaw) (e : CoefficientRgEdge)
    (M : PlaneHoneycombMatching) : ‖edgeCentered ν e M‖ ≤ 2 := by
  have := ν.probability
  have h1 := edgeIndicator_abs_le M e
  have h2 : ‖∫ M', coefficientRgEdgeIndicator M' e ∂ν.measure‖ ≤ 1 := by
    refine (norm_integral_le_of_norm_le_const (C := 1) (Filter.Eventually.of_forall fun M' =>
      edgeIndicator_abs_le M' e)).trans ?_
    simp
  unfold edgeCentered
  calc _ ≤ ‖coefficientRgEdgeIndicator M e‖ + ‖∫ M', coefficientRgEdgeIndicator M' e ∂ν.measure‖ :=
        norm_sub_le _ _
    _ ≤ 2 := by linarith

private theorem edgeCentered_mul_integrable (ν : StationaryErgodicLozengeLaw)
    (e f : CoefficientRgEdge) :
    Integrable (fun M => edgeCentered ν e M * edgeCentered ν f M) ν.measure := by
  have := ν.probability
  refine Integrable.of_bound ((edgeCentered_measurable ν e).mul
    (edgeCentered_measurable ν f)).aestronglyMeasurable 4 (Filter.Eventually.of_forall fun M => ?_)
  rw [norm_mul]
  nlinarith [edgeCentered_bound ν e M, edgeCentered_bound ν f M, norm_nonneg (edgeCentered ν e M),
    norm_nonneg (edgeCentered ν f M)]

private theorem cumulant_two_eq_integral_centered (ν : StationaryErgodicLozengeLaw)
    (e f : CoefficientRgEdge) :
    coefficientRgEdgeCumulant ν 2 ![e, f] = ∫ M, edgeCentered ν e M * edgeCentered ν f M ∂ν.measure := by
  have := ν.probability
  rw [coefficientRgEdgeCumulant_two_eq_cov]
  set m := ∫ M, coefficientRgEdgeIndicator M e ∂ν.measure
  set n := ∫ M, coefficientRgEdgeIndicator M f ∂ν.measure
  have hI : Integrable (fun M => coefficientRgEdgeIndicator M e) ν.measure :=
    Integrable.of_bound (edgeIndicator_measurable' e).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun M => edgeIndicator_abs_le M e)
  have hJ : Integrable (fun M => coefficientRgEdgeIndicator M f) ν.measure :=
    Integrable.of_bound (edgeIndicator_measurable' f).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun M => edgeIndicator_abs_le M f)
  have hIJ : Integrable (fun M => coefficientRgEdgeIndicator M e * coefficientRgEdgeIndicator M f)
      ν.measure :=
    Integrable.of_bound ((edgeIndicator_measurable' e).mul (edgeIndicator_measurable' f)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun M => by
        rw [norm_mul]
        simpa using mul_le_mul (edgeIndicator_abs_le M e) (edgeIndicator_abs_le M f)
          (norm_nonneg _) zero_le_one)
  have : ∀ M, edgeCentered ν e M * edgeCentered ν f M =
      (coefficientRgEdgeIndicator M e * coefficientRgEdgeIndicator M f - n * coefficientRgEdgeIndicator M e)
        - m * coefficientRgEdgeIndicator M f + m * n := by
    intro M; simp only [edgeCentered, m, n]; ring
  simp_rw [this]
  have hA : Integrable (fun M => coefficientRgEdgeIndicator M e * coefficientRgEdgeIndicator M f -
      n * coefficientRgEdgeIndicator M e) ν.measure := hIJ.sub (hI.const_mul n)
  have hB : Integrable (fun M => coefficientRgEdgeIndicator M e * coefficientRgEdgeIndicator M f -
      n * coefficientRgEdgeIndicator M e - m * coefficientRgEdgeIndicator M f) ν.measure :=
    hA.sub (hJ.const_mul m)
  rw [integral_add hB (integrable_const _), integral_sub hA (hJ.const_mul m),
    integral_sub hIJ (hI.const_mul n), integral_const_mul, integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  ring

/-- The edge-pair covariance is a positive-definite function. -/
theorem edgeCovariance_positive (ν : StationaryErgodicLozengeLaw)
    (B : CoefficientRgBulkSourceResponseData ν) (A : Finset (ℤ × ℤ)) (α : Fin 3 → ℤ × ℤ → ℂ) :
    0 ≤ ∑ r, ∑ s, ∑ x ∈ A, ∑ y ∈ A, α r x * conj (α s y) * edgeCovariance ν (x - y) r s := by
  have := ν.probability
  let Y : Fin 3 → ℤ × ℤ → PlaneHoneycombMatching → ℝ := fun r x => edgeCentered ν (x, r)
  have hcov : ∀ r s x y, edgeCovariance ν (x - y) r s =
      ∫ M, ((Y r x M * Y s y M : ℝ) : ℂ) ∂ν.measure := by
    intro r s x y
    rw [← edgeCovariance_eq ν B (x, r) (y, s), cumulant_two_eq_integral_centered, integral_complex_ofReal]
  have hint : ∀ r s x y, Integrable (fun M => ((Y r x M * Y s y M : ℝ) : ℂ)) ν.measure :=
    fun r s x y => (edgeCentered_mul_integrable ν (x, r) (y, s)).ofReal
  let Z : PlaneHoneycombMatching → ℂ := fun M => ∑ r, ∑ x ∈ A, α r x * ((Y r x M : ℝ) : ℂ)
  have hpt : ∀ M, ∑ r, ∑ s, ∑ x ∈ A, ∑ y ∈ A, α r x * conj (α s y) * ((Y r x M * Y s y M : ℝ) : ℂ) =
      ((Complex.normSq (Z M) : ℝ) : ℂ) := by
    intro M
    rw [← Complex.mul_conj]
    simp only [Z, map_sum, map_mul, Complex.conj_ofReal]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    push_cast
    ring
  calc (0 : ℂ) ≤ ∫ M, ((Complex.normSq (Z M) : ℝ) : ℂ) ∂ν.measure := by
        rw [integral_complex_ofReal]
        exact_mod_cast integral_nonneg fun M => Complex.normSq_nonneg _
    _ = _ := by
        simp_rw [← hpt, hcov]
        have hI4 : ∀ r s x y, Integrable (fun M => α r x * conj (α s y) * ((Y r x M * Y s y M : ℝ) : ℂ))
            ν.measure := fun r s x y => (hint r s x y).const_mul _
        rw [integral_finsetSum _ (fun r _ => integrable_finsetSum _ fun s _ =>
          integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hI4 r s x y)]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [integral_finsetSum _ (fun s _ =>
          integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hI4 r s x y)]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [integral_finsetSum _ (fun x _ =>
          integrable_finsetSum _ fun y _ => hI4 r s x y)]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [integral_finsetSum _ (fun y _ => hI4 r s x y)]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [integral_const_mul]

private theorem sq_rpow_decay (s₀ : ℝ) (hs : 0 < s₀) (x₁ x₂ : ℝ) :
    ((1 + s₀ * Real.sqrt (x₁ ^ 2 + x₂ ^ 2)) ^ (-(3 / 2 : ℝ))) ^ 2 ≤
      (min 1 s₀) ^ (-(3 : ℝ)) * ((1 + |x₁|) ^ (-(3 / 2 : ℝ)) * (1 + |x₂|) ^ (-(3 / 2 : ℝ))) := by
  set m := min 1 s₀ with hm
  have hm0 : 0 < m := lt_min one_pos hs
  set n := Real.sqrt (x₁ ^ 2 + x₂ ^ 2) with hn
  have hn0 : 0 ≤ n := Real.sqrt_nonneg _
  set t := 1 + s₀ * n with ht
  have ht0 : 0 < t := by positivity
  have h1 : |x₁| ≤ n := by
    rw [hn]; exact Real.abs_le_sqrt (by nlinarith [sq_nonneg x₂])
  have h2 : |x₂| ≤ n := by
    rw [hn]; exact Real.abs_le_sqrt (by nlinarith [sq_nonneg x₁])
  set a := 1 + |x₁| with ha
  set b := 1 + |x₂| with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have htm : m * (1 + n) ≤ t := by
    have : m ≤ 1 := min_le_left _ _
    have : m ≤ s₀ := min_le_right _ _
    rw [ht]; nlinarith
  have hab : a * b ≤ (1 + n) ^ 2 := by
    rw [ha, hb]; nlinarith [abs_nonneg x₁, abs_nonneg x₂]
  set w := Real.sqrt (a * b) with hw
  have hw0 : 0 < w := Real.sqrt_pos.2 (by positivity)
  have hwn : w ≤ 1 + n := by
    rw [hw]; exact Real.sqrt_le_iff.2 ⟨by positivity, hab⟩
  have htw : m * w ≤ t := (mul_le_mul_of_nonneg_left hwn hm0.le).trans htm
  have hmw0 : 0 < m * w := by positivity
  calc (t ^ (-(3 / 2 : ℝ))) ^ 2 = t ^ (-(3 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
    _ ≤ (m * w) ^ (-(3 : ℝ)) := Real.rpow_le_rpow_of_nonpos hmw0 htw (by norm_num)
    _ = m ^ (-(3 : ℝ)) * (a ^ (-(3 / 2 : ℝ)) * b ^ (-(3 / 2 : ℝ))) := by
        rw [Real.mul_rpow hm0.le hw0.le, hw, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
          Real.mul_rpow ha0.le hb0.le]
        norm_num

private theorem summable_one_add_abs_rpow :
    Summable fun n : ℤ => (1 + |(n : ℝ)|) ^ (-(3 / 2 : ℝ)) := by
  have h1 := (Real.summable_one_div_int_add_rpow 1 (3 / 2)).2 (by norm_num)
  have h2 := (Real.summable_one_div_int_add_rpow (-1) (3 / 2)).2 (by norm_num)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (h1.add h2)
  have e : ∀ x : ℝ, 0 ≤ x → x ^ (-(3 / 2 : ℝ)) = 1 / x ^ (3 / 2 : ℝ) := by
    intro x hx; rw [Real.rpow_neg hx, one_div]
  rw [e _ (by positivity)]
  rcases le_or_gt 0 n with hn | hn
  · have : (1 + |(n : ℝ)|) = |(n : ℝ) + 1| := by
      rw [abs_of_nonneg (by exact_mod_cast hn), abs_of_nonneg (by positivity)]; ring
    rw [this]
    have : 0 ≤ 1 / |(n : ℝ) + -1| ^ (3 / 2 : ℝ) := by positivity
    linarith
  · have : (1 + |(n : ℝ)|) = |(n : ℝ) + -1| := by
      have : (n : ℝ) < 0 := by exact_mod_cast hn
      rw [abs_of_neg this, abs_of_neg (by linarith)]; ring
    rw [this]
    have : 0 ≤ 1 / |(n : ℝ) + 1| ^ (3 / 2 : ℝ) := by positivity
    linarith

private theorem tupleDiameter_ge (x : ℤ × ℤ) (r s : Fin 3) :
    Real.sqrt (((x.1 : ℤ) : ℝ) ^ 2 + ((x.2 : ℤ) : ℝ) ^ 2) ≤
      coefficientRgEdgeTupleDiameter ![((x : ℤ × ℤ), r), ((0 : ℤ × ℤ), s)] := by
  unfold coefficientRgEdgeTupleDiameter
  rw [dif_neg (by norm_num)]
  refine le_trans (le_of_eq ?_) (Finset.le_sup' (fun ij : Fin 2 × Fin 2 =>
    Real.sqrt ((((![((x : ℤ × ℤ), r), ((0 : ℤ × ℤ), s)] ij.1).1.1 -
      (![((x : ℤ × ℤ), r), ((0 : ℤ × ℤ), s)] ij.2).1.1 : ℤ) : ℝ) ^ 2 +
      (((![((x : ℤ × ℤ), r), ((0 : ℤ × ℤ), s)] ij.1).1.2 -
      (![((x : ℤ × ℤ), r), ((0 : ℤ × ℤ), s)] ij.2).1.2 : ℤ) : ℝ) ^ 2))
    (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2))))
  simp

/-- The edge-pair covariance is square summable. -/
theorem edgeCovariance_sq_summable (ν : StationaryErgodicLozengeLaw)
    (B : CoefficientRgBulkSourceResponseData ν) (r s : Fin 3) :
    Summable fun x : ℤ × ℤ => ‖edgeCovariance ν x r s‖ ^ 2 := by
  have hC := B.C_pos
  have hs := B.s₀_pos
  have hmaj : Summable fun x : ℤ × ℤ => B.C ^ 2 * (min 1 B.s₀) ^ (-(3 : ℝ)) *
      ((1 + |((x.1 : ℤ) : ℝ)|) ^ (-(3 / 2 : ℝ)) * (1 + |((x.2 : ℤ) : ℝ)|) ^ (-(3 / 2 : ℝ))) :=
    (Summable.mul_of_nonneg summable_one_add_abs_rpow summable_one_add_abs_rpow
      (fun n => by positivity) (fun n => by positivity)).mul_left _
  refine Summable.of_nonneg_of_le (fun x => sq_nonneg _) (fun x => ?_) hmaj
  set n := Real.sqrt (((x.1 : ℤ) : ℝ) ^ 2 + ((x.2 : ℤ) : ℝ) ^ 2) with hn
  have hdec := B.pair_response_decay ![((x : ℤ × ℤ), r), ((0 : ℤ × ℤ), s)]
  have hκ : ‖edgeCovariance ν x r s‖ =
      ‖B.coefficient 2 ![((x : ℤ × ℤ), r), ((0 : ℤ × ℤ), s)]‖ := by
    unfold edgeCovariance
    rw [B.cumulant_eq 2 (by norm_num)]
  have hdiam := tupleDiameter_ge x r s
  have hn0 : 0 ≤ n := Real.sqrt_nonneg _
  have hmono : (1 + B.s₀ * coefficientRgEdgeTupleDiameter
        ![((x : ℤ × ℤ), r), ((0 : ℤ × ℤ), s)]) ^ (-(3 / 2 : ℝ)) ≤
      (1 + B.s₀ * n) ^ (-(3 / 2 : ℝ)) := by
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
    nlinarith
  have h1 : ‖edgeCovariance ν x r s‖ ≤ B.C * (1 + B.s₀ * n) ^ (-(3 / 2 : ℝ)) := by
    rw [hκ]
    exact hdec.trans (mul_le_mul_of_nonneg_left hmono hC.le)
  have h2 := sq_rpow_decay B.s₀ hs ((x.1 : ℤ) : ℝ) ((x.2 : ℤ) : ℝ)
  calc ‖edgeCovariance ν x r s‖ ^ 2 ≤ (B.C * (1 + B.s₀ * n) ^ (-(3 / 2 : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = B.C ^ 2 * ((1 + B.s₀ * n) ^ (-(3 / 2 : ℝ))) ^ 2 := by ring
    _ ≤ B.C ^ 2 * ((min 1 B.s₀) ^ (-(3 : ℝ)) *
        ((1 + |((x.1 : ℤ) : ℝ)|) ^ (-(3 / 2 : ℝ)) * (1 + |((x.2 : ℤ) : ℝ)|) ^ (-(3 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = _ := by ring

/-- A matrix spectral density of the edge-pair covariances of a stationary lozenge law, in the
height-momentum convention: the torus functions `F r s` are the `L²` Fourier transforms of the
second cumulants, and the planar density is `p ↦ F r s (momentumTorusPoint p)`. -/
structure EdgeSpectralDensity (ν : StationaryErgodicLozengeLaw)
    (F : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ) : Prop where
  measurable : ∀ r s, Measurable (F r s)
  memLp : ∀ r s, MemLp (F r s) 2 (volume : Measure (UnitAddTorus (Fin 2)))
  fourier : ∀ e f : CoefficientRgEdge,
    ((coefficientRgEdgeCumulant ν 2 ![e, f] : ℝ) : ℂ) =
      (∫ p in heightSpectralSquare,
        heightTestPhase p (e.1 - f.1) * F e.2 f.2 (momentumTorusPoint p)) /
          (((2 * Real.pi) ^ 2 : ℝ) : ℂ)

/-- Existence of the edge spectral density, with almost-everywhere positive semidefiniteness
(Plancherel on `ℤ²` for the square-summable covariance, `eq:bulk-response-decay` in `thm:height-spectral-density`). -/
theorem exists_edgeSpectralDensity (ν : StationaryErgodicLozengeLaw)
    (B : CoefficientRgBulkSourceResponseData ν) :
    ∃ F : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ, EdgeSpectralDensity ν F ∧
      ∀ u : Fin 3 → ℂ, ∀ᵐ t ∂(volume : Measure (UnitAddTorus (Fin 2))),
        0 ≤ ∑ r, ∑ s, conj (u r) * F r s t * u s := by
  obtain ⟨F, hm, hL, hF, hpsd⟩ := exists_planar_matrix_of_positiveDefinite
    (fun x r s => edgeCovariance ν x r s) (edgeCovariance_sq_summable ν B)
    (fun A α => edgeCovariance_positive ν B A α)
  refine ⟨F, ⟨hm, hL, fun e f => ?_⟩, hpsd⟩
  rw [edgeCovariance_eq ν B e f, hF]

/-- Uniqueness of the edge spectral density. -/
theorem EdgeSpectralDensity.ae_eq {ν : StationaryErgodicLozengeLaw}
    {F G : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ}
    (hF : EdgeSpectralDensity ν F) (hG : EdgeSpectralDensity ν G) (r s : Fin 3) :
    F r s =ᵐ[volume] G r s := by
  have hpi : (((2 * Real.pi) ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hFG : ∀ n : Fin 2 → ℤ, UnitAddTorus.mFourierCoeff (fun t => F r s t - G r s t) n = 0 := by
    intro n
    have h1 := hF.fourier ((-(n 0), -(n 1)), r) ((0, 0), s)
    have h2 := hG.fourier ((-(n 0), -(n 1)), r) ((0, 0), s)
    rw [h1] at h2
    have h3 := (div_left_inj' hpi).1 h2
    have e1 := integral_square_phase_comp (-n) (hF.measurable r s).aestronglyMeasurable
    have e2 := integral_square_phase_comp (-n) (hG.measurable r s).aestronglyMeasurable
    simp only [Pi.neg_apply] at e1 e2
    simp only [Prod.mk_sub_mk, sub_zero] at h3
    rw [e1, e2] at h3
    have h4 := mul_left_cancel₀ hpi h3
    have hiF := integrable_mFourier_mul (-n) ((hF.memLp r s).integrable (by norm_num))
    have hiG := integrable_mFourier_mul (-n) ((hG.memLp r s).integrable (by norm_num))
    unfold UnitAddTorus.mFourierCoeff
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub hiF hiG, h4, sub_self]
  have := ae_eq_zero_of_mFourierCoeff_eq_zero ((hF.memLp r s).sub (hG.memLp r s)) hFG
  filter_upwards [this] with t ht
  simpa [sub_eq_zero] using ht

/-- Every edge spectral density is almost everywhere positive semidefinite. -/
theorem EdgeSpectralDensity.psd {ν : StationaryErgodicLozengeLaw}
    (B : CoefficientRgBulkSourceResponseData ν)
    {F : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ} (hF : EdgeSpectralDensity ν F)
    (u : Fin 3 → ℂ) :
    ∀ᵐ t ∂(volume : Measure (UnitAddTorus (Fin 2))),
      0 ≤ ∑ r, ∑ s, conj (u r) * F r s t * u s := by
  obtain ⟨F₀, h₀, hpsd⟩ := exists_edgeSpectralDensity ν B
  have hall : ∀ᵐ t ∂(volume : Measure (UnitAddTorus (Fin 2))), ∀ r s, F r s t = F₀ r s t := by
    rw [ae_all_iff]; intro r
    rw [ae_all_iff]; intro s
    exact hF.ae_eq h₀ r s
  filter_upwards [hpsd u, hall] with t h1 h2
  simp_rw [h2]
  exact h1

/-- Positivity for all test vectors simultaneously, almost everywhere. -/
theorem EdgeSpectralDensity.psd_all {ν : StationaryErgodicLozengeLaw}
    (B : CoefficientRgBulkSourceResponseData ν)
    {F : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ} (hF : EdgeSpectralDensity ν F) :
    ∀ᵐ t ∂(volume : Measure (UnitAddTorus (Fin 2))),
      ∀ u : Fin 3 → ℂ, 0 ≤ ∑ r, ∑ s, conj (u r) * F r s t * u s := by
  have hcont : ∀ t : UnitAddTorus (Fin 2),
      Continuous fun u : Fin 3 → ℂ => ∑ r, ∑ s, conj (u r) * F r s t * u s := fun t =>
    continuous_finset_sum _ fun r _ => continuous_finset_sum _ fun s _ =>
      ((Complex.continuous_conj.comp (continuous_apply r)).mul continuous_const).mul
        (continuous_apply s)
  exact ae_forall_nonneg_of_forall_ae
    (fun (t : UnitAddTorus (Fin 2)) (u : Fin 3 → ℂ) => ∑ r, ∑ s, conj (u r) * F r s t * u s)
    hcont (fun u => hF.psd B u)

/-- The planar form of the positivity statement on the momentum square. -/
theorem EdgeSpectralDensity.psd_square {ν : StationaryErgodicLozengeLaw}
    (B : CoefficientRgBulkSourceResponseData ν)
    {F : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ} (hF : EdgeSpectralDensity ν F)
    (u : Fin 3 → ℂ) :
    ∀ᵐ p ∂(volume.restrict heightSpectralSquare),
      0 ≤ ∑ r, ∑ s, conj (u r) * F r s (momentumTorusPoint p) * u s :=
  ae_square_of_ae_torus (hF.psd B u)

/-- The planar form of `EdgeSpectralDensity.psd_all`. -/
theorem EdgeSpectralDensity.psd_all_square {ν : StationaryErgodicLozengeLaw}
    (B : CoefficientRgBulkSourceResponseData ν)
    {F : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ} (hF : EdgeSpectralDensity ν F) :
    ∀ᵐ p ∂(volume.restrict heightSpectralSquare), ∀ u : Fin 3 → ℂ,
      0 ≤ ∑ r, ∑ s, conj (u r) * F r s (momentumTorusPoint p) * u s :=
  ae_square_of_ae_torus (P := fun t => ∀ u : Fin 3 → ℂ, 0 ≤ ∑ r, ∑ s, conj (u r) * F r s t * u s)
    (hF.psd_all B)

end

end TiltedIsing.Impl.Height
