-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialAnalytic
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinear
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # The physical first-step derivative for one edge -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- Reindexing the corrected ordered lift by reflected positions reverses
the momentum in the unreflected signed-coordinate formula. The source
support, its ordering sign, and the source edge stay fixed. -/
theorem coefficientRgTorusFirstStepOrderedBulkKernel_eq_reflected
    [LinearOrder FieldOccurrence] (K : Finset FieldOccurrence → ℂ)
    (p : Fin 2 → ℝ × ℝ) (n : ℕ) (α : Fin n → Fin 4) (x : Fin n → ℤ × ℤ) :
    coefficientRgTorusFirstStepOrderedBulkKernel K p n α x =
      initialEndpoint_fermiKernel K (fun ω => -p ω) n α (fun i => -x i) := by
  unfold coefficientRgTorusFirstStepOrderedBulkKernel initialEndpoint_fermiKernel
  congr 1
  unfold infraredFermiPhase
  congr 3
  funext i
  by_cases h : (α i).val % 2 = 0 <;>
    simp [sourceMomentumDot, infraredSignedMomentum, h, rgIntegerDisplacement]

/-- Turning on a single edge retains precisely the restrictions of the
first-integration monomials to that edge (Theorem 5.13 [`thm:bulk-first-step`]). -/
theorem coefficientRgFirstStepSourceMonomial_singleton
    (e : CoefficientRgEdge) (t : ℂ) (m : CoefficientRgFirstStepPlanarMultiIndex) :
    coefficientRgFirstStepSourceMonomial (F := {e}) (fun _ => t) m =
      if m.support ⊆ {e} then t ^ m e else 0 := by
  unfold coefficientRgFirstStepSourceMonomial
  by_cases hm : m.support ⊆ {e}
  · rw [ite_eq_left hm]
    by_cases he : e ∈ m.support
    · rw [Finset.prod_eq_single e]
      · simp
      · intro b hb hbe
        exact (hbe (Finset.mem_singleton.mp (hm hb))).elim
      · exact fun h => (h he).elim
    · have hz : m.support = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        (fun b hb => he ((Finset.mem_singleton.mp (hm hb)) ▸ hb))
      simp [hz, Finsupp.notMem_support_iff.mp he]
  · rw [ite_eq_right hm]
    obtain ⟨b, hb, hbe⟩ := Finset.not_subset.mp hm
    apply Finset.prod_eq_zero hb
    simp [hbe, Finsupp.mem_support_iff.mp hb]

/-- The support coefficient differentiated in a physical one-edge direction
is the signed coefficient of the multiplicity-one index. The estimate at the
full marked radius justifies termwise differentiation on the half-radius
disc (Theorem 5.13 [`thm:bulk-first-step`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem coefficientRgFirstStepSourcePart_singleEdgeDerivative_of_markedNorm
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : NNReal) (hρ : 0 < ρ)
    (h : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    (S : Finset FieldOccurrence) (hS : S.Nonempty) (e : CoefficientRgEdge) :
    HasDerivAt (fun t : ℂ => coefficientRgFirstStepSourcePart w (F := {e}) (fun _ => t) S)
      (w S (Finsupp.single e 1)) 0 ∧
    ∀ t ∈ Metric.ball (0 : ℂ) ((ρ : ℝ) / 2),
      DifferentiableAt ℂ (fun z : ℂ =>
        coefficientRgFirstStepSourcePart w (F := {e}) (fun _ => z) S) t ∧
      ‖deriv (fun z : ℂ => coefficientRgFirstStepSourcePart w (F := {e}) (fun _ => z) S) t‖ ≤
        ∑' m : CoefficientRgFirstStepPlanarMultiIndex,
          if m ≠ 0 ∧ m.support ⊆ {e} then ‖w S m‖ * (ρ : ℝ) ^ m e * (2 / (ρ : ℝ))
          else 0 := by
  let R : ℝ := ρ
  have hR : 0 < R := (show 0 < (ρ : ℝ) from hρ)
  let n (m : CoefficientRgFirstStepPlanarMultiIndex) := m e
  let active (m : CoefficientRgFirstStepPlanarMultiIndex) : Prop :=
    m ≠ 0 ∧ m.support ⊆ {e}
  let g (m : CoefficientRgFirstStepPlanarMultiIndex) (t : ℂ) :=
    if active m then w S m * t ^ n m else 0
  let dg (m : CoefficientRgFirstStepPlanarMultiIndex) (t : ℂ) :=
    if active m then w S m * ((n m : ℂ) * t ^ (n m - 1)) else 0
  have hm_eq (m) (hm : active m) : m = Finsupp.single e (n m) := by
    exact Finsupp.support_subset_singleton.mp hm.2
  have hn (m) (hm : active m) : n m ≠ 0 := by
    intro hz
    exact hm.1 ((hm_eq m hm).trans (by simp [hz]))
  have hd (m) (hm : active m) : m.toMultiset.toList.length = n m := by
    conv_lhs => rw [hm_eq m hm]
    simp [Finsupp.toMultiset_single]
  let M (m : CoefficientRgFirstStepPlanarMultiIndex) :=
    if active m then ‖w S m‖ * R ^ n m * (2 / R) else 0
  have hM : Summable M := by
    have hw := coefficientRgFirstStepSourcePart_summable_of_markedNorm w a c ρ h S hS {e}
    have hs := hw.mul_right (2 / R)
    refine hs.congr fun m => ?_
    by_cases hm : active m
    · simp [M, hm, hm.1, hm.2, hd m hm, R]
    · have hbad : m = 0 ∨ ¬m.support ⊆ {e} := by tauto
      simp only [M, ite_eq_right hm, ite_eq_left hbad, zero_mul]
  have hb (m) (t : ℂ) (ht : t ∈ Metric.ball (0 : ℂ) (R / 2)) : ‖dg m t‖ ≤ M m := by
    by_cases hm : active m
    · have ht' : ‖t‖ < R / 2 := by
        simpa only [Metric.mem_ball, dist_zero_right] using ht
      have hn' : n m - 1 + 1 = n m := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (hn m hm))
      have hpow : (n m : ℝ) ≤ (2 : ℝ) ^ n m := by
        exact_mod_cast (Nat.lt_two_pow_self (n := n m)).le
      have hh : (n m : ℝ) * ‖t‖ ^ (n m - 1) ≤ R ^ n m * (2 / R) := by
        calc
          _ ≤ 2 ^ n m * (R / 2) ^ (n m - 1) :=
            mul_le_mul hpow (pow_le_pow_left₀ (norm_nonneg _) ht'.le _) (by positivity) (by positivity)
          _ = R ^ n m * (2 / R) := by
            have hpowSucc (x : ℝ) : x ^ n m = x ^ (n m - 1) * x := by
              conv_lhs => rw [← hn', pow_succ]
            rw [hpowSucc 2, hpowSucc R, div_pow]
            field_simp
      simp only [dg, M, ite_eq_left hm, norm_mul, norm_pow, Complex.norm_natCast, mul_assoc]
      exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)
    · simp [dg, M, hm]
  have h0 : (0 : ℂ) ∈ Metric.ball 0 (R / 2) := Metric.mem_ball_self (by positivity)
  have hz (m) : g m 0 = 0 := by
    by_cases hm : active m
    · simp only [g, ite_eq_left hm, zero_pow (hn m hm), mul_zero]
    · exact ite_eq_right hm
  have hbase : Summable fun m => g m 0 := by simp only [hz, summable_zero]
  have hterm (m) (t : ℂ) : HasDerivAt (g m) (dg m t) t := by
    by_cases hm : active m
    · simpa only [g, dg, ite_eq_left hm] using (hasDerivAt_pow (n m) t).const_mul (w S m)
    · simpa only [g, dg, ite_eq_right hm] using hasDerivAt_const t (0 : ℂ)
  have hsum (t : ℂ) (ht : t ∈ Metric.ball 0 (R / 2)) :
      HasDerivAt (fun z => ∑' m, g m z) (∑' m, dg m t) t :=
    hasDerivAt_tsum_of_isPreconnected hM Metric.isOpen_ball
      (convex_ball (0 : ℂ) (R / 2)).isPreconnected (fun m y _ => hterm m y) hb h0 hbase ht
  have hfun : (fun t => ∑' m, g m t) =
      fun t : ℂ => coefficientRgFirstStepSourcePart w (F := {e}) (fun _ => t) S := by
    funext t
    unfold coefficientRgFirstStepSourcePart
    apply tsum_congr
    intro m
    rw [coefficientRgFirstStepSourceMonomial_singleton]
    by_cases hm : m = 0
    · have hma : ¬active m := fun h' => h'.1 hm
      simp only [g, ite_eq_right hma, ite_eq_left hm]
    · by_cases hs : m.support ⊆ {e}
      · have hma : active m := ⟨hm, hs⟩
        simp only [g, ite_eq_left hma, ite_eq_right hm, ite_eq_left hs, n]
      · have hma : ¬active m := fun h' => hs h'.2
        simp only [g, ite_eq_right hma, ite_eq_right hm, ite_eq_right hs, mul_zero]
  have hdg (m) : dg m 0 = if m = Finsupp.single e 1 then w S m else 0 := by
    by_cases hm : active m
    · by_cases h1 : n m = 1
      · have he : m = Finsupp.single e 1 := (hm_eq m hm).trans (by rw [h1])
        rw [ite_eq_left he]
        simp only [dg, ite_eq_left hm, h1, Nat.cast_one, Nat.sub_self, pow_zero, mul_one]
      · have hne : m ≠ Finsupp.single e 1 := fun he => h1 (by simp [n, he])
        have hn0 := hn m hm
        have hpos : n m - 1 ≠ 0 := by omega
        simp [dg, hm, hne, zero_pow hpos]
    · have hne : m ≠ Finsupp.single e 1 := by
        intro he
        apply hm
        simp [active, he]
      simp [dg, hm, hne]
  constructor
  · have hh := hsum 0 h0
    rw [hfun, tsum_congr hdg, tsum_ite_eq] at hh
    exact hh
  · intro t ht
    have hh := hsum t ht
    rw [hfun] at hh
    refine ⟨hh.differentiableAt, ?_⟩
    rw [hh.deriv]
    have hs := hM.of_nonneg_of_le (fun m => norm_nonneg (dg m t)) (fun m => hb m t ht)
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun m => hb m t ht) hM)

/-- The initial raw one-source coefficient includes the physical ordering
sign and Fermi phase of the multiplicity-one support coefficient
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem coefficientRgFirstStepSourceField_oneSource_of_markedNorm
    [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : NNReal) (hρ : 0 < ρ)
    (h : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    (p : Fin 2 → ℝ × ℝ) (e : CoefficientRgEdge) :
    sourceRGRawOneSource (coefficientRgFirstStepSourceField (F := {e}) w p) (fun _ => 1) =
      coefficientRgZeroJetRaw
        (coefficientRgTorusFirstStepOrderedBulkKernel (fun S => w S (Finsupp.single e 1)) p) := by
  funext n α x
  letI : DecidableEq FieldOccurrence := LinearOrder.toDecidableEq
  let labels := fun i => (α i).1
  let occ := initialEndpoint_originalTuple labels (fun i => -x i)
  let S := Finset.univ.image occ
  have hv (t : ℂ) : t • (show CoefficientRgFiniteSource {e} from fun _ => 1) =
      (fun _ => t) := by
    funext i
    simp
  by_cases hn : 2 ≤ n ∧ ∀ i, (α i).2 = JetMultiIndex.zero
  · have hS : S.Nonempty := ⟨occ ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hd := (coefficientRgFirstStepSourcePart_singleEdgeDerivative_of_markedNorm w a c ρ hρ
      h S hS e).1
    simpa only [sourceRGRawOneSource, hv, coefficientRgFirstStepSourceField, coefficientRgZeroJetRaw,
      ite_eq_left hn, coefficientRgTorusFirstStepOrderedBulkKernel,
      initialEndpoint_orderedSupport, S, occ, labels] using
      ((hd.const_mul (initialEndpoint_orderingSign occ)).mul_const
        (infraredFermiPhase p labels x)).deriv
  · simp only [sourceRGRawOneSource, coefficientRgFirstStepSourceField, coefficientRgZeroJetRaw,
      ite_eq_right hn, deriv_const]

end TiltedIsing.Impl.RG
