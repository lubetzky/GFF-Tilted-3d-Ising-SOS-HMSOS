-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialDerivative
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourceMoments
import TiltedIsing.Impl.RG.CoefficientRgSourceUltravioletTreeLength
import Mathlib.Tactic

/-! # Spatial domination on the initial one-edge source disc -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge
open scoped ENNReal

/-- At any point of the initial half-radius disc the physical support
derivatives have a common spatial moment bound. Every active monomial
uses the same marked geometric support, independent of its multiplicity.
The majorant is uniform over edges and the point of differentiation
(Theorem 5.13 [`thm:bulk-first-step`]; the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem coefficientRgFirstStepSourcePart_singleEdgeDiscMoment_of_markedNorm
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a b c : {x : ℝ // 0 < x}) (ρ : NNReal) (hρ : 0 < ρ)
    (h : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    (r : ℕ) {η : ℝ} (hη : 0 < η) (hmargin : b.val + η ≤ a.val)
    (e : CoefficientRgEdge) :
    let m₁ : FirstBulkSourceMultiIndex := Finsupp.single e 1
    ∃ M : Finset FieldOccurrence → ℝ,
      (∀ S, 0 ≤ M S) ∧
      (∀ S, S.Nonempty → ∀ t ∈ Metric.ball (0 : ℂ) ((ρ : ℝ) / 2),
        ‖deriv (fun z : ℂ =>
          coefficientRgFirstStepSourcePart w (F := {e}) (fun _ => z) S) t‖ ≤ M S) ∧
      (∑' S : Finset FieldOccurrence, ENNReal.ofReal
        (M S * c.val ^ S.card *
          (anchoredTreeLength (firstBulkSourceMarkedSupport S m₁) ^ r *
            Real.exp (b.val * anchoredTreeLength (firstBulkSourceMarkedSupport S m₁))))) ≤
        ENNReal.ofReal ((2 / (ρ : ℝ)) * ((r.factorial : ℝ) / η ^ r)) *
          firstBulkSourceMarkedNorm w a c ρ := by
  intro m₁
  let active (m : FirstBulkSourceMultiIndex) := m ≠ 0 ∧ m.support ⊆ {e}
  let f (S : Finset FieldOccurrence) (m : FirstBulkSourceMultiIndex) :=
    if active m then ‖w S m‖ * (ρ : ℝ) ^ m e * (2 / (ρ : ℝ)) else 0
  let M (S : Finset FieldOccurrence) := if S.Nonempty then ∑' m, f S m else 0
  have hρ' : 0 < (ρ : ℝ) := hρ
  have hf₀ (S m) : 0 ≤ f S m := by
    unfold f
    split_ifs <;> positivity
  have hsingle (m) (hm : active m) : m = Finsupp.single e (m e) := by
    exact Finsupp.support_subset_singleton.mp hm.2
  have hdegree (m) (hm : active m) :
      m.toMultiset.toList.length = m e := by
    conv_lhs => rw [hsingle m hm]
    simp [Finsupp.toMultiset_single]
  have hgeom (S m) (hm : active m) :
      firstBulkSourceMarkedSupport S m = firstBulkSourceMarkedSupport S m₁ := by
    have hme : m e ≠ 0 := by
      intro hz
      exact hm.1 ((hsingle m hm).trans (by simp [hz]))
    have hsupport : m.support = m₁.support := by
      rw [hsingle m hm, Finsupp.support_single e hme]
      simp [m₁]
    simp only [firstBulkSourceMarkedSupport, hsupport]
  have hroot (S) : firstTreePlanarOccurrence (blackVertex e.1) ∈
      firstBulkSourceMarkedSupport S m₁ :=
    (mem_firstBulkSourceMarkedSupport _ _ _).mpr
      (Or.inr ⟨e, by simp [m₁], by simp [firstBulkSourceEdgeOccurrences]⟩)
  refine ⟨M, ?_, ?_, ?_⟩
  · intro S
    unfold M
    split_ifs with hS
    · exact tsum_nonneg (hf₀ S)
    · exact le_rfl
  · intro S hS t ht
    simpa only [M, ite_eq_left hS, f, active] using
      ((coefficientRgFirstStepSourcePart_singleEdgeDerivative_of_markedNorm w a c ρ hρ h S hS e).2
        t ht).2
  let W (S : Finset FieldOccurrence) :=
    c.val ^ S.card * (anchoredTreeLength (firstBulkSourceMarkedSupport S m₁) ^ r *
      Real.exp (b.val * anchoredTreeLength (firstBulkSourceMarkedSupport S m₁)))
  have hW (S) : 0 ≤ W S := by
    have ht := (Real.sqrt_nonneg _).trans
      (sqrt_sourceOccurrenceSeparation_le_anchoredTreeLength (hroot S) (hroot S))
    exact mul_nonneg (pow_nonneg c.property.le _) (mul_nonneg
      (pow_nonneg ht _) (Real.exp_pos _).le)
  have hsum (S) (hS : S.Nonempty) : Summable (f S) := by
    have hh := (coefficientRgFirstStepSourcePart_summable_of_markedNorm w a c ρ h S hS {e})
    apply (hh.mul_right (2 / (ρ : ℝ))).congr
    intro m
    by_cases hm : active m
    · simp only [f, ite_eq_left hm, hm.1, hm.2, not_true_eq_false, or_self, ite_false,
        hdegree m hm]
    · have hbad : m = 0 ∨ ¬m.support ⊆ {e} := by tauto
      simp only [f, ite_eq_right hm, ite_eq_left hbad, zero_mul]
  let x := firstTreePlanarOccurrence (blackVertex e.1)
  calc
    _ = ∑' S, ENNReal.ofReal (M S * W S) := by simp only [W, mul_assoc]
    _ ≤ ENNReal.ofReal (2 / (ρ : ℝ)) * initialEndpoint_sourceMomentNorm w b c ρ r := by
      unfold initialEndpoint_sourceMomentNorm
      refine le_trans ?_ (mul_le_mul' le_rfl (le_iSup _ x))
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro S
      by_cases hS : S.Nonempty
      · rw [show M S * W S = ∑' m, f S m * W S by
              simp only [M, ite_eq_left hS, tsum_mul_right]]
        rw [ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg (hf₀ S m) (hW S))
          ((hsum S hS).mul_right _), ← ENNReal.tsum_mul_left]
        apply ENNReal.tsum_le_tsum
        intro m
        by_cases hm : active m
        · have hxm : x ∈ firstBulkSourceMarkedSupport S m := (hgeom S m hm).symm ▸ hroot S
          have hdm : firstBulkSourceDegree m = m e := by
            rw [← hdegree m hm, Multiset.length_toList, Finsupp.card_toMultiset]
            rfl
          rw [ite_eq_left hxm, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / (ρ : ℝ)),
            hdm, hgeom S m hm]
          apply ENNReal.ofReal_le_ofReal
          simp only [f, ite_eq_left hm, W]
          exact (by ring : _ = _).le
        · simp only [f, ite_eq_right hm, zero_mul, ENNReal.ofReal_zero, zero_le]
      · simp only [M, ite_eq_right hS, zero_mul, ENNReal.ofReal_zero, zero_le]
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / (ρ : ℝ)), mul_assoc]
      exact mul_le_mul' le_rfl (initialEndpoint_sourceMomentNorm_le w a b c ρ r η hη hmargin)

end TiltedIsing.Impl.RG
