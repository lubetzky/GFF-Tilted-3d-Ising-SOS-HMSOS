-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickAdaptedLines
public import TiltedIsing.Impl.RG.CoefficientRgReferenceQuarticOccurrenceSupport
import TiltedIsing.Impl.RG.JetKernelLocalSymbols
import Mathlib.Tactic

/-! # The initial local quartic symbol under the adapted phases -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

private theorem referenceLocalQuartic_symbol_eq_value
    (p : Fin 2 → ℝ × ℝ) (c : ℂ) (α : Fin 4 → Fin 4) (q : Fin 4 → ℝ × ℝ) :
    (jetLocalQuartic p c).symbol 3 α q =
      (jetLocalQuartic p c).value 4 (fun i => (α i, JetMultiIndex.zero)) 0 := by
  have hsite : (jetLocalQuartic p c).IsOnsite :=
    JetKernel.onsite_isOnsite _ _ _ _ _ _ _ _
  rw [hsite.symbol_eq]
  rw [Finset.sum_eq_single (fun _ => JetMultiIndex.zero)]
  · simp [jetWordMultiplier, Pi.zero_def]
  · intro m _ hm
    have hz : (jetLocalQuartic p c).value 4 (fun i => (α i, m i)) (fun _ => 0) = 0 := by
      by_contra h
      obtain ⟨_, π, hπ⟩ := JetKernel.onsite_nonzero_word p 4
        (by decide) (by decide) jetQuarticWord (jetQuarticWord_balanced)
        (jetQuarticWord_momentum p) c 4 (fun i => (α i, m i)) (fun _ => 0) h
      apply hm
      funext i
      have hi := congrArg Prod.snd (congrFun hπ (π.symm i))
      simpa [jetQuarticWord] using hi
    rw [hz, zero_mul]
  · simp

/-- The actual local quartic input has both adapted symbol phases
in every ordered sector. Its repeated-label terms vanish and its
distinct-label term contains one black and one white leg of each
flavor. The flavor exchange has even exterior sign. The input
identity holds for arbitrary real momenta because the word has no
spatial derivatives (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem jetLocalQuartic_symbol_adaptedPhases
    (p : Fin 2 → ℝ × ℝ) (c : ℂ) (n : ℕ) (α : Fin (n + 1) → Fin 4)
    (u v : Fin (n + 1) → ℝ × ℝ) :
    (jetLocalQuartic p c).symbol n α v =
        (∏ i, referenceWickQuarterTurnLegPhase (α i)) * (jetLocalQuartic p c).symbol n α u ∧
      (jetLocalQuartic p c).symbol n (criticalQuarticExchange ∘ α) v =
        (∏ i, referenceWickReflectionLegPhase (α i)) * (jetLocalQuartic p c).symbol n α u := by
  by_cases hn : n = 3
  · subst n
    simp only [referenceLocalQuartic_symbol_eq_value]
    let a (i : Fin 4) : JetLeg := (α i, JetMultiIndex.zero)
    have href := jetLocalQuartic_value_flavorExchange p c 4 a 0
    change (jetLocalQuartic p c).value 4 a 0 =
        (∏ i, referenceWickQuarterTurnLegPhase (α i)) * (jetLocalQuartic p c).value 4 a 0 ∧
      (jetLocalQuartic p c).value 4 (criticalJetLegExchange ∘ a) 0 =
        (∏ i, referenceWickReflectionLegPhase (α i)) * (jetLocalQuartic p c).value 4 a 0
    rw [href]
    by_cases h : (jetLocalQuartic p c).value 4 a 0 = 0
    · simp only [h, mul_zero, and_self]
    · obtain ⟨_, π, hπ⟩ := JetKernel.onsite_nonzero_word p 4
        (by decide) (by decide) jetQuarticWord jetQuarticWord_balanced
        (jetQuarticWord_momentum p) c 4 a 0 h
      have hα (i : Fin 4) : α (π i) = i := by
        simpa [a, jetQuarticWord] using congrArg Prod.fst (congrFun hπ i)
      have hp (F : Fin 4 → ℂ) : (∏ i, F (α i)) = ∏ i, F i := by
        rw [← Equiv.prod_comp π (fun i => F (α i))]
        simp only [hα]
      rw [hp, hp]
      norm_num [Fin.prod_univ_succ, referenceWickQuarterTurnLegPhase,
        referenceWickReflectionLegPhase, jetBlackLabel, ← mul_assoc, Complex.I_mul_I]
  · have hz (a : Fin (n + 1) → Fin 4) (q : Fin (n + 1) → ℝ × ℝ) :
        (jetLocalQuartic p c).symbol n a q = 0 :=
      JetKernel.onsite_symbol_of_degree_ne _ _ _ _ _ _ _ _ n (by omega) a q
    simp only [hz, mul_zero, and_self]

end TiltedIsing.Impl.RG
