-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowReferenceWickValence
public import TiltedIsing.Impl.RG.CriticalFlowPhysicalLocalKernelReality
public import TiltedIsing.Impl.RG.JetKernelOneStepContraction
import TiltedIsing.Impl.RG.JetKernelLocalSupport
import Mathlib.Tactic

/-! # The occurrence support and weight of a pure local reference vertex -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- Nonzero actual local-quartic factors use each of the four field
labels once at each vertex. The joint owner-label assignment is
therefore bijective. This supplies the multiplicity condition used in
the signed Wick phase calculation (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem GaussianOccurrenceFamily.referenceQuartic_labels_bijective_of_nonzero
    [JetSamplingKernel] {r N : ℕ} (A : GaussianOccurrenceFamily (Fin r) N)
    (p : Fin 2 → ℝ × ℝ) (c : Fin r → ℂ) (a : Fin N → JetLeg) (x : Fin N → ℤ × ℤ)
    (h : ∀ v, (jetLocalQuartic p (c v)).value (A.words v).length
      (fun i => a ((A.words v).get i)) (fun i => x ((A.words v).get i)) ≠ 0) :
    Function.Bijective (fun i => (A.owner i, (a i).1)) := by
  have hlabels (v : Fin r) :
      Function.Bijective (fun i : Fin (A.words v).length => (a ((A.words v).get i)).1) := by
    obtain ⟨hlen, π, hπ⟩ := JetKernel.onsite_nonzero_word p 4 _ _ _ _ _ (c v)
      (A.words v).length _ _ (h v)
    let E : Fin 4 ≃ Fin (A.words v).length := π.trans (finCongr hlen.symm)
    have hE (i : Fin 4) : (a ((A.words v).get (E i))).1 = i :=
      congrArg (fun f : Fin 4 → JetLeg => (f i).1) hπ
    refine ⟨fun i j hij => ?_, fun i => ⟨E i, hE i⟩⟩
    obtain ⟨b, rfl⟩ := E.surjective i
    obtain ⟨d, rfl⟩ := E.surjective j
    exact congrArg E ((hE b).symm.trans (hij.trans (hE d)))
  constructor
  · intro i j hij
    have hv : A.owner i = A.owner j := congrArg Prod.fst hij
    have hi : i ∈ A.words (A.owner i) := (firstTreeOccurrence_mem_word_iff A _ _).mpr rfl
    have hj : j ∈ A.words (A.owner i) := (firstTreeOccurrence_mem_word_iff A _ _).mpr hv.symm
    obtain ⟨b, hb⟩ := List.mem_iff_get.mp hi
    obtain ⟨d, hd⟩ := List.mem_iff_get.mp hj
    have he : b = d := (hlabels (A.owner i)).1 (by
      change (a ((A.words (A.owner i)).get b)).1 = (a ((A.words (A.owner i)).get d)).1
      rw [hb, hd]
      exact congrArg Prod.snd hij)
    rw [← hb, ← hd, he]
  · rintro ⟨v, l⟩
    obtain ⟨i, hi⟩ := (hlabels v).2 l
    exact ⟨(A.words v).get i, Prod.ext (A.support v _ (List.get_mem _ _)) hi⟩

/-- Exchanging the two flavors in an exact local-quartic coefficient
interchanges two pairs. Its exterior sign is even, and the complex
coupling is retained (§5.4.2 [`sec:critical-flow`], after Remark 5.24 [`rem:cutoff-ward`]; the proof of
Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem jetLocalQuartic_value_flavorExchange
    (p : Fin 2 → ℝ × ℝ) (c : ℂ) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    (jetLocalQuartic p c).value n (criticalJetLegExchange ∘ a) x =
      (jetLocalQuartic p c).value n a x := by
  by_cases hn : n = 4
  · subst n
    have he : criticalJetLegExchange.symm ∘ jetQuarticWord =
        jetQuarticWord ∘ criticalQuarticExchange := by
      funext i
      fin_cases i <;> rfl
    have hd : jetWordDelta jetQuarticWord (criticalJetLegExchange ∘ a) =
        jetWordDelta (jetQuarticWord ∘ criticalQuarticExchange) a := by
      rw [← he]
      unfold jetWordDelta
      congr 1
      ext i j
      have h : criticalJetLegExchange (a i) = jetQuarticWord j ↔
          a i = criticalJetLegExchange.symm (jetQuarticWord j) := criticalJetLegExchange.eq_symm_apply.symm
      simp only [Function.comp_apply, h]
    let M : Matrix (Fin 4) (Fin 4) ℂ := fun i j => if a i = jetQuarticWord j then 1 else 0
    have hm : jetWordDelta (jetQuarticWord ∘ criticalQuarticExchange) a =
        jetWordDelta jetQuarticWord a := by
      change (M.submatrix id criticalQuarticExchange).det = M.det
      rw [Matrix.det_permute' criticalQuarticExchange, criticalQuarticExchange_sign]
      simp
    simp only [jetLocalQuartic, JetKernel.onsite_value, hd, hm]
  · simp [jetLocalQuartic, JetKernel.onsite, hn]

end TiltedIsing.Impl.RG
