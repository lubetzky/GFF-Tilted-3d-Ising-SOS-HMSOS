-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneDatumLattice
import Mathlib.Tactic

/-! # The lattice routed sum vanishes at unmatched retained colours

Step (b4-datum). If the plane colour of one retained slot of `(A, pick)` is not the
plane colour of the corresponding retained jet label `α a`, then the lattice routed sum of the
exchanged relabelled family, with the colour-restricted plane leaves and the retained labels
`α ∘ κt`, vanishes: the leaf of the owner of that slot vanishes on the labels of its slots. This
is the colour-robust companion of `planeRows_readout_eq_latticeRoutedT`. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

section Vanishing

variable {r q t : ℕ} {f : Fin (r + 1) → ℕ}

theorem latticeRoutedSumT_exchRelabel_eq_zero_of_unmatched
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (ht0 : 0 < t)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (hwords : ∀ v, A.words v =
      List.ofFn (fun x : Fin (f v) => slotEnum q t (pick.symm ⟨v, x⟩)))
    (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t))
    (d : Fin (r + 1) → ℕ) (hf : ∀ v, f v = d v + 2)
    (hd : ∀ v, ((exchangedFamily (relabelledFamily A κb κw κt)).words v).length = d v + 2)
    (α : Fin t → Fin 4) (u : Fin t → ℝ × ℝ)
    (U : ∀ v, VectorMeasure ((Fin (f v) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (dirs : ∀ v, Fin (f v) → List (Fin 2)) (col : ∀ v, Fin (f v) → Bool × Bool)
    (hretc : ¬ ∀ a, col (pick (.inr (.inr a))).1 (pick (.inr (.inr a))).2 =
      planeColourOfLabel D (α a)) :
    latticeRoutedSumT D z j ht0 (exchangedFamily (relabelledFamily A κb κw κt))
      (α ∘ κt) (u ∘ κt) d hd
      (fun v β ℓ => planeColourLeaf D (col v) (U v) (dirs v)
        (fun x => β (Fin.cast (hf v) x)) (fun x => ℓ (Fin.cast (hf v) x)))
      (fun _ _ => True) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  rw [latticeRoutedSumT_succ]
  push Not at hretc
  obtain ⟨a₀, ha₀⟩ := hretc
  have hwordsB := relabelledFamily_words A pick hwords κb κw κt
  have hwordsE := exchanged_words (relabelledFamily A κb κw κt) (relabelPick pick κb κw κt) hwordsB
  refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun w _ => ?_
  set b := κt.symm a₀ with hb
  have hpick : (exchangedPick (relabelPick pick κb κw κt)) (.inr (.inr b)) =
      pick (.inr (.inr a₀)) := by
    rw [exchangedPick_inr_inr, relabelPick_inr_inr, hb, Equiv.apply_symm_apply]
  refine nativeWickRoutedIntegral_eq_zero D z j (exchangedFamily (relabelledFamily A κb κw κt))
    σ w (α ∘ κt) (u ∘ κt) d hd _ (pick (.inr (.inr a₀))).1 fun ℓ => ?_
  unfold planeColourLeaf
  rw [if_neg]
  intro h
  apply ha₀
  have h1 := h (pick (.inr (.inr a₀))).2
  beta_reduce at h1
  rw [slotLabels_eq (exchangedFamily (relabelledFamily A κb κw κt))
    (exchangedPick (relabelPick pick κb κw κt)) hwordsE d hf hd σ w (α ∘ κt)
    (pick (.inr (.inr a₀))).1 (pick (.inr (.inr a₀))).2] at h1
  have h2 : (exchangedPick (relabelPick pick κb κw κt)).symm
      ⟨(pick (.inr (.inr a₀))).1, (pick (.inr (.inr a₀))).2⟩ = .inr (.inr b) := by
    rw [Equiv.symm_apply_eq, hpick]
  rw [h2] at h1
  simp only [routedSlotLabels, slotEnum_inr_inr, Fin.append_right, Function.comp_apply, hb,
    Equiv.apply_symm_apply] at h1
  exact h1.symm

end Vanishing

end TiltedIsing.Impl.Reference.Packet7R1
