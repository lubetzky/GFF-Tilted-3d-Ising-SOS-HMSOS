-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredEvaluator

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteAssembly
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Repeated
import Mathlib.Tactic

/-! # The common finite window without sine displacement -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

open Classical in
/-- A regular row has exactly the original finite Wick covariance and
the original masked coefficients of all allocated subwords. -/
theorem item5_centeredRow_regular {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (U : Fin (r + 1) → Raw)
    (z : Fin (q + q) → JetLeg × Pt) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    let pos := jetKernelOneStepOccurrences z l x
    item5CenteredRow a h mask g (fun i => ⟨U i, none⟩) pos =
      (∏ i, sourceRGRawMaskedInput a mask U i (fun k => (pos ((a.words i).get k)).1)
        (fun k => (pos ((a.words i).get k)).2)) *
        renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g z) h.1.val h.2.val := by
  intro pos
  have haxis (j : Fin (q + q + n)) :
      wickSineAxis (fun i => (item5CenteredChild a mask ⟨U i, none⟩ i pos).1) j = none := by
    unfold wickSineAxis
    rfl
  have hC : (fun b d : Fin q =>
      sineWickCovariance g
        (wickSineAxis (fun i => (item5CenteredChild a mask ⟨U i, none⟩ i pos).1)
          (Fin.castAdd n (Fin.castAdd q b)))
        (wickSineAxis (fun i => (item5CenteredChild a mask ⟨U i, none⟩ i pos).1)
          (Fin.castAdd n (Fin.natAdd q d)))
        (pos (Fin.castAdd n (Fin.castAdd q b))) (pos (Fin.castAdd n (Fin.natAdd q d)))) =
        jetKernelOneStepCovariance g z := by
    funext b d
    simp only [haxis]
    simp only [pos, jetKernelOneStepOccurrences, Fin.append_left, jetKernelOneStepCovariance]
    simp [sineWickCovariance, sineWickWeight, sineWickSite]
  have hV (i : Fin (r + 1)) :
      (item5CenteredChild a mask ⟨U i, none⟩ i pos).2 =
        sourceRGRawMaskedInput a mask U i (fun k => (pos ((a.words i).get k)).1)
          (fun k => (pos ((a.words i).get k)).2) := rfl
  unfold item5CenteredRow item5CenteredCovariance
  dsimp only
  simp_rw [hV]
  rw [hC]

/-- The entire finite regular channel sum agrees with the literal
finite-source contraction, including the repeated-slot Taylor factor.
This permits the empty and repeated words to use the same evaluator. -/
theorem item5_centeredContraction_regular {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (Z : Finset (Fin (q + q) → JetLeg × Pt)) (e : SourceWord)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (U : SourceWord → Fin (r + 1) → Raw)
    (l : Fin n → JetLeg) (x : Fin n → Pt) :
    jetKernelOneStepAlternating
      (item5CenteredContraction a mask Z e g (fun _ => {.regular})
        (fun w i _ => ⟨U w i, none⟩)) l x =
      item5FiniteSourceContraction a Z e g
        (fun w => sourceRGRawMaskedInput a mask (U w)) l x := by
  classical
  have hsingle :
      (Finset.univ : Finset (Fin (r + 1))).pi (fun i => ({Item5InputComponent.regular} : Finset Item5InputComponent)) =
        {fun _ _ => Item5InputComponent.regular} := by
    ext c
    simp only [Finset.mem_pi, Finset.mem_singleton]
    constructor
    · intro h
      funext i hi
      exact h i hi
    · rintro rfl i hi
      rfl
  rw [item5_finiteSourceContraction_eq_sum_rows a heven]
  simp only [item5FiniteSourceRow, jetKernelOneStepAlternating, item5CenteredContraction,
    hsingle, Finset.sum_singleton, item5_centeredRow_regular, item5_channel_none_eq_bbf]
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
    (t := (Finset.univ : Finset (Fin e.length → Fin (r + 1))))]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
    (t := (Finset.univ : Finset (ChannelIx a)))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin e.length → Fin (r + 1))))
    (t := (Finset.univ : Finset (ChannelIx a)))]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro owner _
  apply Finset.sum_congr rfl
  intro π _
  apply Finset.sum_congr rfl
  intro z _
  ac_rfl

end TiltedIsing.Impl.RG.Packet3
