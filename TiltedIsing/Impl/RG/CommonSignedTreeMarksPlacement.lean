-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksEndpointCoefficient
import TiltedIsing.Impl.RG.FirstTreesOccurrencePartition
import TiltedIsing.Impl.RG.JetKernelAntisymmetrize

/-! # Complete labelled placements of the correction -/

public section

namespace TiltedIsing.Impl.RG.P188

open Packet3
open scoped ENNReal NNReal

/-- Remember the complete jet label and reflect the field position
into the physical coordinates of the source support. -/
@[expose] def correctionSite (z : JetLeg × Pt) : FieldOccurrence × JetLeg :=
  ((initialEndpoint_originalColor z.1.1, -z.2), z.1)

theorem correctionSite_injective : Function.Injective correctionSite := by
  intro z w h
  exact Prod.ext (congrArg Prod.snd h)
    (neg_injective (congrArg (fun v => v.1.2) h))

/-- A nonzero positive-word input has at least two distinct original field
occurrences, even before its Fermi and jet labels are restored. -/
theorem positiveInput_placement_of_ne_zero
    [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : Pos) (R : ℝ≥0) (hR : 0 < R) (hW : firstBulkSourceMarkedNorm w a c R < ⊤)
    (p : Fin 2 → ℝ × ℝ) (e : PosWord) (n : ℕ) (y : Fin n → JetLeg × Pt)
    (h : firstStepOrderedSourceEndpoint w p e n (fun j => (y j).1) (fun j => (y j).2) ≠ 0) :
    2 ≤ n ∧ Function.Injective (Prod.fst ∘ correctionSite ∘ y) := by
  rw [firstStepOrderedSourceEndpoint_eq_monomialShare_of_markedNorm w a c R hR hW] at h
  have hn : 2 ≤ n := by
    by_contra hh
    simp [hh] at h
  refine ⟨hn, ?_⟩
  by_contra hy
  have hz : initialEndpoint_orderingSign
      (initialEndpoint_originalTuple (fun i => (y i).1.1) (fun i => -(y i).2)) = 0 := by
    simpa only [initialEndpoint_orderedSupport, mul_one] using
      initialEndpoint_orderedSupport_repeated (fun _ => 1)
        (initialEndpoint_originalTuple (fun i => (y i).1.1) (fun i => -(y i).2)) hy
  simp [hz] at h

local instance placementFieldOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Every nonzero physical correction child has a nonempty field word and
an injective placement on the full labels. -/
theorem input_placement_of_ne_zero
    {F : Weak51.Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x,y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (a c : Pos) (R : ℝ≥0)
    (hR : 0 < R) (hW : firstBulkSourceMarkedNorm T.bulk a c R < ⊤)
    (e : SourceWord) (n : ℕ) (z : Fin n → JetLeg × Pt)
    (h : input T e n (fun j => (z j).1) (fun j => (z j).2) ≠ 0) :
    2 ≤ n ∧ Function.Injective z := by
  cases e with
  | nil =>
    change T.outerInput.value n (fun j => (z j).1) (fun j => (z j).2) ≠ 0 at h
    have hn : 2 ≤ n := by
      by_contra hh
      exact h (T.outerInput.support n _ (fun hv => hh hv.1) _)
    refine ⟨hn, fun i j hij => ?_⟩
    by_contra hne
    exact h (T.outerInput.value_eq_zero_of_repeated n _ _ i j hne
      (congrArg Prod.fst hij) (congrArg Prod.snd hij))
  | cons e es =>
    have hpos := positiveInput_placement_of_ne_zero T.bulk a c R hR hW
      T.outer.shell.p (e, es) n z h
    exact ⟨hpos.1, fun i j hij => hpos.2 (congrArg (Prod.fst ∘ correctionSite) hij)⟩

/-- The combination of owner and complete label distinguishes the
selected fields in a nonzero product of children. -/
theorem correctionSite_injective_on_owners
    {r N : ℕ} (f : GaussianOccurrenceFamily (Fin r) N) (z : Fin N → JetLeg × Pt)
    (h : ∀ v, Function.Injective (z ∘ (f.words v).get)) :
    Function.Injective (fun i => (f.owner i, correctionSite (z i))) := by
  intro i j hij
  have ho := congrArg Prod.fst hij
  have hz := correctionSite_injective (congrArg Prod.snd hij)
  obtain ⟨k, hk⟩ := List.mem_iff_get.mp ((firstTreeOccurrence_mem_word_iff f i (f.owner i)).mpr rfl)
  obtain ⟨l, hl⟩ := List.mem_iff_get.mp ((firstTreeOccurrence_mem_word_iff f j (f.owner i)).mpr ho.symm)
  have hkl : k = l := h (f.owner i) (by simp only [Function.comp_apply, hk, hl, hz])
  exact hk.symm.trans (hkl ▸ hl)

end TiltedIsing.Impl.RG.P188
