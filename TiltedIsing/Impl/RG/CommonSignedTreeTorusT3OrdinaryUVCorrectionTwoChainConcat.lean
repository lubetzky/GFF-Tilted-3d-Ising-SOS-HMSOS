-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTwoChainOwners
import Mathlib.Tactic

/-! # Concatenate the original labels in the native child order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

private theorem whiteTwoCompensatorFlatten_concat : ∀ (j : Fin 3) (f : Bool),
    List.ofFn (id : Fin 8 → Fin 8) =
      ((Finset.univ : Finset (Fin 3)).sort (· ≤ ·)).flatMap (fun i =>
        List.ofFn (fun t : Fin (whiteTwoCompensatorDegree j f i + 2) =>
          whiteTwoCompensatorFlatten j f ⟨i,t⟩)) := by
  intro j f
  rw [Fin.sort_univ]
  fin_cases j <;> cases f <;> decide

/-- Reading the original slot labels in order of the native words gives
the ordered labelling of the placed two-link chain. -/
theorem physicalT3_whiteTwoCompensator_concat_of_words {N : ℕ}
    (a : GaussianOccurrenceFamily (Fin 3) N) (e : Fin N ≃ Fin 8)
    (k : WhiteTwoCompensatorOrder)
    (hlen : ∀ i, (a.words i).length = whiteTwoCompensatorDegree k.1 k.2.1 i + 2)
    (hword : ∀ i j, e ((a.words i).get j) =
      whiteTwoCompensatorOrderedSlots k ⟨i, Fin.cast (hlen i) j⟩) :
    List.ofFn (e ∘ gaussianOccurrencePermutation _ a.partition) =
      List.ofFn (whiteTwoCompensatorOrder k) := by
  let f (i : Fin 3) (j : Fin (whiteTwoCompensatorDegree k.1 k.2.1 i + 2)) :=
    whiteTwoCompensatorOrderedSlots k ⟨i,j⟩
  have hc (i : Fin 3) : (a.words i).map e = List.ofFn (f i) := by
    have hf : (e ∘ (a.words i).get) = f i ∘ Fin.cast (hlen i) :=
      funext (hword i)
    rw [← List.ofFn_get (a.words i), List.map_ofFn, hf]
    exact (List.ofFn_congr (hlen i).symm (f i)).symm
  rw [← List.map_ofFn, gaussianOccurrencePermutation_ofFn]
  change List.map e (((Finset.univ : Finset (Fin 3)).sort (· ≤ ·)).flatMap a.words) = _
  rw [List.map_flatMap, show (fun i => (a.words i).map e) = (fun i => List.ofFn (f i))
      from funext hc]
  have H := congrArg (List.map (whiteTwoCompensatorOrder k))
    (whiteTwoCompensatorFlatten_concat k.1 k.2.1)
  simpa only [List.map_ofFn, List.map_flatMap, Function.comp_def, f,
    whiteTwoCompensatorOrderedSlots, Equiv.trans_apply, id_eq] using H.symm

end TiltedIsing.Impl.RG.Packet3
