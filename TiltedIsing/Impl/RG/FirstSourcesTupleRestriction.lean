-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesFiniteSubseries
import Mathlib.Tactic

/-! # Restricting the full repeated-input sum to its active finite family

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. The change of carrier keeps all repeated tuples. An
input is removed only when its original window coefficient is zero.
-/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG

/-- Summing over a subfamily loses no term when every nonzero tuple has
all its inputs in that subfamily. No convergence premise is needed for
this change of carrier; convergence is established separately. -/
theorem firstSourceTupleEmbedding_tsum {I P B : Type*}
    [AddCommMonoid B] [TopologicalSpace B] [T2Space B]
    (e : I ↪ P) (f : FirstTreeInputTupleIndex P → B)
    (hs : ∀ i, f i ≠ 0 → ∀ v, i.2 v ∈ Set.range e) :
    (∑' i : FirstTreeInputTupleIndex I, f (firstSourceTupleEmbedding e i)) = ∑' i, f i := by
  apply (firstSourceTupleEmbedding e).injective.tsum_eq
  rintro ⟨r,p⟩ hp
  have hh : ∀ v, ∃ i, e i = p v := hs ⟨r,p⟩ hp
  choose q hq using hh
  refine ⟨⟨r,q⟩,?_⟩
  change (⟨r,e ∘ q⟩ : FirstTreeInputTupleIndex P) = ⟨r,p⟩
  congr 1
  funext v
  exact hq v

end TiltedIsing.Impl.RG
