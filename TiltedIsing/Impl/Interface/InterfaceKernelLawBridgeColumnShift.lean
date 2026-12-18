-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceJointEncoderData

/-! # Relative transition data under a height shift

The joint encoder records vertical transitions relative to the reference cube
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).  A common shift of the column and
reference height leaves this record unchanged.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

/-- Translating both the column and the reference height preserves its relative
transition record, including the infinite-transition case. -/
theorem interfaceColumnTransitionDataOf_shift (f : ℤ → Bool) (h t : ℤ) :
    interfaceColumnTransitionDataOf (fun k => f (k - t)) (h + t) =
      interfaceColumnTransitionDataOf f h := by
  have htail : (∀ᶠ k in Filter.atBot, f (k - t) = true) ↔
      (∀ᶠ k in Filter.atBot, f k = true) := by
    simp only [Filter.eventually_atBot] 
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨b - t, ?_⟩
      intro k hk
      have := hb (k + t) (by omega)
      simpa using this
    · rintro ⟨b, hb⟩
      refine ⟨b + t, ?_⟩
      intro k hk
      exact hb (k - t) (by omega)
  let S : Set ℤ := {k | f (k + 1) ≠ f k}
  let T : Set ℤ := {k | f (k + 1 - t) ≠ f (k - t)}
  have hT : T = (fun k : ℤ => k - t) ⁻¹' S := by
    ext k
    simp only [T, S, Set.mem_ofPred_eq, Set.mem_preimage]
    rw [show k + 1 - t = k - t + 1 by omega]
  have hfinite : T.Finite ↔ S.Finite := by
    constructor
    · intro ht
      have himage := ht.image (fun k : ℤ => k - t)
      have heq : (fun k : ℤ => k - t) '' T = S := by
        ext k
        simp only [Set.mem_image, T, S, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨x, hx, rfl⟩
          simpa only [show x - t + 1 = x + 1 - t by omega] using hx
        · intro hk
          refine ⟨k + t, ?_, by omega⟩
          simpa only [show k + t + 1 - t = k + 1 by omega,
            show k + t - t = k by omega] using hk
      exact heq ▸ himage
    · intro hs
      rw [hT]
      exact hs.preimage (fun _ _ _ _ he => by omega)
  unfold interfaceColumnTransitionDataOf
  have heq : (if ht : T.Finite then ht.toFinset.image (fun k => k - (h + t)) else ∅) =
      (if hs : S.Finite then hs.toFinset.image (fun k => k - h) else ∅) := by
    by_cases hs : S.Finite
    · have ht := hfinite.mpr hs
      simp only [ht, hs, dite_true]
      ext k
      simp only [Finset.mem_image, Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨x, hx, hxk⟩
        refine ⟨x - t, ?_, by omega⟩
        simpa only [T, S, Set.mem_ofPred_eq, show x - t + 1 = x + 1 - t by omega] using hx
      · rintro ⟨x, hx, hxk⟩
        refine ⟨x + t, ?_, by omega⟩
        simpa only [T, S, Set.mem_ofPred_eq, show x + t + 1 - t = x + 1 by omega,
          show x + t - t = x by omega] using hx
    · have ht : ¬ T.Finite := fun ht => hs (hfinite.mp ht)
      simp only [ht, hs, dite_false]
  simp only [htail]
  congr 1

end
end TiltedIsing.Impl.Interface
