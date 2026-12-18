-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointAbsoluteLift
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Reindexing the marked contraction by its complete quotient words -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

/-- The absolute lattice words of the marked contraction are indexed by
the absolute position of the marked pivot and a word recentered at that
pivot (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
@[expose] def witnessEndpoint_rootDisplacementEquiv {m : ℕ} (pin : Fin m) :
    (Σ _ : ℤ × ℤ, {z : Fin m → JetLeg × (ℤ × ℤ) // (z pin).2 = 0}) ≃
      (Fin m → JetLeg × (ℤ × ℤ)) where
  toFun v j := ((v.2.val j).1, (v.2.val j).2 + v.1)
  invFun w := ⟨(w pin).2, ⟨fun j => ((w j).1, (w j).2 - (w pin).2), sub_self _⟩⟩
  left_inv := by
    rintro ⟨t,z⟩
    have ht : (z.val pin).2 + t = t := by rw [z.property, zero_add]
    simp only [ht]
    apply congrArg (Sigma.mk t)
    apply Subtype.ext
    funext j
    exact Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv w := by
    funext j
    exact Prod.ext rfl (sub_add_cancel _ _)

/-- The total absolute mass over the quotient fibers is the absolute
mass on the full lifted lattice. This sums over the pivot displacement
exactly once, including when the output has no retained occurrences. -/
theorem witnessEndpoint_tsum_fibers_eq_rootDisplacement
    (Γ : AddSubgroup (ℤ × ℤ)) {m : ℕ} (pin : Fin m)
    (f : (Fin m → JetLeg × (ℤ × ℤ)) → ℝ)
    (hf : Summable (f ∘ witnessEndpoint_rootDisplacementEquiv pin)) :
    let proj (w : Fin m → JetLeg × (ℤ × ℤ)) :=
      fun j => ((w j).1, ((w j).2 : (ℤ × ℤ) ⧸ Γ))
    (∑' z, ∑' w : {w // proj w = z}, f w.val) =
      ∑' w, f (witnessEndpoint_rootDisplacementEquiv pin w) := by
  intro proj
  let E := Equiv.sigmaFiberEquiv proj
  have hsf : Summable (f ∘ E) :=
    E.summable_iff.mpr ((witnessEndpoint_rootDisplacementEquiv pin).summable_iff.mp hf)
  calc
    _ = ∑' v, (f ∘ E) v := hsf.tsum_sigma.symm
    _ = ∑' w, f w := E.tsum_eq f
    _ = _ := ((witnessEndpoint_rootDisplacementEquiv pin).tsum_eq f).symm

end TiltedIsing.Impl.Transfer
