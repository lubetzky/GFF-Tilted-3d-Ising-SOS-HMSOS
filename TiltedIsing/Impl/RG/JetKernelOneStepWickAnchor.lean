-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepWickUnpin
import Mathlib.Tactic

/-!
# Choice of the summable occurrence in Wick slicing

A connected matching can pay the sliced vertex's freely summed anchor
by an external low field or by a line to another vertex. The low-form
class can therefore be tested using whichever occurrence supplies
summability.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

/-- When an arbitrary occurrence is summable, alternation transports
equality of the full low forms from the first-summable presentation. -/
theorem JetKernel.LowEquivalent.lowForm_eq_of_summable_occurrence
    {p : Fin 2 → ℝ × ℝ} {K L : JetKernel p} {R : ℝ}
    (h : K.LowEquivalent R L) (n : ℕ) (φ : JetLowFamily R (n + 2))
    (j : Fin (n + 2)) (hj : ∀ l, Summable (fun x => ‖φ.jetValue j l x‖)) :
    K.lowForm n φ = L.lowForm n φ := by
  let σ := Equiv.swap (0 : Fin (n + 2)) j
  let ψ : JetLowFamily R (n + 2) := fun i => φ (σ i)
  have hψ : ψ.SummableFirst := by
    intro l
    change Summable (fun x => ‖φ.jetValue (σ 0) l x‖)
    simpa [σ] using hj l
  have hh := h n ψ hψ
  change K.lowForm n (fun i => φ (σ i)) = L.lowForm n (fun i => φ (σ i)) at hh
  rw [K.lowForm_permute, L.lowForm_permute] at hh
  exact mul_left_cancel₀ (by exact_mod_cast (Equiv.Perm.sign σ).ne_zero) hh

/-- Pinned complete tuples at two occurrences differ by a common
translation. The permutation and the field labels remain fixed. -/
@[expose] def jetWickRepinEquiv {I L : Type*} (i j : I) :
    {v : I → L × (ℤ × ℤ) // (v i).2 = 0} ≃
      {v : I → L × (ℤ × ℤ) // (v j).2 = 0} where
  toFun v := ⟨fun k => ((v.val k).1, (v.val k).2 - (v.val j).2), sub_self _⟩
  invFun v := ⟨fun k => ((v.val k).1, (v.val k).2 - (v.val i).2), sub_self _⟩
  left_inv v := by
    apply Subtype.ext
    funext k
    apply Prod.ext
    · rfl
    · change (v.val k).2 - (v.val j).2 - ((v.val i).2 - (v.val j).2) = (v.val k).2
      rw [v.property]
      abel
  right_inv v := by
    apply Subtype.ext
    funext k
    apply Prod.ext
    · rfl
    · change (v.val k).2 - (v.val i).2 - ((v.val j).2 - (v.val i).2) = (v.val k).2
      rw [v.property]
      abel

/-- A translation-invariant absolute integrand has the same pinned
summability at every occurrence. -/
theorem jetWick_pinned_summable_of_pinned {I L : Type*}
    (i j : I) (M : (I → L × (ℤ × ℤ)) → ℝ)
    (hM : ∀ v t, M (fun k => ((v k).1, (v k).2 + t)) = M v)
    (hi : Summable (fun v : {v : I → L × (ℤ × ℤ) // (v i).2 = 0} => M v.val)) :
    Summable (fun v : {v : I → L × (ℤ × ℤ) // (v j).2 = 0} => M v.val) := by
  apply (hi.comp_injective (jetWickRepinEquiv (L := L) i j).symm.injective).congr
  intro v
  change M (fun k => ((v.val k).1, (v.val k).2 - (v.val i).2)) = M v.val
  simpa only [sub_eq_add_neg] using hM v.val (-(v.val i).2)

end TiltedIsing.Impl.RG
