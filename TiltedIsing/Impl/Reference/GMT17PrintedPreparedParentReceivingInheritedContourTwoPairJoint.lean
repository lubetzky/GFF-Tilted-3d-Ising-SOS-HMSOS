-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairTopSupport
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairTopSupport
import Mathlib.Tactic

/-! # The joint internal sum of two raw contour contractions -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- Insert the receiving fast block, permute its whole intermediate word,
and insert the top fast block in front. The receiving permutation acts
only on the finally retained block. -/
@[expose] def printedPreparedNestedOccurrences {A B C : ℕ}
    (π : Equiv.Perm (Fin (B + C))) (σ : Equiv.Perm (Fin C))
    (v : Fin C → JetLeg × Position)
    (x : (Fin A → JetLeg × Position) × (Fin B → JetLeg × Position)) :
    Fin (A + (B + C)) → JetLeg × Position :=
  Fin.append x.1 ((Fin.append x.2 (v ∘ σ)) ∘ π)

/-- The two fast blocks can be read back at disjoint occurrences of the
original word, with the intermediate permutation inverted on the
receiving block. -/
private theorem printedPreparedNestedOccurrences_injective {A B C : ℕ}
    (π : Equiv.Perm (Fin (B + C))) (σ : Equiv.Perm (Fin C))
    (v : Fin C → JetLeg × Position) :
    Function.Injective (printedPreparedNestedOccurrences (A := A) π σ v) := by
  intro x y h
  apply Prod.ext
  · funext j
    simpa only [printedPreparedNestedOccurrences, Fin.append_left] using
      congrFun h (Fin.castAdd (B + C) j)
  · funext j
    simpa only [printedPreparedNestedOccurrences, Fin.append_right, Function.comp_apply,
      Equiv.apply_symm_apply, Fin.append_left] using
      congrFun h (Fin.natAdd A (π.symm (Fin.castAdd C j)))

/-- With a fixed retained tuple, all summands containing a nonzero bare
coefficient lie in a finite set of joint fast positions. This permits
interchanging the two internal sums with arbitrary additional factors,
including the two masks and signed determinants. -/
theorem printedPreparedBareNested_summable {A B C : ℕ}
    (a : ℝ) (e : BareEndpoint) (hn : A + (B + C) = 2 * (e.degree + 1))
    (π : Equiv.Perm (Fin (B + C))) (σ : Equiv.Perm (Fin C))
    (j₀ : Fin C) (v : Fin C → JetLeg × Position)
    (f : (Fin A → JetLeg × Position) × (Fin B → JetLeg × Position) → ℂ) :
    let V := printedPreparedNestedOccurrences π σ v
    Summable (fun x => (printedPreparedBareTerm a e).value (A + (B + C))
      (fun j => (V x j).1) (fun j => (V x j).2) * f x) := by
  classical
  intro V
  let n := A + (B + C)
  let K := printedPreparedBareTerm a e
  let i := Fin.natAdd A (π.symm (Fin.natAdd B (σ.symm j₀)))
  have hpin (x : (Fin A → JetLeg × Position) × (Fin B → JetLeg × Position)) :
      (V x i).2 = (v j₀).2 := by
    simp only [V, i, printedPreparedNestedOccurrences, Fin.append_right, Function.comp_apply,
      Equiv.apply_symm_apply]
  have hK :
      {u : Fin n → JetLeg × Position |
        (u i).2 = (v j₀).2 ∧ K.value n (fun j => (u j).1) (fun j => (u j).2) ≠ 0}.Finite :=
    printedPreparedBareTerm_finite_fixedSlot_at a e n hn i (v j₀).2
  have hV : Function.Injective V :=
    printedPreparedNestedOccurrences_injective π σ v
  let F (x : (Fin A → JetLeg × Position) × (Fin B → JetLeg × Position)) :=
    K.value n (fun j => (V x j).1) (fun j => (V x j).2) * f x
  have hF : (Function.support F).Finite := by
    refine (hK.preimage hV.injOn).subset ?_
    intro x hx
    exact ⟨hpin x, (mul_ne_zero_iff.mp hx).1⟩
  exact summable_of_ne_finset_zero (s := hF.toFinset) (fun x hx => by
    by_contra hf
    exact hx (hF.mem_toFinset.mpr hf))

end TiltedIsing.Impl.Reference.GMT17Printed
