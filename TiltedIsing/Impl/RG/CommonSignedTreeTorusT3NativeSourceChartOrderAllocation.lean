-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartAbsoluteInput
import Mathlib.Tactic

/-! # Ordered allocations in the finite sourced shell comparison -/

public section

open Classical
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Expand a mixed input on its common word index and cancel the all-bulk
allocation at each connected order. The remaining vertices retain their
original order and the common logarithmic factorial. -/
theorem finiteVolumeBBFOrderPolynomial_add_sub_bulk
    {X I : Type*} [Fintype I] {m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (word : I → List X) (bulk sourced : I → ℂ)
    (black : X → Bool) (b w : X → Fin m) (v : X → GeneratorSpace d) (r : ℕ) :
    let term (a : Fin (r + 1) → Bool) :=
      ∑ p : Fin (r + 1) → I,
        ((r + 1).factorial : ℂ)⁻¹ •
          let words := word ∘ p
          let family := firstTreeInputWordFamily words
          let label := firstTreeInputSlotLabel words
          (∏ i, if a i then sourced (p i) else bulk (p i)) •
            finiteVolumeBBFWordPolynomial C family (black ∘ label) (b ∘ label)
              (w ∘ label) (v ∘ label)
    finiteVolumeBBFOrderPolynomial C word (bulk + sourced) black b w v r -
        finiteVolumeBBFOrderPolynomial C word bulk black b w v r =
      ∑ a ∈ Finset.univ.erase (fun _ => false), term a := by
  intro term
  let coeff (p : Fin (r + 1) → I) (i : Fin (r + 1)) (z : Bool) :=
    if z then sourced (p i) else bulk (p i)
  have hprod (p : Fin (r + 1) → I) :
      (∏ i, (bulk + sourced) (p i)) = ∑ a : Fin (r + 1) → Bool, ∏ i, coeff p i (a i) := by
    rw [← Fintype.prod_sum (coeff p)]
    apply Finset.prod_congr rfl
    intro i _
    simp [coeff, add_comm]
  have hmixed : finiteVolumeBBFOrderPolynomial C word (bulk + sourced) black b w v r =
      ∑ a, term a := by
    unfold finiteVolumeBBFOrderPolynomial
    simp only [hprod, Finset.sum_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
  have hbulk : finiteVolumeBBFOrderPolynomial C word bulk black b w v r =
      term (fun _ => false) := by
    simp only [finiteVolumeBBFOrderPolynomial, term, Bool.false_eq_true, ite_false]
  rw [hmixed, hbulk]
  exact (eq_sub_of_add_eq (Finset.sum_erase_add _ _ (Finset.mem_univ (fun _ => false)))).symm

end TiltedIsing.Impl.RG
