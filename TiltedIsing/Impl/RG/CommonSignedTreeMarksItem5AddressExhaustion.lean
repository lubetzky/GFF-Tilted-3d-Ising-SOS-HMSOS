-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5NestedField

/-! # Nested common cutoffs on the signed chronological families -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Item5AddressFamily

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- The unchanged recursion selects its whole earlier families through both fixed trims. -/
theorem nested_addressRemainder (B : Item5PrimitivePrefix D) (j : ℕ)
    (s : Item5RemainderSlot) : (B.addressRemainder j s).Nested := by
  induction j generalizing s with
  | zero =>
    unfold addressRemainder
    by_cases h : s.word = []
    · simp only [h, ite_true]
      exact ((nested_single _).withEndpointLinks _).atOrdinaryEndpoint _
    · simp only [h, ite_false]
      exact (nested_single _).withEndpointLinks _
  | succ j ih =>
    rw [addressRemainder]
    refine nested_bind _ _ (fun _ _ h => s.probeWindow_subset h j) ?_
    intro i
    exact (B.nested_addressField j (s.canonicalProbe D j i).slot ih).scale _

/-- The marked recursion enlarges its ordinary and sourced windows together
and keeps each unchanged sibling at its original occurrence. -/
theorem nested_addressRemainderChange (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (s : Item5RemainderSlot) : (X.addressRemainderChange Y j s).Nested := by
  induction j generalizing s with
  | zero => exact (nested_single _).withEndpointLinks _
  | succ j ih =>
    rw [addressRemainderChange]
    refine nested_bind _ _ (fun _ _ h => s.probeWindow_subset h j) ?_
    intro i
    exact (X.nested_addressFieldChange Y j (s.canonicalProbe D j i).slot
      (X.nested_addressRemainder j) (Y.nested_addressRemainder j) ih).scale _

end Item5PrimitivePrefix

namespace Item5Observation

variable {D : KernelChart}

theorem nested_addressBilinear (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (e : CoefficientRgEdge) (v w : Fin 2) : (addressBilinear X Y j e v w).Nested := by
  refine nested_bind _ _ (fun _ _ h => Item5BilinearMark.window_subset h D j e) ?_
  rintro ⟨_, _, i | i⟩
  · exact (i.2.nested_addressChildren (D := D) _ _ _ _ _ _ _ _ _
      (X.nested_addressRemainder j) (Y.nested_addressRemainder j)
      (X.nested_addressRemainderChange Y j)).scale _
  · exact (i.2.nested_addressChildren (D := D) _ _ _ _ _ _
      (X.nested_addressRemainder j)).scale _

theorem nested_address (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (o : Item5Observation) : (address X Y j o).Nested := by
  cases o with
  | scalar e =>
    exact nested_bind _ _ (fun _ _ h => Item5VacuumRootAddress.window_subset (h.1 j) D j _) fun i =>
      i.2.nested_addressChildren (D := D) _ _ _ _ _ _ _ _ _
        (X.nested_addressRemainder j) (Y.nested_addressRemainder j)
        (X.nested_addressRemainderChange Y j)
  | remainder e n a x =>
    rcases e with ⟨e, es⟩
    exact X.nested_addressRemainderChange Y (j + 1) ⟨e :: es, n, a, x⟩
  | bilinear e v w => exact nested_addressBilinear X Y j e v w
  | unit k e v w v' w' =>
    exact nested_addressBilinear (X.withUnitSource k e v w) (Y.withUnitSource k e v w) j e v' w'

/-- Every common-cutoff enlargement preserves the same chronological
coefficients, through all visited shells. -/
theorem nested_addressChronological (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (o : Item5Observation) : (addressChronological X Y j o).Nested := by
  refine nested_bind _ _ (fun _ _ _ => Finset.Subset.rfl) ?_
  intro i
  cases i <;> exact nested_address _ _ j o

end Item5Observation

end TiltedIsing.Impl.RG.Packet3
