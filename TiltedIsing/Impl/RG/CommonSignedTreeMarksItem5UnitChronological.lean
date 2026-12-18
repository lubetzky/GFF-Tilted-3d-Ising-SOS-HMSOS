-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressObservation
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryAddressMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitSourceLaw

/-! # Original chronological addresses for the factored matrix entry -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- The unit itself is fixed across an endpoint switch. A positive-word
initial marked row therefore vanishes on every selected cutoff. -/
theorem withUnitSource_addressRemainderChange_zero_mass (P Q : Item5PrimitivePrefix D)
    (k : ℕ) (e f : CoefficientRgEdge) (v w : Fin 2) (es : SourceWord) (n : ℕ)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (F : Item5Cutoff)
    (weight : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) :
    ((P.withUnitSource k e v w).addressRemainderChange (Q.withUnitSource k e v w)
      0 ⟨f :: es, n, l, x⟩).cutoffMass F weight = 0 := by
  have hread : (⟨f :: es, n, l, x⟩ : Item5RemainderSlot).read
      ⟨(Q.withUnitSource k e v w).ordinary, (Q.withUnitSource k e v w).initial⟩ =
      (⟨f :: es, n, l, x⟩ : Item5RemainderSlot).read
      ⟨(P.withUnitSource k e v w).ordinary, (P.withUnitSource k e v w).initial⟩ := by
    exact congrFun (congrFun (congrFun (congrFun
      (Q.withUnitSource_initial_eq P k e v w) (f, es)) n) l) x
  simp only [addressRemainderChange, hread, sub_self, Item5AddressFamily.cutoffMass,
    Item5AddressFamily.withEndpointLinks, Item5AddressFamily.single, enorm_zero, zero_mul,
    Finset.sum_const_zero]

end Item5PrimitivePrefix

namespace Item5Observation

variable {D : KernelChart}

/-- The unit read uses the bilinear address family of the two unit-inserted
prefixes. This equality preserves the supported cutoff, the ordinary
endpoint tags and the paths selected on the original observation. -/
theorem addressChronological_unit_eq_bilinear
    (P Q : Item5PrimitivePrefix D) (j k : ℕ) (e : CoefficientRgEdge)
    (v w v' w' : Fin 2) :
    addressChronological P Q j (.unit k e v w v' w') =
      addressChronological (P.withUnitSource k e v w) (Q.withUnitSource k e v w) j
        (.bilinear e v' w') := by
  unfold addressChronological
  apply congrArg (Item5AddressFamily.bind (fun _ => Finset.univ :
    Item5Cutoff → Finset (Option (Fin (j + 1)))))
  funext i
  cases i <;> simp only [address, Item5PrimitivePrefix.withUnitSource_replaceBefore]

end Item5Observation

end TiltedIsing.Impl.RG.Packet3
