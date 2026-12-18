-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Factorial.Basic
public import TiltedIsing.External.Defs.GMT17NativePlaneExternalSign
public import TiltedIsing.External.Defs.GMT17NativePlaneGroupedConnectedPfaffian
public import TiltedIsing.External.Defs.GMT17NativePlaneGroupedMonomial
public import TiltedIsing.External.Defs.GMT17NativePlaneInternalSlots
public import TiltedIsing.External.Defs.GMT17NativePlaneSlot
public import TiltedIsing.External.Defs.GMT17NativePlaneSlots
public import TiltedIsing.External.Defs.GMT17NativePlaneWickDatum
public import TiltedIsing.External.Defs.GMT17PrintedDressedLine
public import TiltedIsing.External.Defs.GMT17PrintedTreeWords

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- The terms with a nonempty fast complement in (6.58)–(6.59),
pp. 58–59, at fixed child words. The slow occurrences inherit their
input order. The shuffle sign and the partition Pfaffian account for
the signed Wick contraction. The factorial counts the ordered children.
The finite choices of outgoing degrees and slots are inside one tree value. -/
noncomputable def contractFastWords (j : ℕ) (z : ℝ) {s : ℕ}
    (M : Fin (s + 1) → (Σ d : ℕ, PlaneGroupedMonomial d)) : TreeWords := by
  classical
  let degree := fun i => (M i).1
  let field := fun b : PlaneSlot degree => (M b.1).2.field b.2
  let bound := ∑ i, (degree i + 1)
  exact (List.finRange bound).flatMap fun (d : Fin bound) =>
    let choices := (Finset.univ : Finset (Fin (2 * (d.val + 1)) ↪ PlaneSlot degree)).filter
      fun e => StrictMono fun i => (planeSlots degree).idxOf (e i)
    choices.toList.filterMap fun e =>
      let D : PlaneWickDatum (s + 1) d.val := ⟨degree, e, fun _ => (0, 0)⟩
      let fast := planeInternalSlots D
      if fast.isEmpty then none else
        some ⟨d.val, ⟨((s + 1).factorial : ℂ)⁻¹ * planeExternalSign D *
          planeGroupedConnectedPfaffian (dressedLine j z) Sigma.fst fast field *
            (∏ i, (M i).2.weight), field ∘ D.external⟩⟩

end TiltedIsing.Impl.Reference.GMT17Printed
