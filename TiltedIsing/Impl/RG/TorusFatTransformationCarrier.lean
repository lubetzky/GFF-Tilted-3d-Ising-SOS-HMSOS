-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DefsAdmissible
public import TiltedIsing.External.Defs.QuotientHexVertex

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-! # Finite patch carrier on an RG honeycomb torus

The quotient carrier is `RGTorusShape` with vertex set
`QuotientHexVertex (rgPeriodLattice T.basis)`.  A selected support is a
finite, balanced list of black and white quotient vertices.  Patch labels
are shared by the two colors, and `none` denotes the identity block on
unused vertices, as in the planar construction in the proof of Proposition 5.5 [`prop:fat_pattern`].
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Classical
open TiltedIsing.Impl.Lozenge

/-- A finite balanced support of black and white vertices on the actual
quotient honeycomb torus.  The index pairing on unused vertices gives the
identity complement block of the proof of Proposition 5.5 [`prop:fat_pattern`]. -/
structure RGTorusPatchSupport (T : RGTorusShape) (n t : ℕ) where
  black : Fin n → RGTorusBlackVertex T
  white : Fin n → {v : QuotientHexVertex (rgPeriodLattice T.basis) // v.2 = false}
  black_injective : Function.Injective black
  white_injective : Function.Injective white
  patch : Fin n → Option (Fin t)

/-- The finite index type of edge orbits in an RG torus pattern. -/
abbrev RGTorusPatternEdgeIndex {T : RGTorusShape} (P : RGTorusPattern T) :=
  {e : RGTorusEdgeOrbit T // e ∈ P.1}

/-- A canonical enumeration of the edge orbits of a quotient pattern. -/
noncomputable def rgTorusPatternIndexEquiv {T : RGTorusShape}
    (P : RGTorusPattern T) :
    RGTorusPatternEdgeIndex P ≃ Fin (Fintype.card (RGTorusPatternEdgeIndex P)) :=
  Fintype.equivFin _

/-- The black vertex of the edge orbit at an enumerated pattern index. -/
noncomputable def rgTorusPatternBlackAt {T : RGTorusShape} (P : RGTorusPattern T)
    (i : Fin (Fintype.card (RGTorusPatternEdgeIndex P))) : RGTorusBlackVertex T :=
  ((rgTorusPatternIndexEquiv P).symm i).1.1

/-- The white endpoint of the edge orbit at an enumerated pattern index. -/
noncomputable def rgTorusPatternWhiteAt {T : RGTorusShape} (P : RGTorusPattern T)
    (i : Fin (Fintype.card (RGTorusPatternEdgeIndex P))) :
    {v : QuotientHexVertex (rgPeriodLattice T.basis) // v.2 = false} := by
  let e := (rgTorusPatternIndexEquiv P).symm i
  exact ⟨rgTorusEdgeWhiteEndpoint e.1, by
    change (quotientNeighbor (rgPeriodLattice T.basis) e.1.1.1 e.1.2).2 = false
    have hc : e.1.1.1.2 = true := e.1.1.property
    simp [quotientNeighbor, hc]⟩

/-- A patch labeling on a torus pattern induces the actual balanced finite
quotient support used by the exterior transformation.  Matching disjointness
proves injectivity of both color enumerations, including parallel edge
orbits on short quotients. -/
@[expose] noncomputable def rgTorusPatternPatchSupport {T : RGTorusShape}
    (P : RGTorusPattern T) (t : ℕ)
    (patch : Fin (Fintype.card (RGTorusPatternEdgeIndex P)) → Option (Fin t)) :
    RGTorusPatchSupport T (Fintype.card (RGTorusPatternEdgeIndex P)) t where
  black := rgTorusPatternBlackAt P
  white := rgTorusPatternWhiteAt P
  black_injective := by
    intro i j h
    let e := (rgTorusPatternIndexEquiv P).symm i
    let f := (rgTorusPatternIndexEquiv P).symm j
    have hblack : e.1.1 = f.1.1 := by
      apply Subtype.ext
      exact congrArg Subtype.val h
    have hblackval : e.1.1.1 = f.1.1.1 := congrArg Subtype.val hblack
    by_cases heq : e.1 = f.1
    · apply (Equiv.injective (rgTorusPatternIndexEquiv P).symm)
      exact Subtype.ext heq
    · have hdisj := P.2.2.1 e.1 e.2 f.1 f.2 heq
      have hmem₁ : e.1.1.1 ∈ rgTorusEdgeOrbitSupport e.1 := by
        simp [rgTorusEdgeOrbitSupport]
      have hmem₂ : e.1.1.1 ∈ rgTorusEdgeOrbitSupport f.1 := by
        simp [rgTorusEdgeOrbitSupport, hblackval]
      exact ((Finset.disjoint_left.mp hdisj) hmem₁ hmem₂).elim
  white_injective := by
    intro i j h
    let e := (rgTorusPatternIndexEquiv P).symm i
    let f := (rgTorusPatternIndexEquiv P).symm j
    have hwhite : rgTorusEdgeWhiteEndpoint e.1 = rgTorusEdgeWhiteEndpoint f.1 :=
      congrArg Subtype.val h
    by_cases heq : e.1 = f.1
    · apply (Equiv.injective (rgTorusPatternIndexEquiv P).symm)
      exact Subtype.ext heq
    · have hdisj := P.2.2.1 e.1 e.2 f.1 f.2 heq
      have hmem₁ : rgTorusEdgeWhiteEndpoint e.1 ∈ rgTorusEdgeOrbitSupport e.1 := by
        simp [rgTorusEdgeOrbitSupport]
      have hmem₂ : rgTorusEdgeWhiteEndpoint e.1 ∈ rgTorusEdgeOrbitSupport f.1 := by
        simp [rgTorusEdgeOrbitSupport, hwhite]
      exact ((Finset.disjoint_left.mp hdisj) hmem₁ hmem₂).elim
  patch := patch

/-- The local torus Kasteleyn coefficient between an indexed black and
white quotient vertex.  A unitary twist is incorporated in this coefficient;
the algebra below imposes no restriction on its phase. -/
def RGTorusPatchKernel (T : RGTorusShape) :=
  RGTorusBlackVertex T →
    {v : QuotientHexVertex (rgPeriodLattice T.basis) // v.2 = false} → ℂ

/-- The finite torus version of `K_I`: each selected patch receives the
actual local kernel, and the unused vertices form an identity block.
The quotient indices retain vertices even when their lifts wind around the
torus (the proof of Proposition 5.5 [`prop:fat_pattern`], with `rgPeriodLattice T.basis`). -/
@[expose] noncomputable def rgTorusPatchMatrix {T : RGTorusShape} {n t : ℕ}
    (S : RGTorusPatchSupport T n t) (K : RGTorusPatchKernel T) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if S.patch i = none then (if i = j then 1 else 0)
    else if S.patch j = S.patch i then K (S.black i) (S.white j) else 0

/-- Vertices carrying distinct patch labels do not interact in the torus
patch matrix, the quotient analogue of `selectedPatchMatrix_off_block`. -/
theorem rgTorusPatchMatrix_off_block {T : RGTorusShape} {n t : ℕ}
    (S : RGTorusPatchSupport T n t) (K : RGTorusPatchKernel T)
    (i j : Fin n) (hij : S.patch i ≠ S.patch j) :
    rgTorusPatchMatrix S K i j = 0 := by
  have hne : i ≠ j := fun h => hij (congrArg S.patch h)
  simp [rgTorusPatchMatrix, Ne.symm hij, hne]

/-- The selected index set in one patch has equally many black and white
vertices: both are indexed by exactly the same `patch` fiber. -/
theorem rgTorusPatchSupport_patch_balanced {T : RGTorusShape} {n t : ℕ}
    (S : RGTorusPatchSupport T n t) (p : Fin t) :
    Fintype.card {i : Fin n // S.patch i = some p} =
      Fintype.card {j : Fin n // S.patch j = some p} := rfl

end TiltedIsing.Impl.RG

end

/-!
## Statement — `rgTorusPatternPatchSupport`

Lean definition, verbatim:

```lean
noncomputable def rgTorusPatternPatchSupport {T : RGTorusShape}
    (P : RGTorusPattern T) (t : ℕ)
    (patch : Fin (Fintype.card (RGTorusPatternEdgeIndex P)) → Option (Fin t)) :
    RGTorusPatchSupport T (Fintype.card (RGTorusPatternEdgeIndex P)) t
```

* Quotient period lattice: `T : RGTorusShape`, with all vertices in the carrier quotient by `rgPeriodLattice T.basis`.
* Torus pattern and its edge orbits: `P : RGTorusPattern T`; the index type is `RGTorusPatternEdgeIndex P`.
* Black and white endpoints: the constructor enumerates each edge orbit's actual quotient endpoints; matching disjointness proves both enumerations injective, retaining parallel edge-orbit labels.
* Selected-patch assignment: `patch` labels each pattern edge index by a selected patch or the identity complement.
* This supplies a quotient support carrier for `sec:first-integration#fat-transformation`, the proof of Proposition 5.5 [`prop:fat_pattern`]; it does not construct a fatness-based labeling.

## Statement — `rgTorusPatchMatrix_off_block`

Lean statement, verbatim:

```lean
theorem rgTorusPatchMatrix_off_block {T : RGTorusShape} {n t : ℕ}
    (S : RGTorusPatchSupport T n t) (K : RGTorusPatchKernel T)
    (i j : Fin n) (hij : S.patch i ≠ S.patch j) :
    rgTorusPatchMatrix S K i j = 0
```

* Torus support and local kernel: `S` and `K`.
* Distinct selected-patch labels: `hij`.
* Conclusion: no matrix entry couples distinct patch blocks.

## Statement — `rgTorusPatchSupport_patch_balanced`

Lean statement, verbatim:

```lean
theorem rgTorusPatchSupport_patch_balanced {T : RGTorusShape} {n t : ℕ}
    (S : RGTorusPatchSupport T n t) (p : Fin t) :
    Fintype.card {i : Fin n // S.patch i = some p} =
      Fintype.card {j : Fin n // S.patch j = some p}
```

* Torus support: `S`.
* Selected patch: `p`.
* Equal black and white patch cardinalities: both sides count the same shared index fiber, matching the proof of Proposition 5.5 [`prop:fat_pattern`].
-/
