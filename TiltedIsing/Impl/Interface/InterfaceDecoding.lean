-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.DotArrow
import Mathlib.Tactic

/-!
# Local interface decoding carriers

The decoding assertions in §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`], are formalized on the
carrier of connected components of changed physical columns. A component carries the full binary
column sequence on its support. A specified finite patch consists of a finite cube set and the
finite list of group values that cover every changed column meeting that patch.
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris

/-- A physical column of the lifted interface. -/
abbrev PhysicalColumn := ℤ × ℤ

/-- Projection of a cube to its physical column. -/
def physicalColumnOfCube (c : Cube) : PhysicalColumn := (c.1, c.2.1)

/-- The source `*` adjacency between physical columns (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
def physicalColumnStarAdj (x y : PhysicalColumn) : Prop :=
  x ≠ y ∧ (x.1 - y.1).natAbs ≤ 1 ∧ (x.2 - y.2).natAbs ≤ 1

/-- Physical columns changed from the reference interface by a third-stage construction. -/
def thirdStageChangedColumns (reference construction : Cube → Bool) : Set PhysicalColumn :=
  {x | ∃ z : ℤ, construction (x.1, x.2, z) ≠ reference (x.1, x.2, z)}

/-- A link in the graph whose connected components are the third-stage defect supports. -/
def thirdStageComponentLink (D : Set PhysicalColumn) (x y : PhysicalColumn) : Prop :=
  x ∈ D ∧ y ∈ D ∧ physicalColumnStarAdj x y

/-- The quotient carrier of *-connected components of a changed-column support. -/
def thirdStageComponentSetoid (D : Set PhysicalColumn) :
    Setoid {x : PhysicalColumn // x ∈ D} where
  r x y := Relation.EqvGen (thirdStageComponentLink D) x.1 y.1
  iseqv := {
    refl := by intro x; exact Relation.EqvGen.refl x.1
    symm := by intro x y h; exact Relation.EqvGen.symm _ _ h
    trans := by intro x y z hxy hyz; exact Relation.EqvGen.trans _ _ _ hxy hyz
  }

/-- A connected third-stage defect support, as a component of changed physical columns. -/
abbrev ThirdStageComponent (D : Set PhysicalColumn) :=
  Quotient (thirdStageComponentSetoid D)

/-- Membership of a physical column in a third-stage defect component. -/
def thirdStageComponentContains (D : Set PhysicalColumn)
    (F : ThirdStageComponent D) (x : PhysicalColumn) : Prop :=
  ∃ hx : x ∈ D, Quotient.mk (thirdStageComponentSetoid D) ⟨x, hx⟩ = F

/-- A group value consists of one connected defect and its binary column sequence. The sequence
agrees with the finite-volume construction on the defect support
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
structure ThirdStageGroupValue (reference construction : Cube → Bool) where
  component : ThirdStageComponent (thirdStageChangedColumns reference construction)
  columnSequence : PhysicalColumn → ℤ → Bool
  agrees_on_support : ∀ x,
    thirdStageComponentContains (thirdStageChangedColumns reference construction) component x →
      ∀ z, columnSequence x z = construction (x.1, x.2, z)

/-- The unique connected component attached to a changed physical column. -/
noncomputable def componentAtChangedColumn (reference construction : Cube → Bool)
    (x : PhysicalColumn)
    (hx : x ∈ thirdStageChangedColumns reference construction) :
    ThirdStageComponent (thirdStageChangedColumns reference construction) :=
  Quotient.mk (thirdStageComponentSetoid _) ⟨x, hx⟩

/-- A canonical third-stage group value, obtained from the finite-volume column data. -/
noncomputable def canonicalThirdStageGroupValue (reference construction : Cube → Bool)
    (F : ThirdStageComponent (thirdStageChangedColumns reference construction)) :
    ThirdStageGroupValue reference construction :=
  { component := F
    columnSequence := fun x z => construction (x.1, x.2, z)
    agrees_on_support := by intro x hx z; rfl }

/-- Two group values containing the same physical column identify the same third-stage defect. -/
theorem interfaceDecoding_uniqueThirdStageDefect
    (reference construction : Cube → Bool) (x : PhysicalColumn)
    (F G : ThirdStageGroupValue reference construction)
    (hF : thirdStageComponentContains
      (thirdStageChangedColumns reference construction) F.component x)
    (hG : thirdStageComponentContains
      (thirdStageChangedColumns reference construction) G.component x) :
    F.component = G.component := by
  rcases hF with ⟨_, hF⟩
  rcases hG with ⟨_, hG⟩
  exact hF.symm.trans hG

/-- A specified local decoding window: the finite patch's group list covers every changed
column that meets the patch. This is the finite-list carrier used by the source's local
finite-volume agreement statement (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
structure SpecifiedInterfacePatch (reference construction : Cube → Bool) where
  cubes : Finset Cube
  groupValues : List (ThirdStageGroupValue reference construction)
  covers_changed_columns : ∀ c, c ∈ cubes → construction c ≠ reference c →
    ∃ F, F ∈ groupValues ∧
      thirdStageComponentContains (thirdStageChangedColumns reference construction)
        F.component (physicalColumnOfCube c)

/-- Decode a cube using the unique listed group containing its physical column, falling back to
the reference graph column when no listed group changes that column. -/
noncomputable def decodeSpecifiedInterfaceCube
    (reference construction : Cube → Bool)
    (groupValues : List (ThirdStageGroupValue reference construction)) (c : Cube) : Bool := by
  classical
  exact if h : ∃ F, F ∈ groupValues ∧
      thirdStageComponentContains (thirdStageChangedColumns reference construction)
        F.component (physicalColumnOfCube c) then
    (Classical.choose h).columnSequence (physicalColumnOfCube c) c.2.2
  else reference c

/-- The local decoding agrees with the finite-volume construction on every specified patch
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfaceDecoding_finiteVolumeAgreement
    (reference construction : Cube → Bool) (P : SpecifiedInterfacePatch reference construction) :
    ∀ c, c ∈ P.cubes →
      decodeSpecifiedInterfaceCube reference construction P.groupValues c = construction c := by
  classical
  intro c hc
  unfold decodeSpecifiedInterfaceCube
  split
  · rename_i h
    have hF := Classical.choose_spec h
    exact (Classical.choose h).agrees_on_support (physicalColumnOfCube c) hF.2 c.2.2
  · rename_i hnone
    have heq : construction c = reference c := by
      by_contra hdiff
      obtain ⟨F, hF, hcontains⟩ := P.covers_changed_columns c hc hdiff
      exact hnone ⟨F, hF, hcontains⟩
    exact heq.symm

end TiltedIsing.Impl.Interface

end
