-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceJointCarrier
public import TiltedIsing.Impl.Transfer.InterfaceDecoderClauses
public import TiltedIsing.Impl.Interface.InterfaceReferenceCube
public import TiltedIsing.Impl.Lozenge.TorusSurface
public import Mathlib.Logic.Equiv.Nat

/-! # The decoder of the joint-limit carrier

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the proof of Theorem 6.3 [`thm:interface-gff-complete`]) and Lemma 6.15 [`lem:physical-reconstruction`]
("almost surely the data in every finite physical window are determined by a finite diagonal patch and a finite list of finite plane defects").  This
file defines the decoding map `interfaceDecode : InterfaceJointLimitConfiguration ->
InterfacePhysicalHistory` explicitly from the surface data (finite sets of group records, relative to
the site) and the base data (orientations of the reference lozenges).  Every ingredient is a finite
read of the configuration, so that local determination is a deterministic statement
(`InterfaceDecoderLocal.lean`).

* The height `interfaceDecHeight b` of the reference at a diagonal site is the integral of the height
  cochain of the orientation field `b` (east step `-1` iff the orientation is `0`; north step `-1`
  iff the orientation at the west neighbour is `1`); it is `matchingHeight M` for `b` the black
  orientation field of a plane matching `M` (`interfaceDecHeight_blackOrientationField`).
* The decoded reference is `c |-> [c_3 < height (diagProj c)]`, i.e. the plane matching surface
  translated by `(1,1,1)`, the Palm normalisation (`physicalPalmReferenceHeight`); its reference cube
  over a site `s` is the cube of the diagonal fibre at parameter `height s - 1`
  (`referenceCube_interfaceDecRef`).
* The two lower stages are read at the diagonal site `diagProj c` of the cube `c`: the cube `c` is
  flipped at stage 1 (resp. 2) iff its offset from the reference cube is listed in the first-stage
  (resp. second-stage) changes of one of the group records at that site.
* The third stage is read at the anchor of the column `v` of `c`: the diagonal site `v - (k,k)` of
  the horizontal face over `v`, `k` the least witness of `b (v - (k,k)) = 2` and
  `height (v - (k,k)) = k` in the order `0, -1, 1, -2, ...`; the column of `I` over `v` is the
  binary sequence of the transition data listed there, and the column of `S` if none is listed.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical

noncomputable section

/-! ## The height of the reference read from the base orientations -/

/-- The east step of the height cochain read from the orientation field `b`. -/
def interfaceDecEast (b : ℤ × ℤ → InterfaceJointLimitBase) (p : ℤ × ℤ) : ℤ :=
  if b p = 0 then -1 else 0

/-- The north step of the height cochain read from the orientation field `b`. -/
def interfaceDecNorth (b : ℤ × ℤ → InterfaceJointLimitBase) (p : ℤ × ℤ) : ℤ :=
  if b (p - (1, 0)) = 1 then -1 else 0

/-- The height of the reference at a diagonal site, normalised by `0` at the origin: first along the
vertical axis, then along the horizontal line (the definition of `matchingHeight`). -/
def interfaceDecHeight (b : ℤ × ℤ → InterfaceJointLimitBase) (p : ℤ × ℤ) : ℤ :=
  integerIntegral (fun y => interfaceDecNorth b (0, y)) p.2 +
    integerIntegral (fun x => interfaceDecEast b (x, p.2)) p.1

/-- The decoded reference history: the plane matching surface translated by `(1,1,1)`. -/
def interfaceDecRef (b : ℤ × ℤ → InterfaceJointLimitBase) : Cube → Bool :=
  fun c => decide (c.2.2 < interfaceDecHeight b (diagProj c))

/-- The decoded reference cube over the site `s`: the highest occupied cube of the diagonal fibre. -/
def interfaceDecRefCube (b : ℤ × ℤ → InterfaceJointLimitBase) (s : ℤ × ℤ) : Cube :=
  diagonalFibrePoint s (interfaceDecHeight b s - 1)

/-! ## The records and the lower stages -/

/-- The records at a site (none for the exceptional value). -/
def interfaceDecGroups (σ : ℤ × ℤ → InterfaceJointLimitSurface) (s : ℤ × ℤ) :
    Finset InterfaceJointLimitGroup :=
  (σ s).getD ∅

/-- The cube `c` is changed at stage 1: its offset from the reference cube over its own diagonal
site is listed in the first-stage changes of a record at that site. -/
def InterfaceDecFirst (x : InterfaceJointLimitConfiguration) (c : Cube) : Prop :=
  ∃ g ∈ interfaceDecGroups x.1 (diagProj c),
    c - interfaceDecRefCube x.2 (diagProj c) ∈ g.firstStageChanges

/-- The cube `c` is changed at stage 2. -/
def InterfaceDecSecond (x : InterfaceJointLimitConfiguration) (c : Cube) : Prop :=
  ∃ g ∈ interfaceDecGroups x.1 (diagProj c),
    c - interfaceDecRefCube x.2 (diagProj c) ∈ g.secondStageChanges

/-- The decoded middle field `H`. -/
def interfaceDecMiddle (x : InterfaceJointLimitConfiguration) : Cube → Bool :=
  fun c => xor (interfaceDecRef x.2 c) (decide (InterfaceDecFirst x c))

/-- The decoded sorting field `S`. -/
def interfaceDecSorting (x : InterfaceJointLimitConfiguration) : Cube → Bool :=
  fun c => xor (interfaceDecMiddle x c) (decide (InterfaceDecSecond x c))

/-! ## The anchor and the third stage -/

/-- `k` witnesses a horizontal face over the column `v`: the orientation at the site `v - (k,k)` is
`2` and the height of the reference there is `k`. -/
def InterfaceDecAnchorWitness (b : ℤ × ℤ → InterfaceJointLimitBase) (v : ℤ × ℤ) (k : ℤ) : Prop :=
  b (v - (k, k)) = 2 ∧ interfaceDecHeight b (v - (k, k)) = k

/-- The anchor parameter: the witness of least index in the order `0, -1, 1, -2, 1, ...` (the value
`0` when there is none). -/
def interfaceDecAnchorParam (b : ℤ × ℤ → InterfaceJointLimitBase) (v : ℤ × ℤ) : ℤ :=
  if h : ∃ n : ℕ, InterfaceDecAnchorWitness b v (Equiv.intEquivNat.symm n) then
    Equiv.intEquivNat.symm (Nat.find h)
  else 0

/-- The anchor site of the column `v`. -/
def interfaceDecAnchorSite (b : ℤ × ℤ → InterfaceJointLimitBase) (v : ℤ × ℤ) : ℤ × ℤ :=
  v - (interfaceDecAnchorParam b v, interfaceDecAnchorParam b v)

/-- The column of the third-stage datum over the column `v`, if the record at the anchor lists it:
the entry offset `v - (column of the reference cube over the anchor)`. -/
def interfaceDecThirdEntry (x : InterfaceJointLimitConfiguration) (v : ℤ × ℤ) :
    Option InterfaceColumnTransitionData :=
  if h : ∃ g ∈ interfaceDecGroups x.1 (interfaceDecAnchorSite x.2 v), ∃ d : InterfaceColumnTransitionData,
      (v - ((interfaceDecRefCube x.2 (interfaceDecAnchorSite x.2 v)).1,
        (interfaceDecRefCube x.2 (interfaceDecAnchorSite x.2 v)).2.1), d) ∈ g.thirdStageColumns then
    some (Classical.choose (Classical.choose_spec h).2)
  else none

/-- The decoded interface `I`. -/
def interfaceDecInterface (x : InterfaceJointLimitConfiguration) : Cube → Bool :=
  fun c =>
    match interfaceDecThirdEntry x (c.1, c.2.1) with
    | some d => d.value (c.2.2 - (interfaceDecRefCube x.2 (interfaceDecAnchorSite x.2 (c.1, c.2.1))).2.2)
    | none => interfaceDecSorting x c

/-- **The decoding map** of the joint-limit carrier. -/
def interfaceDecode (x : InterfaceJointLimitConfiguration) : InterfacePhysicalHistory :=
  ⟨interfaceDecInterface x, interfaceDecSorting x, interfaceDecMiddle x, interfaceDecRef x.2⟩

/-! ## Elementary properties of the reference read -/

/-- The occupied parameters of the decoded reference over `s` are the integers below the height. -/
theorem referenceOccupiedParams_interfaceDecRef (b : ℤ × ℤ → InterfaceJointLimitBase) (s : ℤ × ℤ) :
    referenceOccupiedParams (interfaceDecRef b) s = {k | k < interfaceDecHeight b s} := by
  ext k
  have h := diagProj_diagonalFibrePoint s k
  have h3 : (diagonalFibrePoint s k).2.2 = k := rfl
  show decide ((diagonalFibrePoint s k).2.2 <
    interfaceDecHeight b (diagProj (diagonalFibrePoint s k))) = true ↔ _
  rw [h, h3]
  simp

/-- The reference cube of the decoded reference is the explicit cube
`interfaceDecRefCube`. -/
theorem referenceCube_interfaceDecRef (b : ℤ × ℤ → InterfaceJointLimitBase) (s : ℤ × ℤ) :
    referenceCube (interfaceDecRef b) s = interfaceDecRefCube b s := by
  unfold referenceCube referenceCubeParam interfaceDecRefCube
  rw [referenceOccupiedParams_interfaceDecRef]
  have : IsGreatest {k : ℤ | k < interfaceDecHeight b s} (interfaceDecHeight b s - 1) :=
    ⟨by simp, fun k hk => by simp only [Set.mem_setOf_eq] at hk; omega⟩
  rw [this.csSup_eq]

/-- The decoded reference over the diagonal site of its own reference cube is on the cube. -/
theorem diagProj_interfaceDecRefCube (b : ℤ × ℤ → InterfaceJointLimitBase) (s : ℤ × ℤ) :
    diagProj (interfaceDecRefCube b s) = s :=
  diagProj_diagonalFibrePoint _ _

/-- **The height read from the black orientation field is the matching height.** -/
theorem interfaceDecHeight_blackOrientationField {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) (p : ℤ × ℤ) :
    interfaceDecHeight (fun x => M.val (blackVertex x)) p = matchingHeight M p := by
  have hN : ∀ q : HexCoord, M.val (whiteVertex q) = 1 ↔ M.val (blackVertex (q - (1, 0))) = 1 := by
    intro q
    have h := M.choice_neighbor_iff (blackVertex (q - (1, 0))) 1
    have e : q - (1, 0) + (1, 0) = q := by ext <;> simp
    simpa [lozengeNeighbor, honeycombNeighborCoord, blackVertex, whiteVertex, e] using h
  unfold interfaceDecHeight matchingHeight
  have e1 : (fun y => interfaceDecNorth (fun x => M.val (blackVertex x)) (0, y)) =
      fun y => matchingNorthStep M (0, y) := by
    funext y
    simp only [interfaceDecNorth, matchingNorthStep, hN]
  have e2 : (fun x => interfaceDecEast (fun x => M.val (blackVertex x)) (x, p.2)) =
      fun x => matchingEastStep M (x, p.2) := by
    funext x
    simp only [interfaceDecEast, matchingEastStep]
  rw [e1, e2]

/-- **The decoded reference of a matching is its translated surface**:
`interfaceDecRef (black orientations of M) c = matchingSurface M (c + (1,1,1))`. -/
theorem interfaceDecRef_blackOrientationField {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) (c : Cube) :
    interfaceDecRef (fun x => M.val (blackVertex x)) c = matchingSurface M (c + (1, 1, 1)) := by
  have hp : diagProj (c + (1, 1, 1)) = diagProj c := by
    simp [diagProj]
  simp only [interfaceDecRef, matchingSurface, hp, interfaceDecHeight_blackOrientationField]
  apply Bool.decide_congr
  simp only [Prod.snd_add]
  omega

/-! ## Statement

Source: the proof of Theorem 6.3 [`thm:interface-gff-complete`], §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`].  Lean: `interfaceDecode` (a definition, not a source
result) and the elementary properties `referenceCube_interfaceDecRef`,
`interfaceDecHeight_blackOrientationField`, `interfaceDecRef_blackOrientationField`: for a plane matching
`M`, the decoded reference of its black orientation field is `c |-> matchingSurface M (c + (1,1,1))`,
the field whose column heights are `physicalPalmReferenceHeight M`.  No premises, no constants. -/

end

end TiltedIsing.Impl.Transfer

end
