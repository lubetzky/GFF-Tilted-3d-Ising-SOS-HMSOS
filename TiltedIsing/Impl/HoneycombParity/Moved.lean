-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.ExternalAdaptersParity
public import TiltedIsing.Impl.Lozenge.TorusSurface

/-!
# Moved black coordinates of a torus matching (honeycomb-parity input)

Outline: compare a torus matching with the
all-type-2 matching. The black-to-white permutation moves a black coordinate `p` to
`p + honeycombOffset i`, where `i` is the orientation at `p`. Orientation `2` is the fixed
orientation; orientations `0` and `1` move `p` south, resp. east, so the skew coordinate
`s(x, y) = x - y` increases by one while the height `matchingHeight` is preserved.
-/

@[expose] public section

namespace TiltedIsing.Impl.HoneycombParity

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers

/-- The skew coordinate `s(x, y) = x - y` as a homomorphism. -/
def skew : HexCoord →+ ℤ where
  toFun p := p.1 - p.2
  map_zero' := by simp
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add]; ring

@[simp] theorem skew_apply (p : HexCoord) : skew p = p.1 - p.2 := rfl

/-- The orientation chosen at the black triangle of `p`. -/
def blackType {L : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching L) (p : HexCoord) :
    Fin 3 := M.val (blackVertex p)

/-- A lifted black coordinate is moved when its orientation is not the fixed one. -/
def IsMoved {L : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching L) (p : HexCoord) : Prop :=
  blackType M p ≠ 2

instance {L : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching L) (p : HexCoord) :
    Decidable (IsMoved M p) :=
  inferInstanceAs (Decidable (blackType M p ≠ 2))

/-- The lifted black-to-white coordinate map. -/
def liftStep {L : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching L) (p : HexCoord) :
    HexCoord :=
  p + honeycombOffset (blackType M p)

/-- Orientations are invariant under period translation. -/
theorem blackType_add {L : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching L)
    {t : HexCoord} (ht : t ∈ L) (p : HexCoord) : blackType M (p + t) = blackType M p := by
  have h := M.choice_translate t ht (blackVertex p)
  simpa [blackType, translateHex, blackVertex] using h

theorem liftStep_add {L : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching L)
    {t : HexCoord} (ht : t ∈ L) (p : HexCoord) : liftStep M (p + t) = liftStep M p + t := by
  simp only [liftStep, blackType_add M ht]
  abel

theorem skew_honeycombOffset (i : Fin 3) :
    skew (honeycombOffset i) = if i = 2 then 0 else 1 := by
  fin_cases i <;> simp [honeycombOffset]

/-- A moved coordinate goes one step south or east: its skew coordinate increases by one. -/
theorem skew_liftStep {L : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching L)
    (p : HexCoord) : skew (liftStep M p) = skew p + if blackType M p = 2 then 0 else 1 := by
  rw [liftStep, map_add, skew_honeycombOffset]

/-- The height is preserved by the lifted black-to-white coordinate map. -/
theorem matchingHeight_liftStep {L : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching L)
    (p : HexCoord) : matchingHeight M (liftStep M p) = matchingHeight M p := by
  have h0 := (M.choice_neighbor_iff (blackVertex p) 0)
  have key : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases key (blackType M p) with h | h | h
  · -- south step
    have hn := matchingHeight_north M (p + (0, -1))
    have hw : M.val (whiteVertex (p + (0, -1))) = 0 := by
      have := h0.mpr h
      simpa [lozengeNeighbor, honeycombNeighborCoord, blackVertex, whiteVertex, sub_eq_add_neg]
        using this
    have hp : p + (0, -1) + (0, 1) = p := by ext <;> simp
    rw [hp] at hn
    have hs : matchingNorthStep M (p + (0, -1)) = 0 := by
      simp [matchingNorthStep, hw]
    simp only [liftStep, h, honeycombOffset]
    simp only [Matrix.cons_val_zero]
    omega
  · -- east step
    have he := matchingHeight_east M p
    have hs : matchingEastStep M p = 0 := by
      have : blackType M p ≠ 0 := by rw [h]; decide
      simpa [matchingEastStep, blackType] using this
    simp only [liftStep, h, honeycombOffset]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    omega
  · simp [liftStep, h, honeycombOffset, Prod.mk_zero_zero]

/-- The black-to-white permutation of a torus matching is induced by `liftStep` of its lift. -/
theorem torusMatchingPerm_mk {L : AddSubgroup HexCoord}
    (hL : ∀ v, Function.Injective (quotientNeighbor L v)) (Mt : HoneycombTorusMatching L)
    (p : HexCoord) :
    torusMatchingPerm Mt (QuotientAddGroup.mk p) =
      QuotientAddGroup.mk (liftStep (Mt.lift_of_injective hL) p) := by
  rw [torusMatchingPerm_apply, Mt.orientation_spec]
  simp [quotientNeighbor, liftStep, blackType, HoneycombTorusMatching.lift_of_injective,
    blackVertex, quotientHex, QuotientAddGroup.mk_add]

/-- With injective neighbour maps, the fixed points of the permutation are exactly the
coordinates of orientation `2`. -/
theorem torusMatchingPerm_mk_eq_self_iff {L : AddSubgroup HexCoord}
    (hL : ∀ v, Function.Injective (quotientNeighbor L v)) (Mt : HoneycombTorusMatching L)
    (p : HexCoord) :
    torusMatchingPerm Mt (QuotientAddGroup.mk p) = QuotientAddGroup.mk p ↔
      ¬ IsMoved (Mt.lift_of_injective hL) p := by
  rw [torusMatchingPerm_mk hL Mt p]
  unfold IsMoved
  rw [not_not]
  constructor
  · intro h
    have h2 : quotientNeighbor L (QuotientAddGroup.mk p, true)
        (blackType (Mt.lift_of_injective hL) p) =
        quotientNeighbor L (QuotientAddGroup.mk p, true) 2 := by
      have hf : QuotientAddGroup.mk p + (QuotientAddGroup.mk
          (honeycombOffset (blackType (Mt.lift_of_injective hL) p)) : HexCoord ⧸ L) =
          QuotientAddGroup.mk p := by
        rw [← QuotientAddGroup.mk_add]
        exact h
      have h20 : honeycombOffset 2 = 0 := by simp [honeycombOffset, Prod.mk_zero_zero]
      refine Prod.ext ?_ rfl
      show QuotientAddGroup.mk p + (QuotientAddGroup.mk (honeycombOffset _) : HexCoord ⧸ L) =
        QuotientAddGroup.mk p + (QuotientAddGroup.mk (honeycombOffset 2) : HexCoord ⧸ L)
      rw [hf, h20]
      simp
    exact hL _ h2
  · intro h
    simp [liftStep, h, honeycombOffset, Prod.mk_zero_zero]

end TiltedIsing.Impl.HoneycombParity

end
