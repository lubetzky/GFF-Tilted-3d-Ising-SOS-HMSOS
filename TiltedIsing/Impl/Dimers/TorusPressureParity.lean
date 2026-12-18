-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.TorusPressureBounds
public import TiltedIsing.Impl.Lozenge.TorusHeight
public import TiltedIsing.Impl.Lozenge.TorusParity
public import TiltedIsing.External.HoneycombTorusParitySign

import Mathlib.Tactic

/-!
# Parity and seam comparison for the square torus

This module derives the four-character comparison from the
`HoneycombTorusParitySignInput`. The only external premise is that input.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.RG
open scoped BigOperators

/-- The first seam-crossing count, indexed by the black quotient vertices.
The reflected coordinate is the one used by the twisted determinant. -/
noncomputable def squareTorusXSeamCount (n : ℕ)
    (M : SquareTorusOrientationMatching n) : ℕ := by
  classical
  letI := squareHoneycombTorusFintype n
  exact ∑ q : HexCoord ⧸ squareHoneycombPeriod n,
    if M.val (q, true) = 1 ∧
        (squareTorusReflectedCoordinateEquiv n q).1.val + 1 = n + 3 then 1 else 0

/-- The second seam-crossing count, indexed by the black quotient vertices. -/
noncomputable def squareTorusYSeamCount (n : ℕ)
    (M : SquareTorusOrientationMatching n) : ℕ := by
  classical
  letI := squareHoneycombTorusFintype n
  exact ∑ q : HexCoord ⧸ squareHoneycombPeriod n,
    if M.val (q, true) = 0 ∧
        (squareTorusReflectedCoordinateEquiv n q).2.val + 1 = n + 3 then 1 else 0

private theorem finset_prod_if_neg_one_eq_pow_count {α : Type} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (∏ x ∈ s, if p x then (-1 : ℂ) else 1) =
      (-1 : ℂ) ^ (∑ x ∈ s, if p x then 1 else 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    by_cases hp : p a
    · simp only [if_pos hp, one_mul]
      rw [show 1 + (∑ x ∈ s, if p x then 1 else 0) =
        (∑ x ∈ s, if p x then 1 else 0) + 1 by omega, pow_succ]
      ring
    · simp [hp]

/-- The product of first-seam signs is the mod-two character of its crossing
count. -/
theorem squareTorusMatchingXSeamFactor_prod (n : ℕ)
    (M : SquareTorusOrientationMatching n) :
    (∏ q : ZMod (n + 3) × ZMod (n + 3),
      squareTorusMatchingXSeamFactor n (-1) M q) =
        (-1 : ℂ) ^ squareTorusXSeamCount n M := by
  classical
  rw [show (∏ q : ZMod (n + 3) × ZMod (n + 3),
      squareTorusMatchingXSeamFactor n (-1) M q) =
      ∏ q : HexCoord ⧸ squareHoneycombPeriod n,
        if M.val (q, true) = 1 ∧
            (squareTorusReflectedCoordinateEquiv n q).1.val + 1 = n + 3
          then (-1 : ℂ) else 1 by
      simpa [squareTorusMatchingXSeamFactor, and_comm] using
        (Equiv.prod_comp (squareTorusReflectedCoordinateEquiv n).symm
          (fun q : HexCoord ⧸ squareHoneycombPeriod n =>
            if M.val (q, true) = 1 ∧
                (squareTorusReflectedCoordinateEquiv n q).1.val + 1 = n + 3
              then (-1 : ℂ) else 1))]
  unfold squareTorusXSeamCount
  exact finset_prod_if_neg_one_eq_pow_count Finset.univ _

/-- The product of second-seam signs is the mod-two character of its crossing
count. -/
theorem squareTorusMatchingYSeamFactor_prod (n : ℕ)
    (M : SquareTorusOrientationMatching n) :
    (∏ q : ZMod (n + 3) × ZMod (n + 3),
      squareTorusMatchingYSeamFactor n (-1) M q) =
        (-1 : ℂ) ^ squareTorusYSeamCount n M := by
  classical
  rw [show (∏ q : ZMod (n + 3) × ZMod (n + 3),
      squareTorusMatchingYSeamFactor n (-1) M q) =
      ∏ q : HexCoord ⧸ squareHoneycombPeriod n,
        if M.val (q, true) = 0 ∧
            (squareTorusReflectedCoordinateEquiv n q).2.val + 1 = n + 3
          then (-1 : ℂ) else 1 by
      simpa [squareTorusMatchingYSeamFactor, and_comm] using
        (Equiv.prod_comp (squareTorusReflectedCoordinateEquiv n).symm
          (fun q : HexCoord ⧸ squareHoneycombPeriod n =>
            if M.val (q, true) = 0 ∧
                (squareTorusReflectedCoordinateEquiv n q).2.val + 1 = n + 3
              then (-1 : ℂ) else 1))]
  unfold squareTorusYSeamCount
  exact finset_prod_if_neg_one_eq_pow_count Finset.univ _

private theorem zmod_val_seam_iff_neg_one (n : ℕ) (q : ZMod (n + 3)) :
    q.val + 1 = n + 3 ↔ q = -1 := by
  letI : NeZero (n + 3) := ⟨by omega⟩
  have hside : n + 3 = n + 2 + 1 := by omega
  constructor
  · intro h
    have hval : q.val = n + 2 := by omega
    apply ZMod.val_injective (n + 3)
    rw [hval, hside, ZMod.val_neg_one]
  · intro h
    rw [h]
    rw [hside, ZMod.val_neg_one]

private theorem sum_fiber_card_eq_card {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] (a : α) (p : α → β → Prop)
    [∀ x, DecidablePred (p x)] :
    (∑ x : α, Fintype.card {y : β // p x y ∧ x = a}) =
      Fintype.card {y : β // p a y} := by
  classical
  calc
    (∑ x : α, Fintype.card {y : β // p x y ∧ x = a}) =
        ∑ x : α, if x = a then Fintype.card {y : β // p a y} else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hxa : x = a
      · subst x
        simp
      · haveI : IsEmpty {y : β // p x y ∧ x = a} :=
          ⟨fun y => hxa y.2.2⟩
        simp [hxa]
    _ = Fintype.card {y : β // p a y} := by simp

/-- The first seam count can be read in reflected Fourier coordinates as the
row of black edges at first coordinate `-1`. -/
private theorem squareTorusXSeamCount_fourierRow (n : ℕ)
    (M : SquareTorusOrientationMatching n) :
    squareTorusXSeamCount n M =
      ∑ y : ZMod (n + 3),
        if M.val ((squareTorusReflectedCoordinateEquiv n).symm
            (-1, y), true) = 1 then 1 else 0 := by
  classical
  letI := squareHoneycombTorusFintype n
  let e := squareTorusReflectedCoordinateEquiv n
  have hcoord : squareTorusXSeamCount n M =
      ∑ r : ZMod (n + 3) × ZMod (n + 3),
        if M.val (e.symm r, true) = 1 ∧ r.1.val + 1 = n + 3
          then 1 else 0 := by
    unfold squareTorusXSeamCount
    change (∑ q : HexCoord ⧸ squareHoneycombPeriod n,
      if M.val (q, true) = 1 ∧ (e q).1.val + 1 = n + 3 then 1 else 0) = _
    simpa only [Equiv.apply_symm_apply] using
      (Equiv.sum_comp e.symm (fun q =>
        if M.val (q, true) = 1 ∧ (e q).1.val + 1 = n + 3 then 1 else 0)).symm
  rw [hcoord, Fintype.sum_prod_type]
  simp_rw [zmod_val_seam_iff_neg_one]
  simpa [Fintype.card_subtype] using sum_fiber_card_eq_card (-1)
    (fun x y => M.val (e.symm (x, y), true) = 1)

/-- The second seam count is a column of black edges at reflected second
coordinate `-1`. -/
private theorem squareTorusYSeamCount_fourierColumn (n : ℕ)
    (M : SquareTorusOrientationMatching n) :
    squareTorusYSeamCount n M =
      ∑ x : ZMod (n + 3),
        if M.val ((squareTorusReflectedCoordinateEquiv n).symm
            (x, -1), true) = 0 then 1 else 0 := by
  classical
  letI := squareHoneycombTorusFintype n
  let e := squareTorusReflectedCoordinateEquiv n
  have hcoord : squareTorusYSeamCount n M =
      ∑ r : ZMod (n + 3) × ZMod (n + 3),
        if M.val (e.symm r, true) = 0 ∧ r.2.val + 1 = n + 3
          then 1 else 0 := by
    unfold squareTorusYSeamCount
    change (∑ q : HexCoord ⧸ squareHoneycombPeriod n,
      if M.val (q, true) = 0 ∧ (e q).2.val + 1 = n + 3 then 1 else 0) = _
    simpa only [Equiv.apply_symm_apply] using
      (Equiv.sum_comp e.symm (fun q =>
        if M.val (q, true) = 0 ∧ (e q).2.val + 1 = n + 3 then 1 else 0)).symm
  rw [hcoord, Fintype.sum_prod_type_right]
  simp_rw [zmod_val_seam_iff_neg_one]
  simpa [Fintype.card_subtype] using
    sum_fiber_card_eq_card (-1)
      (fun y x => M.val (e.symm (x, y), true) = 0)

/-- The plane lift of a square-torus matching, using the neighbor
injectivity of the square quotient. -/
private noncomputable def squareTorusHeightLift (n : ℕ)
    (M : SquareTorusOrientationMatching n) :
    PeriodicHoneycombMatching (squareHoneycombPeriod n) :=
  M.toTorus.lift_of_injective (squareHoneycombNeighbor_injective n)

@[simp] private theorem squareTorusHeightLift_black (n : ℕ)
    (M : SquareTorusOrientationMatching n) (p : HexCoord) :
    (squareTorusHeightLift n M).val (blackVertex p) =
      M.val ((QuotientAddGroup.mk p, true)) := by
  change M.toTorus.orientation (quotientHex (squareHoneycombPeriod n)
      (blackVertex p)) = _
  rw [squareTorusOrientationMatching_toTorus_orientation]
  simp [quotientHex, blackVertex]

private theorem squareTorusCoordinateEquiv_mk_val (n : ℕ)
    (x y : ZMod (n + 3)) :
    (squareTorusCoordinateEquiv n).symm (x, y) =
      QuotientAddGroup.mk ((x.val : ℤ), (y.val : ℤ)) := by
  apply (squareTorusCoordinateEquiv n).injective
  simp [squareTorusCoordinateEquiv_mk, ZMod.natCast_zmod_val]

private theorem sum_zmod_val_eq_range (n : ℕ) (f : ℤ → ℤ) :
    (∑ y : ZMod (n + 3), f (y.val : ℤ)) =
      ∑ y ∈ Finset.range (n + 3), f (y : ℤ) := by
  letI : NeZero (n + 3) := ⟨by omega⟩
  calc
    (∑ y : ZMod (n + 3), f (y.val : ℤ)) =
        ∑ y : Fin (n + 3), f ((ZMod.finEquiv (n + 3) y).val : ℤ) := by
      exact (Equiv.sum_comp (ZMod.finEquiv (n + 3)).toEquiv
        (fun y : ZMod (n + 3) => f (y.val : ℤ))).symm
    _ = ∑ y : Fin (n + 3), f (y.val : ℤ) := by
      apply Finset.sum_congr rfl
      intro y hy
      rfl
    _ = ∑ y ∈ Finset.range (n + 3), f (y : ℤ) := by
      exact Fin.sum_univ_eq_sum_range (fun y : ℕ => f (y : ℤ)) (n + 3)

private theorem sum_range_matchingNorthStep {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) (m : ℕ) (x : ℤ) :
    (∑ y ∈ Finset.range m, matchingNorthStep M (x, (y : ℤ))) =
      matchingHeight M (x, (m : ℤ)) - matchingHeight M (x, 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h := matchingHeight_north M (x, (m : ℤ))
    have h' : matchingHeight M (x, (m : ℤ) + 1) =
        matchingHeight M (x, (m : ℤ)) + matchingNorthStep M (x, (m : ℤ)) := by
      simpa [Prod.mk_add_mk] using h
    norm_num at h' ⊢
    omega

private theorem sum_range_matchingEastStep {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) (m : ℕ) (y : ℤ) :
    (∑ x ∈ Finset.range m, matchingEastStep M ((x : ℤ), y)) =
      matchingHeight M ((m : ℤ), y) - matchingHeight M (0, y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h := matchingHeight_east M ((m : ℤ), y)
    have h' : matchingHeight M ((m : ℤ) + 1, y) =
        matchingHeight M ((m : ℤ), y) + matchingEastStep M ((m : ℤ), y) := by
      simpa [Prod.mk_add_mk] using h
    norm_num at h' ⊢
    omega

/-- Height offsets form an additive homomorphism on the square-torus period
subgroup. -/
noncomputable def squareTorusHeightPeriodHom (n : ℕ)
    (M : SquareTorusOrientationMatching n) :
    squareHoneycombPeriod n →+ ℤ where
  toFun t := matchingHeight
    (M.toTorus.lift_of_injective (squareHoneycombNeighbor_injective n)) t.1
  map_zero' := matchingHeight_zero _
  map_add' t u := by
    simpa using matchingHeight_translate
      (M.toTorus.lift_of_injective (squareHoneycombNeighbor_injective n))
      u.1 u.2 t.1

/-- The two coordinate generators lie in the square-torus period subgroup. -/
noncomputable def squareHoneycombPeriodXGenerator (n : ℕ) :
    squareHoneycombPeriod n :=
  ⟨(((n + 3 : ℕ) : ℤ), 0), by
    apply AddMonoidHom.mem_ker.mpr
    ext <;> simp [squareTorusResidue]
      <;> exact_mod_cast (show ((n + 3 : ℕ) : ZMod (n + 3)) = 0 by simp)⟩

noncomputable def squareHoneycombPeriodYGenerator (n : ℕ) :
    squareHoneycombPeriod n :=
  ⟨(0, ((n + 3 : ℕ) : ℤ)), by
    apply AddMonoidHom.mem_ker.mpr
    ext <;> simp [squareTorusResidue]
      <;> exact_mod_cast (show ((n + 3 : ℕ) : ZMod (n + 3)) = 0 by simp)⟩

/-- The first-seam count is the negative vertical height period. The reflection
in the determinant coordinates turns this into the row of north steps at
original first coordinate zero. -/
theorem squareTorusXSeamCount_eq_neg_heightPeriodY (n : ℕ)
    (M : SquareTorusOrientationMatching n) :
    (squareTorusXSeamCount n M : ℤ) =
      -squareTorusHeightPeriodHom n M (squareHoneycombPeriodYGenerator n) := by
  classical
  letI := squareHoneycombTorusFintype n
  let K := squareTorusHeightLift n M
  letI : NeZero (n + 3) := ⟨by omega⟩
  have hrow : squareTorusXSeamCount n M =
      ∑ y : ZMod (n + 3),
        if K.val (blackVertex ((-1 : ℤ), (y.val : ℤ))) = 1 then 1 else 0 := by
    rw [squareTorusXSeamCount_fourierRow]
    calc
      (∑ y : ZMod (n + 3),
          if M.val ((squareTorusReflectedCoordinateEquiv n).symm (-1, y), true) = 1
            then 1 else 0) =
        ∑ y : ZMod (n + 3),
          if M.val ((squareTorusCoordinateEquiv n).symm (-1, -y), true) = 1
            then 1 else 0 := by
              apply Finset.sum_congr rfl
              intro y hy
              rfl
      _ = ∑ y : ZMod (n + 3),
          if M.val ((squareTorusCoordinateEquiv n).symm (-1, y), true) = 1
            then 1 else 0 := by
              exact Equiv.sum_comp (Equiv.neg (ZMod (n + 3))) (fun y =>
                if M.val ((squareTorusCoordinateEquiv n).symm (-1, y), true) = 1
                  then 1 else 0)
      _ = ∑ y : ZMod (n + 3),
          if K.val (blackVertex ((-1 : ℤ), (y.val : ℤ))) = 1
            then 1 else 0 := by
              apply Finset.sum_congr rfl
              intro y hy
              have hq : (squareTorusCoordinateEquiv n).symm (-1, y) =
                  QuotientAddGroup.mk ((-1 : ℤ), (y.val : ℤ)) := by
                apply (squareTorusCoordinateEquiv n).injective
                simp [squareTorusCoordinateEquiv_mk, ZMod.natCast_zmod_val]
              rw [hq, squareTorusHeightLift_black]
  have hcount : (squareTorusXSeamCount n M : ℤ) =
      -(∑ y : ZMod (n + 3),
        matchingNorthStep K (0, (y.val : ℤ))) := by
    rw [hrow, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro y hy
    have hchoice : K.val (whiteVertex (0, (y.val : ℤ))) = 1 ↔
        K.val (blackVertex ((-1 : ℤ), (y.val : ℤ))) = 1 := by
      simpa [lozengeNeighbor, honeycombNeighborCoord, blackVertex, whiteVertex]
        using K.choice_neighbor_iff
          (blackVertex ((-1 : ℤ), (y.val : ℤ))) 1
    change (if K.val (blackVertex ((-1 : ℤ), (y.val : ℤ))) = 1
        then (1 : ℤ) else 0) =
      -(if K.val (whiteVertex (0, (y.val : ℤ))) = 1 then -1 else 0)
    by_cases hb : K.val (blackVertex ((-1 : ℤ), (y.val : ℤ))) = 1
    · have hw := hchoice.mpr hb
      rw [if_pos hb, if_pos hw]
      norm_num
    · have hw : K.val (whiteVertex (0, (y.val : ℤ))) ≠ 1 :=
        fun hw => hb (hchoice.mp hw)
      rw [if_neg hb, if_neg hw]
      norm_num
  calc
    (squareTorusXSeamCount n M : ℤ) =
        -(∑ y : ZMod (n + 3), matchingNorthStep K (0, (y.val : ℤ))) := hcount
    _ = -(matchingHeight K (0, ((n + 3 : ℕ) : ℤ)) - matchingHeight K (0, 0)) := by
      rw [sum_zmod_val_eq_range n (fun y => matchingNorthStep K (0, y))]
      rw [sum_range_matchingNorthStep K (n + 3) 0]
    _ = -squareTorusHeightPeriodHom n M (squareHoneycombPeriodYGenerator n) := by
      simp [K, squareTorusHeightPeriodHom, squareTorusHeightLift,
        squareHoneycombPeriodYGenerator]
      rw [show ((0 : ℤ), 0) = (0 : HexCoord) by rfl, matchingHeight_zero]

/-- The second-seam count is the negative horizontal height period. The
reflected second coordinate `-1` is original coordinate `1`. -/
theorem squareTorusYSeamCount_eq_neg_heightPeriodX (n : ℕ)
    (M : SquareTorusOrientationMatching n) :
    (squareTorusYSeamCount n M : ℤ) =
      -squareTorusHeightPeriodHom n M (squareHoneycombPeriodXGenerator n) := by
  classical
  letI := squareHoneycombTorusFintype n
  let K := squareTorusHeightLift n M
  letI : NeZero (n + 3) := ⟨by omega⟩
  have hrow : squareTorusYSeamCount n M =
      ∑ x : ZMod (n + 3),
        if K.val (blackVertex ((x.val : ℤ), 1)) = 0 then 1 else 0 := by
    rw [squareTorusYSeamCount_fourierColumn]
    calc
      (∑ x : ZMod (n + 3),
          if M.val ((squareTorusReflectedCoordinateEquiv n).symm (x, -1), true) = 0
            then 1 else 0) =
        ∑ x : ZMod (n + 3),
          if M.val ((squareTorusCoordinateEquiv n).symm (x, 1), true) = 0
            then 1 else 0 := by
              apply Finset.sum_congr rfl
              intro x hx
              simp [squareTorusReflectedCoordinateEquiv]
      _ = ∑ x : ZMod (n + 3),
          if K.val (blackVertex ((x.val : ℤ), 1)) = 0 then 1 else 0 := by
              apply Finset.sum_congr rfl
              intro x hx
              have hq : (squareTorusCoordinateEquiv n).symm (x, 1) =
                  QuotientAddGroup.mk ((x.val : ℤ), (1 : ℤ)) := by
                apply (squareTorusCoordinateEquiv n).injective
                simp [squareTorusCoordinateEquiv_mk, ZMod.natCast_zmod_val]
              rw [hq, squareTorusHeightLift_black]
  have hcount : (squareTorusYSeamCount n M : ℤ) =
      -(∑ x : ZMod (n + 3), matchingEastStep K ((x.val : ℤ), 1)) := by
    rw [hrow, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    change (if K.val (blackVertex ((x.val : ℤ), 1)) = 0
        then (1 : ℤ) else 0) =
      -(if K.val (blackVertex ((x.val : ℤ), 1)) = 0 then -1 else 0)
    by_cases hb : K.val (blackVertex ((x.val : ℤ), 1)) = 0
    · rw [if_pos hb, if_pos hb]
      norm_num
    · rw [if_neg hb, if_neg hb]
      norm_num
  have htranslate :
      matchingHeight K (((n + 3 : ℕ) : ℤ), 1) - matchingHeight K (0, 1) =
        matchingHeight K (((n + 3 : ℕ) : ℤ), 0) := by
    have h := matchingHeight_translate K
      (squareHoneycombPeriodXGenerator n).1
      (squareHoneycombPeriodXGenerator n).2 (0, 1)
    have h' : matchingHeight K (((n + 3 : ℕ) : ℤ), 1) =
        matchingHeight K (0, 1) +
          matchingHeight K (((n + 3 : ℕ) : ℤ), 0) := by
      simpa [squareHoneycombPeriodXGenerator, Prod.mk_add_mk] using h
    linarith
  calc
    (squareTorusYSeamCount n M : ℤ) =
        -(∑ x : ZMod (n + 3), matchingEastStep K ((x.val : ℤ), 1)) := hcount
    _ = -(matchingHeight K (((n + 3 : ℕ) : ℤ), 1) - matchingHeight K (0, 1)) := by
      rw [sum_zmod_val_eq_range n (fun x => matchingEastStep K (x, 1))]
      rw [sum_range_matchingEastStep K (n + 3) 1]
    _ = -matchingHeight K (((n + 3 : ℕ) : ℤ), 0) := by rw [htranslate]
    _ = -squareTorusHeightPeriodHom n M (squareHoneycombPeriodXGenerator n) := by
      simp [K, squareTorusHeightPeriodHom, squareTorusHeightLift,
        squareHoneycombPeriodXGenerator]

/-- The two mod-two seam classes of a matching. -/
noncomputable def squareTorusSeamParity (n : ℕ) (M : SquareTorusOrientationMatching n) :
    TorusParityClass :=
  (torusIntegerParity (squareTorusXSeamCount n M : ℤ),
    torusIntegerParity (squareTorusYSeamCount n M : ℤ))

/-- Equal seam classes imply even differences of both seam-crossing counts. -/
theorem squareTorusSeamParity_even_count_differences (n : ℕ)
    (M N : SquareTorusOrientationMatching n)
    (h : squareTorusSeamParity n M = squareTorusSeamParity n N) :
    Even ((squareTorusXSeamCount n M : ℤ) - squareTorusXSeamCount n N) ∧
    Even ((squareTorusYSeamCount n M : ℤ) - squareTorusYSeamCount n N) := by
  constructor
  · exact (torusIntegerParity_eq_iff _ _).mp (congrArg Prod.fst h)
  · exact (torusIntegerParity_eq_iff _ _).mp (congrArg Prod.snd h)

/-- A period of the square torus has each coordinate divisible by its side
length. -/
theorem squareHoneycombPeriod_coordinates (n : ℕ)
    (t : HexCoord) (ht : t ∈ squareHoneycombPeriod n) :
    ∃ a b : ℤ, t = (((n + 3 : ℕ) : ℤ) * a, ((n + 3 : ℕ) : ℤ) * b) := by
  have hker := AddMonoidHom.mem_ker.mp ht
  have h₁ : (t.1 : ZMod (n + 3)) = 0 := congrArg Prod.fst hker
  have h₂ : (t.2 : ZMod (n + 3)) = 0 := congrArg Prod.snd hker
  have hd₁ : ((n + 3 : ℕ) : ℤ) ∣ t.1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd t.1 (n + 3)).mp h₁
  have hd₂ : ((n + 3 : ℕ) : ℤ) ∣ t.2 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd t.2 (n + 3)).mp h₂
  obtain ⟨a, ha⟩ := hd₁
  obtain ⟨b, hb⟩ := hd₂
  exact ⟨a, b, Prod.ext ha hb⟩

/-- Every height period is the corresponding integer combination of its two
coordinate-generator heights. -/
theorem squareTorusHeightPeriod_eq_generators (n : ℕ)
    (M : SquareTorusOrientationMatching n)
    (t : squareHoneycombPeriod n) :
    ∃ a b : ℤ, squareTorusHeightPeriodHom n M t =
      a * squareTorusHeightPeriodHom n M (squareHoneycombPeriodXGenerator n) +
        b * squareTorusHeightPeriodHom n M (squareHoneycombPeriodYGenerator n) := by
  obtain ⟨a, b, hab⟩ := squareHoneycombPeriod_coordinates n t.1 t.2
  have hcoords : t = a • squareHoneycombPeriodXGenerator n +
      b • squareHoneycombPeriodYGenerator n := by
    apply Subtype.ext
    change t.1 = _
    rw [hab]
    simp [squareHoneycombPeriodXGenerator, squareHoneycombPeriodYGenerator,
      smul_eq_mul]
    constructor <;> ring
  refine ⟨a, b, ?_⟩
  rw [hcoords, map_add, map_zsmul, map_zsmul]
  simp [smul_eq_mul]

/-- A fixed seam class determines both generator height parities. -/
theorem squareTorusSeamParity_heightPeriods_even (n : ℕ)
    (M N : SquareTorusOrientationMatching n)
    (h : squareTorusSeamParity n M = squareTorusSeamParity n N) :
    Even (squareTorusHeightPeriodHom n M (squareHoneycombPeriodXGenerator n) -
      squareTorusHeightPeriodHom n N (squareHoneycombPeriodXGenerator n)) ∧
    Even (squareTorusHeightPeriodHom n M (squareHoneycombPeriodYGenerator n) -
      squareTorusHeightPeriodHom n N (squareHoneycombPeriodYGenerator n)) := by
  have hcounts := squareTorusSeamParity_even_count_differences n M N h
  constructor
  · have hdiff : (squareTorusYSeamCount n M : ℤ) -
        squareTorusYSeamCount n N = -(
          squareTorusHeightPeriodHom n M (squareHoneycombPeriodXGenerator n) -
            squareTorusHeightPeriodHom n N (squareHoneycombPeriodXGenerator n)) := by
      rw [squareTorusYSeamCount_eq_neg_heightPeriodX n M,
        squareTorusYSeamCount_eq_neg_heightPeriodX n N]
      ring
    have hneg : Even (-(squareTorusHeightPeriodHom n M
        (squareHoneycombPeriodXGenerator n) - squareTorusHeightPeriodHom n N
        (squareHoneycombPeriodXGenerator n))) := by
      simpa only [hdiff] using hcounts.2
    exact even_neg.mp hneg
  · have hdiff : (squareTorusXSeamCount n M : ℤ) -
        squareTorusXSeamCount n N = -(
          squareTorusHeightPeriodHom n M (squareHoneycombPeriodYGenerator n) -
            squareTorusHeightPeriodHom n N (squareHoneycombPeriodYGenerator n)) := by
      rw [squareTorusXSeamCount_eq_neg_heightPeriodY n M,
        squareTorusXSeamCount_eq_neg_heightPeriodY n N]
      ring
    have hneg : Even (-(squareTorusHeightPeriodHom n M
        (squareHoneycombPeriodYGenerator n) - squareTorusHeightPeriodHom n N
        (squareHoneycombPeriodYGenerator n))) := by
      simpa only [hdiff] using hcounts.1
    exact even_neg.mp hneg

/-- Equal first and second seam parities imply equal signs of the black to
white matching permutations, using exactly the honeycomb-parity input hypothesis. -/
theorem squareTorusMatchingSign_eq_of_seamParity
    (hInput : HoneycombTorusParitySignInput) (n : ℕ)
    (M N : SquareTorusOrientationMatching n)
    (h : squareTorusSeamParity n M = squareTorusSeamParity n N) :
    Equiv.Perm.sign (squareTorusOrientationMatchingPerm M) =
      Equiv.Perm.sign (squareTorusOrientationMatchingPerm N) := by
  classical
  letI := squareHoneycombTorusFintype n
  have hPeriods := squareTorusSeamParity_heightPeriods_even n M N h
  have hAllPeriods : ∀ t : squareHoneycombPeriod n,
      Even (matchingHeight
          (M.toTorus.lift_of_injective (squareHoneycombNeighbor_injective n)) t.1 -
        matchingHeight
          (N.toTorus.lift_of_injective (squareHoneycombNeighbor_injective n)) t.1) := by
    intro t
    obtain ⟨a, b, hab⟩ := squareHoneycombPeriod_coordinates n t.1 t.2
    have hcoords : t = a • squareHoneycombPeriodXGenerator n +
        b • squareHoneycombPeriodYGenerator n := by
      apply Subtype.ext
      change t.1 = _
      rw [hab]
      simp [squareHoneycombPeriodXGenerator, squareHoneycombPeriodYGenerator,
        smul_eq_mul]
      constructor <;> ring
    have hM : squareTorusHeightPeriodHom n M t =
        a * squareTorusHeightPeriodHom n M (squareHoneycombPeriodXGenerator n) +
          b * squareTorusHeightPeriodHom n M (squareHoneycombPeriodYGenerator n) := by
      rw [hcoords, map_add, map_zsmul, map_zsmul]
      simp [smul_eq_mul]
    have hN : squareTorusHeightPeriodHom n N t =
        a * squareTorusHeightPeriodHom n N (squareHoneycombPeriodXGenerator n) +
          b * squareTorusHeightPeriodHom n N (squareHoneycombPeriodYGenerator n) := by
      rw [hcoords, map_add, map_zsmul, map_zsmul]
      simp [smul_eq_mul]
    rcases hPeriods.1 with ⟨x, hx⟩
    rcases hPeriods.2 with ⟨y, hy⟩
    have hcomb :
        (a * squareTorusHeightPeriodHom n M (squareHoneycombPeriodXGenerator n) +
          b * squareTorusHeightPeriodHom n M (squareHoneycombPeriodYGenerator n)) -
        (a * squareTorusHeightPeriodHom n N (squareHoneycombPeriodXGenerator n) +
          b * squareTorusHeightPeriodHom n N (squareHoneycombPeriodYGenerator n)) =
          (a * x + b * y) + (a * x + b * y) := by
      calc
        _ = a * (squareTorusHeightPeriodHom n M (squareHoneycombPeriodXGenerator n) -
              squareTorusHeightPeriodHom n N (squareHoneycombPeriodXGenerator n)) +
            b * (squareTorusHeightPeriodHom n M (squareHoneycombPeriodYGenerator n) -
              squareTorusHeightPeriodHom n N (squareHoneycombPeriodYGenerator n)) := by ring
        _ = a * (x + x) + b * (y + y) := by rw [hx, hy]
        _ = _ := by ring
    change Even (squareTorusHeightPeriodHom n M t -
      squareTorusHeightPeriodHom n N t)
    rw [hM, hN]
    exact ⟨a * x + b * y, hcomb⟩
  have htorus :
      Equiv.Perm.sign (torusMatchingPerm M.toTorus) =
        Equiv.Perm.sign (torusMatchingPerm N.toTorus) := by
    exact hInput (squareHoneycombPeriod n)
      (squareHoneycombNeighbor_injective n) M.toTorus N.toTorus hAllPeriods
  simpa [squareTorusOrientationMatchingPerm] using htorus

/-- Boolean seam choices as the two `Fin 2` coordinates used by the four-character Fourier transform. -/
def squareTorusBoolFinEquiv : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i = 1
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp] theorem squareTorusBoolFinEquiv_false :
    squareTorusBoolFinEquiv false = 0 := rfl

@[simp] theorem squareTorusBoolFinEquiv_true :
    squareTorusBoolFinEquiv true = 1 := rfl

/-- The parity class corresponding to a pair of periodic/antiperiodic seams. -/
def squareTorusTwistParityClass (τ₁ τ₂ : Bool) : TorusParityClass :=
  (squareTorusBoolFinEquiv τ₁, squareTorusBoolFinEquiv τ₂)

private theorem int_neg_one_pow_eq_torusIntegerParity (k : ℕ) :
    (-1 : ℤ) ^ k =
      (-1 : ℤ) ^ (torusIntegerParity (k : ℤ)).val := by
  by_cases hk : Even (k : ℤ)
  · have hkn : Even k := by exact_mod_cast hk
    simp [torusIntegerParity, hk, Even.neg_one_pow hkn]
  · have hkOdd : Odd k := by
      cases Nat.even_or_odd k with
      | inl he => exact (hk (by exact_mod_cast he)).elim
      | inr ho => exact ho
    obtain ⟨j, hj⟩ := hkOdd.exists_bit1
    rw [torusIntegerParity, if_neg hk]
    rw [hj, pow_add, Even.neg_one_pow (show Even (2 * j) from
      ⟨j, by ring⟩), pow_one]
    norm_num

private theorem complex_neg_one_pow_eq_torusIntegerParity (k : ℕ) :
    (-1 : ℂ) ^ k =
      (((-1 : ℤ) ^ (torusIntegerParity (k : ℤ)).val : ℤ) : ℂ) := by
  exact_mod_cast int_neg_one_pow_eq_torusIntegerParity k

/-- Products of the two seam factors are exactly the four parity characters
from `TorusParity`. -/
theorem squareTorusMatchingSeamCharacter (n : ℕ)
    (M : SquareTorusOrientationMatching n) (τ₁ τ₂ : Bool) :
    (∏ q : ZMod (n + 3) × ZMod (n + 3),
        squareTorusMatchingXSeamFactor n (squareTorusSeamSign τ₁) M q) *
      (∏ q : ZMod (n + 3) × ZMod (n + 3),
        squareTorusMatchingYSeamFactor n (squareTorusSeamSign τ₂) M q) =
      (torusParityCharacter (squareTorusTwistParityClass τ₁ τ₂)
        (squareTorusSeamParity n M) : ℂ) := by
  classical
  cases τ₁ <;> cases τ₂
  · simp [squareTorusMatchingXSeamFactor, squareTorusMatchingYSeamFactor,
      squareTorusSeamSign, squareTorusTwistParityClass, squareTorusBoolFinEquiv,
      torusParityCharacter]
  · simp [squareTorusSeamSign]
    rw [show (∏ q : ZMod (n + 3) × ZMod (n + 3),
        squareTorusMatchingXSeamFactor n (1 : ℂ) M q) = 1 by
      simp [squareTorusMatchingXSeamFactor, squareTorusSeamSign]]
    rw [squareTorusMatchingYSeamFactor_prod]
    simpa [squareTorusTwistParityClass, torusParityCharacter,
      squareTorusSeamParity] using
      (complex_neg_one_pow_eq_torusIntegerParity
        (squareTorusYSeamCount n M))
  · simp [squareTorusSeamSign]
    rw [squareTorusMatchingXSeamFactor_prod]
    rw [show (∏ q : ZMod (n + 3) × ZMod (n + 3),
        squareTorusMatchingYSeamFactor n (1 : ℂ) M q) = 1 by
      simp [squareTorusMatchingYSeamFactor, squareTorusSeamSign]]
    simpa [squareTorusTwistParityClass, torusParityCharacter,
      squareTorusSeamParity] using
      (complex_neg_one_pow_eq_torusIntegerParity
        (squareTorusXSeamCount n M))
  · simp [squareTorusSeamSign]
    rw [squareTorusMatchingXSeamFactor_prod,
      squareTorusMatchingYSeamFactor_prod]
    have hx := complex_neg_one_pow_eq_torusIntegerParity
      (squareTorusXSeamCount n M)
    have hy := complex_neg_one_pow_eq_torusIntegerParity
      (squareTorusYSeamCount n M)
    calc
      (-1 : ℂ) ^ squareTorusXSeamCount n M *
          (-1 : ℂ) ^ squareTorusYSeamCount n M =
          (((-1 : ℤ) ^ (torusIntegerParity
            (squareTorusXSeamCount n M : ℤ)).val : ℤ) : ℂ) *
            (((-1 : ℤ) ^ (torusIntegerParity
              (squareTorusYSeamCount n M : ℤ)).val : ℤ) : ℂ) := by rw [hx, hy]
      _ = (torusParityCharacter (squareTorusTwistParityClass true true)
          (squareTorusSeamParity n M) : ℂ) := by
          have hInt : (-1 : ℤ) ^ (torusIntegerParity
              (squareTorusXSeamCount n M : ℤ)).val *
              (-1 : ℤ) ^ (torusIntegerParity
                (squareTorusYSeamCount n M : ℤ)).val =
              (-1 : ℤ) ^ ((torusIntegerParity
                (squareTorusXSeamCount n M : ℤ)).val +
                (torusIntegerParity
                  (squareTorusYSeamCount n M : ℤ)).val) := by
            rw [← pow_add]
          have hCast := congrArg (fun z : ℤ => (z : ℂ)) hInt
          simpa [squareTorusTwistParityClass, torusParityCharacter,
            squareTorusSeamParity] using hCast

/-- The four Walsh coefficients of any four unit signs have total absolute
value at most two. -/
theorem torusParityFourierCoeff_abs_sum_le_two
    (ε : TorusParityClass → ℤ)
    (hUnit : ∀ h, ε h = 1 ∨ ε h = -1) :
    ∑ τ : TorusParityClass, |torusParityFourierCoeff ε τ| ≤ 2 := by
  classical
  have h00 := hUnit (0, 0)
  have h01 := hUnit (0, 1)
  have h10 := hUnit (1, 0)
  have h11 := hUnit (1, 1)
  rcases h00 with h00 | h00 <;> rcases h01 with h01 | h01 <;>
    rcases h10 with h10 | h10 <;> rcases h11 with h11 | h11 <;>
    norm_num [torusParityFourierCoeff, torusParityCharacter,
      Fintype.sum_prod_type, Fin.sum_univ_succ, h00, h01, h10, h11]

/-- The square-torus matching permutation sign viewed as an integer. -/
noncomputable def squareTorusPermutationSign (n : ℕ)
    (M : SquareTorusOrientationMatching n) : ℤ :=
  (Equiv.Perm.sign (squareTorusOrientationMatchingPerm M) : ℤ)

/-- Choose the common permutation sign on each seam-parity sector. Empty
sectors receive the unit value `1`. -/
noncomputable def squareTorusParitySectorSign (n : ℕ)
    (hInput : HoneycombTorusParitySignInput) : TorusParityClass → ℤ := by
  classical
  exact fun h => if hh : ∃ M : SquareTorusOrientationMatching n,
      squareTorusSeamParity n M = h
    then squareTorusPermutationSign n (Classical.choose hh) else 1

/-- The parity-sign input makes the sector sign agree with every matching in
that sector. -/
theorem squareTorusPermutationSign_eq_sectorSign (n : ℕ)
    (hInput : HoneycombTorusParitySignInput)
    (M : SquareTorusOrientationMatching n) :
    squareTorusPermutationSign n M =
      squareTorusParitySectorSign n hInput (squareTorusSeamParity n M) := by
  classical
  let h := squareTorusSeamParity n M
  have hex : ∃ N : SquareTorusOrientationMatching n,
      squareTorusSeamParity n N = h := ⟨M, rfl⟩
  unfold squareTorusParitySectorSign
  rw [dif_pos hex]
  have hsign := squareTorusMatchingSign_eq_of_seamParity hInput n
    (Classical.choose hex) M (Classical.choose_spec hex)
  change (Equiv.Perm.sign (squareTorusOrientationMatchingPerm M) : ℤ) = _
  exact congrArg (fun u : ℤˣ => (u : ℤ)) hsign.symm

/-- Every chosen sector sign, including an empty sector, is `±1`. -/
theorem squareTorusParitySectorSign_unit (n : ℕ)
    (hInput : HoneycombTorusParitySignInput) (h : TorusParityClass) :
    squareTorusParitySectorSign n hInput h = 1 ∨
      squareTorusParitySectorSign n hInput h = -1 := by
  classical
  unfold squareTorusParitySectorSign
  split
  · rename_i hh
    rcases Int.units_eq_one_or (Equiv.Perm.sign (squareTorusOrientationMatchingPerm
        (Classical.choose hh))) with hsign | hsign
    · left
      simpa [squareTorusPermutationSign] using
        congrArg (fun u : ℤˣ => (u : ℤ)) hsign
    · right
      simpa [squareTorusPermutationSign] using
        congrArg (fun u : ℤˣ => (u : ℤ)) hsign
  · norm_num

/-- Reindex the parity characters by the four periodic/antiperiodic seam
choices. -/
def squareTorusBoolPairParityEquiv : Bool × Bool ≃ TorusParityClass :=
  squareTorusBoolFinEquiv.prodCongr squareTorusBoolFinEquiv

/-- The signed seam-character sum is the corresponding twisted determinant. -/
theorem squareTorusTwistedDet_eq_signedSeamCharacterSum (n : ℕ)
    (w : LiquidHoneycombWeights) (τ₁ τ₂ : Bool) :
    Matrix.det (squareTorusTwistedKasteleynMatrix n w
        (squareTorusSeamSign τ₁) (squareTorusSeamSign τ₂)) =
      ∑ M : SquareTorusOrientationMatching n,
        ((squareTorusPermutationSign n M : ℤ) : ℂ) *
          (squareTorusMatchingWeight w M : ℂ) *
          (torusParityCharacter (squareTorusTwistParityClass τ₁ τ₂)
            (squareTorusSeamParity n M) : ℂ) := by
  rw [squareTorusTwistedKasteleynMatrix_det_eq_matchingSum]
  apply Finset.sum_congr rfl
  intro M hM
  calc
    _ = ((squareTorusPermutationSign n M : ℤ) : ℂ) *
        (squareTorusMatchingWeight w M : ℂ) *
        ((∏ q, squareTorusMatchingXSeamFactor n
          (squareTorusSeamSign τ₁) M q) *
         (∏ q, squareTorusMatchingYSeamFactor n
          (squareTorusSeamSign τ₂) M q)) := by
          simp only [squareTorusPermutationSign]
          ring
    _ = _ := by rw [squareTorusMatchingSeamCharacter]

/-- Fourier reconstruction of the positive matching sum by the four seam
determinants, conditional only on the torus parity-sign input. -/
theorem squareTorusPartitionFunction_eq_fourier_sum (n : ℕ)
    (w : LiquidHoneycombWeights)
    (hInput : HoneycombTorusParitySignInput) :
    (squareTorusPartitionFunction n w : ℂ) =
      ∑ τ : Bool × Bool,
        ((torusParityFourierCoeff (squareTorusParitySectorSign n hInput)
          (squareTorusBoolPairParityEquiv τ) : ℚ) : ℂ) *
        Matrix.det (squareTorusTwistedKasteleynMatrix n w
          (squareTorusSeamSign τ.1) (squareTorusSeamSign τ.2)) := by
  classical
  let ε := squareTorusParitySectorSign n hInput
  have hFourier (M : SquareTorusOrientationMatching n) :
      (squareTorusPermutationSign n M : ℂ) =
        ∑ τ : Bool × Bool,
          ((torusParityFourierCoeff ε (squareTorusBoolPairParityEquiv τ) : ℚ) : ℂ) *
            (torusParityCharacter (squareTorusBoolPairParityEquiv τ)
              (squareTorusSeamParity n M) : ℂ) := by
    have hInv := torusParityFourier_inversion ε (squareTorusSeamParity n M)
    have hInvC := congrArg (fun q : ℚ => (q : ℂ)) hInv
    have hBool : (ε (squareTorusSeamParity n M) : ℂ) =
        ∑ τ : Bool × Bool,
          ((torusParityFourierCoeff ε (squareTorusBoolPairParityEquiv τ) : ℚ) : ℂ) *
            (torusParityCharacter (squareTorusBoolPairParityEquiv τ)
              (squareTorusSeamParity n M) : ℂ) := by
      calc
        _ = ∑ h : TorusParityClass,
            ((torusParityFourierCoeff ε h : ℚ) : ℂ) *
              (torusParityCharacter h (squareTorusSeamParity n M) : ℂ) := by
              simpa [map_mul, map_sum] using hInvC.symm
        _ = _ := by
              symm
              exact Equiv.sum_comp squareTorusBoolPairParityEquiv (fun h =>
                ((torusParityFourierCoeff ε h : ℚ) : ℂ) *
                  (torusParityCharacter h (squareTorusSeamParity n M) : ℂ))
    rw [squareTorusPermutationSign_eq_sectorSign n hInput M]
    change (ε (squareTorusSeamParity n M) : ℂ) = _
    exact hBool
  unfold squareTorusPartitionFunction
  calc
    ((∑ M : SquareTorusOrientationMatching n,
        squareTorusMatchingWeight w M : ℝ) : ℂ) =
      ∑ M, (squareTorusMatchingWeight w M : ℂ) *
        (squareTorusPermutationSign n M : ℂ) *
        (squareTorusPermutationSign n M : ℂ) := by
          rw [Complex.ofReal_sum]
          apply Finset.sum_congr rfl
          intro M hM
          have hsign := Equiv.Perm.sign_abs
            (squareTorusOrientationMatchingPerm M)
          have hunit : squareTorusPermutationSign n M = 1 ∨
              squareTorusPermutationSign n M = -1 := by
            rcases Int.units_eq_one_or
                (Equiv.Perm.sign (squareTorusOrientationMatchingPerm M)) with h | h
            · left
              exact congrArg (fun u : ℤˣ => (u : ℤ)) h
            · right
              simpa [squareTorusPermutationSign] using
                congrArg (fun u : ℤˣ => (u : ℤ)) h
          rcases hunit with hunit | hunit <;> simp [hunit]
    _ = ∑ M, (squareTorusMatchingWeight w M : ℂ) *
          (squareTorusPermutationSign n M : ℂ) *
          (∑ τ : Bool × Bool,
            ((torusParityFourierCoeff ε (squareTorusBoolPairParityEquiv τ) : ℚ) : ℂ) *
              (torusParityCharacter (squareTorusBoolPairParityEquiv τ)
                (squareTorusSeamParity n M) : ℂ)) := by
          apply Finset.sum_congr rfl
          intro M hM
          rw [hFourier M]
    _ = ∑ τ : Bool × Bool,
          ((torusParityFourierCoeff ε (squareTorusBoolPairParityEquiv τ) : ℚ) : ℂ) *
            ∑ M : SquareTorusOrientationMatching n,
              (squareTorusPermutationSign n M : ℂ) *
                (squareTorusMatchingWeight w M : ℂ) *
                (torusParityCharacter (squareTorusBoolPairParityEquiv τ)
                  (squareTorusSeamParity n M) : ℂ) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro τ hτ
          apply Finset.sum_congr rfl
          intro M hM
          ring
    _ = _ := by
          apply Finset.sum_congr rfl
          intro τ hτ
          have hτclass : squareTorusTwistParityClass τ.1 τ.2 =
              squareTorusBoolPairParityEquiv τ := by
            rfl
          rw [← hτclass]
          rw [← squareTorusTwistedDet_eq_signedSeamCharacterSum n w τ.1 τ.2]

/-- Flux comparison: the positive partition function is at most twice the
largest of the four twisted Kasteleyn determinants (honeycomb-parity input). -/
theorem squareTorusPartitionFunction_le_two_maxSeamDet
    (n : ℕ) (w : LiquidHoneycombWeights)
    (hInput : HoneycombTorusParitySignInput) :
    squareTorusPartitionFunction n w ≤
      2 * (Finset.univ : Finset (Bool × Bool)).sup' Finset.univ_nonempty
        (fun τ => ‖Matrix.det (squareTorusTwistedKasteleynMatrix n w
          (squareTorusSeamSign τ.1) (squareTorusSeamSign τ.2))‖) := by
  classical
  let ε := squareTorusParitySectorSign n hInput
  let coeff := fun τ : Bool × Bool =>
    torusParityFourierCoeff ε (squareTorusBoolPairParityEquiv τ)
  let D := fun τ : Bool × Bool =>
    Matrix.det (squareTorusTwistedKasteleynMatrix n w
      (squareTorusSeamSign τ.1) (squareTorusSeamSign τ.2))
  have hCoeffUnit : ∀ h : TorusParityClass, ε h = 1 ∨ ε h = -1 := by
    intro h
    exact squareTorusParitySectorSign_unit n hInput h
  have hCoeffSum : ∑ τ : Bool × Bool, |coeff τ| ≤ 2 := by
    calc
      ∑ τ : Bool × Bool, |coeff τ| =
          ∑ h : TorusParityClass, |torusParityFourierCoeff ε h| := by
        exact Equiv.sum_comp squareTorusBoolPairParityEquiv
          (fun h => |torusParityFourierCoeff ε h|)
      _ ≤ 2 := torusParityFourierCoeff_abs_sum_le_two ε hCoeffUnit
  have hmax (τ : Bool × Bool) : ‖D τ‖ ≤
      (Finset.univ : Finset (Bool × Bool)).sup' Finset.univ_nonempty
        (fun σ => ‖D σ‖) := by
    exact Finset.le_sup' (fun σ => ‖D σ‖) (Finset.mem_univ τ)
  have hmax_nonneg : 0 ≤
      (Finset.univ : Finset (Bool × Bool)).sup' Finset.univ_nonempty
        (fun σ => ‖D σ‖) := by
    exact (norm_nonneg (D (false, false))).trans (hmax (false, false))
  have hCoeffSumCast : ((∑ τ : Bool × Bool, |coeff τ| : ℚ) : ℝ) ≤ 2 := by
    exact_mod_cast hCoeffSum
  have hnorm : ‖(squareTorusPartitionFunction n w : ℂ)‖ ≤
      2 * (Finset.univ : Finset (Bool × Bool)).sup' Finset.univ_nonempty
        (fun τ => ‖D τ‖) := by
    rw [squareTorusPartitionFunction_eq_fourier_sum n w hInput]
    calc
      ‖∑ τ : Bool × Bool, (coeff τ : ℂ) * D τ‖ ≤
          ∑ τ : Bool × Bool, ‖(coeff τ : ℂ) * D τ‖ := norm_sum_le _ _
      _ ≤ ∑ τ : Bool × Bool, |coeff τ| *
          (Finset.univ : Finset (Bool × Bool)).sup' Finset.univ_nonempty
            (fun σ => ‖D σ‖) := by
          apply Finset.sum_le_sum
          intro τ hτ
          rw [norm_mul]
          have hcoeff : ‖(coeff τ : ℂ)‖ = |coeff τ| := by
            calc
              ‖(coeff τ : ℂ)‖ = |(coeff τ : ℝ)| := by
                rw [← Complex.ofReal_ratCast, Complex.norm_real,
                  Real.norm_eq_abs]
              _ = |coeff τ| := (Rat.cast_abs (coeff τ)).symm
          rw [hcoeff]
          exact mul_le_mul_of_nonneg_left (hmax τ) (by positivity)
      _ = (∑ τ : Bool × Bool, |coeff τ|) *
          (Finset.univ : Finset (Bool × Bool)).sup' Finset.univ_nonempty
            (fun σ => ‖D σ‖) := by
          rw [← Finset.sum_mul]
          norm_cast
      _ ≤ 2 * (Finset.univ : Finset (Bool × Bool)).sup' Finset.univ_nonempty
            (fun σ => ‖D σ‖) := by
          exact mul_le_mul_of_nonneg_right hCoeffSumCast hmax_nonneg
  have hreal : ‖(squareTorusPartitionFunction n w : ℂ)‖ =
      squareTorusPartitionFunction n w := by
    calc
      ‖(squareTorusPartitionFunction n w : ℂ)‖ =
          |squareTorusPartitionFunction n w| := by
            exact Complex.norm_real _
      _ = squareTorusPartitionFunction n w :=
        abs_of_pos (squareTorusPartitionFunction_pos n w)
  rw [hreal] at hnorm
  simpa [D] using hnorm

/-! ### Statement — four-seam parity/flux comparison

Lean statement, verbatim:

```lean
theorem squareTorusPartitionFunction_le_two_maxSeamDet
    (n : ℕ) (w : LiquidHoneycombWeights)
    (hInput : HoneycombTorusParitySignInput) :
    squareTorusPartitionFunction n w ≤
      2 * (Finset.univ : Finset (Bool × Bool)).sup' Finset.univ_nonempty
        (fun τ => ‖Matrix.det (squareTorusTwistedKasteleynMatrix n w
          (squareTorusSeamSign τ.1) (squareTorusSeamSign τ.2))‖)
```

- Side length `m = n + 3`, the weights `w`, and the finite matching normalizer `Z_m`:
  `n`, `w`, and `squareTorusPartitionFunction n w`.
- The parity input, with no additional premise: `hInput : HoneycombTorusParitySignInput`.
- The four seam choices and their determinants: `τ : Bool × Bool` and the determinant family
  in the conclusion; the `sup'` is the maximum over those four choices.
- The claimed comparison `Z_m ≤ 2 max_τ |D_{m,τ}|`: the conclusion, using complex norm for
  determinant magnitude and the positive real partition function.
-/

end TiltedIsing.Impl.Dimers

end

