-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPaths

/-!
# Counting exceptional steps in straight-row bands

The boundary-crossing argument of the proof of Lemma 3.3 [`lem:straight-tube`], on the midpoint
paths constructed from the honeycomb matching.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

/-- Strict transverse order is preserved in both directions along two active paths. -/
theorem midpointPath_order (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (a : Fin 3) (d : Fin 2)
    {p q : HexCoord} (hp : ActiveMidpoint φ a d p) (hq : ActiveMidpoint φ a d q)
    (ht : rowTime a d p = rowTime a d q) (hl : rowLevel a d p < rowLevel a d q)
    (n : ℤ) :
    rowLevel a d (midpointPath φ hφ a d p n) <
      rowLevel a d (midpointPath φ hφ a d q n) := by
  induction n using Int.induction_on with
  | zero => simpa using hl
  | succ n ih =>
    rw [midpointPath_succ, midpointPath_succ]
    exact midpointPermutation_order φ hφ a d
      (midpointPath_time φ hφ a d p hp _).1
      (midpointPath_time φ hφ a d q hq _).1
      (by rw [(midpointPath_time φ hφ a d p hp _).2,
        (midpointPath_time φ hφ a d q hq _).2, ht]) ih
  | pred n ih =>
    have hp' := (midpointPath_time φ hφ a d p hp (-(n : ℤ) - 1)).1
    have hq' := (midpointPath_time φ hφ a d q hq (-(n : ℤ) - 1)).1
    have ht' : rowTime a d (midpointPath φ hφ a d p (-(n : ℤ) - 1)) =
        rowTime a d (midpointPath φ hφ a d q (-(n : ℤ) - 1)) := by
      rw [(midpointPath_time φ hφ a d p hp _).2,
        (midpointPath_time φ hφ a d q hq _).2, ht]
    have hstep (r : HexCoord) : midpointPermutation φ hφ a d
        (midpointPath φ hφ a d r (-(n : ℤ) - 1)) =
        midpointPath φ hφ a d r (-(n : ℤ)) := by
      rw [← midpointPath_succ]
      congr 1
      omega
    by_contra h
    have hle := le_of_not_gt h
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hc := midpointPermutation_order φ hφ a d hq' hp' ht'.symm hlt
      rw [hstep, hstep] at hc
      omega
    · have heq' := rowCoordinates_injective a d (Prod.ext ht' heq.symm)
      have hs := congrArg (midpointPermutation φ hφ a d) heq'
      rw [hstep, hstep] at hs
      have hlevels := congrArg (rowLevel a d) hs
      omega

/-- The unique midpoint reached by a path at a specified absolute integer time. -/
noncomputable def midpointAtTime (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (a : Fin 3) (d : Fin 2) (p : HexCoord)
    (t : ℤ) : HexCoord := midpointPath φ hφ a d p (t - rowTime a d p)

/-- The absolute time of a path crossing is the requested time. -/
theorem midpointAtTime_time (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (a : Fin 3) (d : Fin 2) (p : HexCoord)
    (hp : ActiveMidpoint φ a d p) (t : ℤ) :
    rowTime a d (midpointAtTime φ hφ a d p t) = t := by
  rw [midpointAtTime, (midpointPath_time φ hφ a d p hp _).2]
  omega

/-- Equal crossings at a fixed time put the two starting midpoints on the same orbit. -/
theorem midpointAtTime_eq_orbit (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (a : Fin 3) (d : Fin 2) (p q : HexCoord)
    (t : ℤ) (heq : midpointAtTime φ hφ a d p t = midpointAtTime φ hφ a d q t) :
    midpointPath φ hφ a d p (rowTime a d q - rowTime a d p) = q := by
  have h := congrArg (fun x => midpointPath φ hφ a d x (rowTime a d q - t)) heq
  simp only [midpointAtTime, midpointPath_shift] at h
  convert h using 1 <;> simp [show rowTime a d q - t + (t - rowTime a d p) =
    rowTime a d q - rowTime a d p by omega]

/-- Two decreasing steps with the same initial level and the same boundary-crossing path
are identical. This is the injection that counts at most width times width steps. -/
theorem decreasingStep_injective_of_crossing (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (a : Fin 3) (d : Fin 2) (t : ℤ)
    {p q : HexCoord} (hp : ActiveMidpoint φ a d p) (hq : ActiveMidpoint φ a d q)
    (hbp : rowLevel a d (midpointPermutation φ hφ a d p) = rowLevel a d p - 1)
    (hbq : rowLevel a d (midpointPermutation φ hφ a d q) = rowLevel a d q - 1)
    (hcross : rowLevel a d (midpointAtTime φ hφ a d p t) =
      rowLevel a d (midpointAtTime φ hφ a d q t))
    (hlevel : rowLevel a d p = rowLevel a d q) : p = q := by
  have heq : midpointAtTime φ hφ a d p t = midpointAtTime φ hφ a d q t :=
    rowCoordinates_injective a d (Prod.ext
      ((midpointAtTime_time φ hφ a d p hp t).trans
        (midpointAtTime_time φ hφ a d q hq t).symm) hcross)
  have hpq := midpointAtTime_eq_orbit φ hφ a d p q t heq
  have hqp := midpointAtTime_eq_orbit φ hφ a d q p t heq.symm
  rcases lt_trichotomy (rowTime a d p) (rowTime a d q) with hlt | heqt | hgt
  · have hm := midpointPath_level_antitone φ hφ a d p hp
      (show (1 : ℤ) ≤ rowTime a d q - rowTime a d p by omega)
    dsimp only at hm
    rw [hpq, show (1 : ℤ) = 0 + 1 by omega, midpointPath_succ, midpointPath_zero, hbp] at hm
    omega
  · exact rowCoordinates_injective a d (Prod.ext heqt hlevel)
  · have hm := midpointPath_level_antitone φ hφ a d q hq
      (show (1 : ℤ) ≤ rowTime a d p - rowTime a d q by omega)
    dsimp only at hm
    rw [hqp, show (1 : ℤ) = 0 + 1 by omega, midpointPath_succ, midpointPath_zero, hbq] at hm
    omega

/-- Absolute-time crossings compose without changing the underlying path. -/
theorem midpointAtTime_comp (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (a : Fin 3) (d : Fin 2) (p : HexCoord)
    (hp : ActiveMidpoint φ a d p) (s t : ℤ) :
    midpointAtTime φ hφ a d (midpointAtTime φ hφ a d p s) t =
      midpointAtTime φ hφ a d p t := by
  unfold midpointAtTime
  rw [midpointPath_shift, (midpointPath_time φ hφ a d p hp _).2]
  congr 1
  omega

private theorem midpointAtTime_active (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (a : Fin 3) (d : Fin 2) (p : HexCoord)
    (hp : ActiveMidpoint φ a d p) (t : ℤ) :
    ActiveMidpoint φ a d (midpointAtTime φ hφ a d p t) :=
  (midpointPath_time φ hφ a d p hp _).1

/-- At every integer time within the row segment its path has the row's constant level. -/
theorem StraightRow.crossing_level (J : StraightRow) (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (hJ : (J.tiles : Set _) ⊆ φ) (t : ℤ)
    (ht0 : rowTime J.orientation J.direction J.pathStart ≤ t)
    (ht1 : t ≤ rowTime J.orientation J.direction J.pathStart + J.length) :
    rowLevel J.orientation J.direction
      (midpointAtTime φ hφ J.orientation J.direction J.pathStart t) =
        rowLevel J.orientation J.direction J.pathStart := by
  let n := (t - rowTime J.orientation J.direction J.pathStart).toNat
  have hn : (n : ℤ) = t - rowTime J.orientation J.direction J.pathStart :=
    Int.toNat_of_nonneg (by omega)
  have hnle : n ≤ J.length := by omega
  unfold midpointAtTime
  rw [← hn, J.midpointPath_eq φ hφ hJ n hnle]
  exact (J.midpoint_coordinates n).2

/-- A path above the row at an interior time remains above it at either endpoint.
The comparison is valid both forward and backward in time. -/
theorem StraightRow.crossing_above (J : StraightRow) (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (hJ : (J.tiles : Set _) ⊆ φ)
    (p : HexCoord) (hp : ActiveMidpoint φ J.orientation J.direction p)
    (ht0 : rowTime J.orientation J.direction J.pathStart ≤ rowTime J.orientation J.direction p)
    (ht1 : rowTime J.orientation J.direction p <
      rowTime J.orientation J.direction J.pathStart + J.length)
    (hl : rowLevel J.orientation J.direction J.pathStart < rowLevel J.orientation J.direction p)
    (t : ℤ) (ht : t ∈ Set.Icc (rowTime J.orientation J.direction J.pathStart)
      (rowTime J.orientation J.direction J.pathStart + J.length)) :
    rowLevel J.orientation J.direction J.pathStart <
      rowLevel J.orientation J.direction (midpointAtTime φ hφ J.orientation J.direction p t) := by
  have hlen : 0 < J.length := by omega
  have hstart := J.midpoint_active φ hφ hJ 0 hlen
  simp only [zero_smul, add_zero] at hstart
  let r := midpointAtTime φ hφ J.orientation J.direction J.pathStart
    (rowTime J.orientation J.direction p)
  have hr := midpointAtTime_active φ hφ J.orientation J.direction J.pathStart hstart
    (rowTime J.orientation J.direction p)
  have hrt : rowTime J.orientation J.direction r = rowTime J.orientation J.direction p :=
    midpointAtTime_time φ hφ J.orientation J.direction J.pathStart hstart _
  have hrl : rowLevel J.orientation J.direction r =
      rowLevel J.orientation J.direction J.pathStart :=
    J.crossing_level φ hφ hJ _ ht0 ht1.le
  have hc := midpointPath_order φ hφ J.orientation J.direction (p := r) (q := p) hr hp hrt
    (hrl ▸ hl) (t - rowTime J.orientation J.direction p)
  have hc' : rowLevel J.orientation J.direction
      (midpointAtTime φ hφ J.orientation J.direction r t) <
    rowLevel J.orientation J.direction (midpointAtTime φ hφ J.orientation J.direction p t) := by
    simpa only [midpointAtTime, hrt] using hc
  rw [show r = midpointAtTime φ hφ J.orientation J.direction J.pathStart
      (rowTime J.orientation J.direction p) from rfl,
    midpointAtTime_comp φ hφ J.orientation J.direction J.pathStart hstart,
    J.crossing_level φ hφ hJ t ht.1 ht.2] at hc'
  exact hc'

/-- A path below the row at an interior time remains below it at either endpoint.
The comparison is valid both forward and backward in time. -/
theorem StraightRow.crossing_below (J : StraightRow) (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (hJ : (J.tiles : Set _) ⊆ φ)
    (p : HexCoord) (hp : ActiveMidpoint φ J.orientation J.direction p)
    (ht0 : rowTime J.orientation J.direction J.pathStart ≤ rowTime J.orientation J.direction p)
    (ht1 : rowTime J.orientation J.direction p <
      rowTime J.orientation J.direction J.pathStart + J.length)
    (hl : rowLevel J.orientation J.direction p < rowLevel J.orientation J.direction J.pathStart)
    (t : ℤ) (ht : t ∈ Set.Icc (rowTime J.orientation J.direction J.pathStart)
      (rowTime J.orientation J.direction J.pathStart + J.length)) :
    rowLevel J.orientation J.direction (midpointAtTime φ hφ J.orientation J.direction p t) <
      rowLevel J.orientation J.direction J.pathStart := by
  have hlen : 0 < J.length := by omega
  have hstart := J.midpoint_active φ hφ hJ 0 hlen
  simp only [zero_smul, add_zero] at hstart
  let r := midpointAtTime φ hφ J.orientation J.direction J.pathStart
    (rowTime J.orientation J.direction p)
  have hr := midpointAtTime_active φ hφ J.orientation J.direction J.pathStart hstart
    (rowTime J.orientation J.direction p)
  have hrt : rowTime J.orientation J.direction r = rowTime J.orientation J.direction p :=
    midpointAtTime_time φ hφ J.orientation J.direction J.pathStart hstart _
  have hrl : rowLevel J.orientation J.direction r =
      rowLevel J.orientation J.direction J.pathStart :=
    J.crossing_level φ hφ hJ _ ht0 ht1.le
  have hc := midpointPath_order φ hφ J.orientation J.direction (p := p) (q := r) hp hr hrt.symm
    (hrl ▸ hl) (t - rowTime J.orientation J.direction p)
  have hc' : rowLevel J.orientation J.direction
      (midpointAtTime φ hφ J.orientation J.direction p t) <
    rowLevel J.orientation J.direction (midpointAtTime φ hφ J.orientation J.direction r t) := by
    simpa only [midpointAtTime, hrt] using hc
  rw [show r = midpointAtTime φ hφ J.orientation J.direction J.pathStart
      (rowTime J.orientation J.direction p) from rfl,
    midpointAtTime_comp φ hφ J.orientation J.direction J.pathStart hstart,
    J.crossing_level φ hφ hJ t ht.1 ht.2] at hc'
  exact hc'

/-- Counting decreasing steps by their initial level and their crossing level at time `t`.
Both coordinates range over one fixed finite integer interval. -/
theorem decreasingSteps_encard_le_of_crossing_bounds
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (a : Fin 3) (d : Fin 2) (S : Set HexCoord) (t low high : ℤ)
    (hS : ∀ p ∈ S, ActiveMidpoint φ a d p ∧
      rowLevel a d (midpointPermutation φ hφ a d p) = rowLevel a d p - 1 ∧
      rowLevel a d p ∈ Set.Icc low high ∧
      rowLevel a d (midpointAtTime φ hφ a d p t) ∈ Set.Icc low high) :
    S.encard ≤ (((high + 1 - low).toNat : ℕ) : ℕ∞) ^ 2 := by
  let code : HexCoord → ℤ × ℤ := fun p =>
    (rowLevel a d (midpointAtTime φ hφ a d p t), rowLevel a d p)
  have hmap : Set.MapsTo code S
      ((Finset.Icc low high : Set ℤ) ×ˢ (Finset.Icc low high : Set ℤ)) := by
    intro p hp
    simpa only [code, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc, Set.mem_Icc] using
      And.intro (hS p hp).2.2.2 (hS p hp).2.2.1
  have hinj : Set.InjOn code S := by
    intro p hp q hq heq
    exact decreasingStep_injective_of_crossing φ hφ a d t
      (hS p hp).1 (hS q hq).1 (hS p hp).2.1 (hS q hq).2.1
      (congrArg Prod.fst heq) (congrArg Prod.snd heq)
  calc
    S.encard ≤ ((Finset.Icc low high : Set ℤ) ×ˢ
        (Finset.Icc low high : Set ℤ)).encard := Set.encard_le_encard_of_injOn hmap hinj
    _ = _ := by simp only [Set.encard_prod, Set.encard_coe_eq_coe_finsetCard, Int.card_Icc, pow_two]

/-- Decreasing steps in the upper or lower central band of width `H` (the proof of Lemma 3.3 [`lem:straight-tube`]).
The carrier is common-direction midpoint indices of the honeycomb, not a new tiling. -/
def rowBandSteps (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (J : StraightRow) (H : ℕ) (upper : Bool) : Set HexCoord :=
  {p | ActiveMidpoint φ J.orientation J.direction p ∧
    rowTime J.orientation J.direction J.pathStart ≤ rowTime J.orientation J.direction p ∧
    rowTime J.orientation J.direction p <
      rowTime J.orientation J.direction J.pathStart + J.length ∧
    (if upper then
      rowLevel J.orientation J.direction J.pathStart < rowLevel J.orientation J.direction p ∧
      rowLevel J.orientation J.direction p ≤ rowLevel J.orientation J.direction J.pathStart + H
    else
      rowLevel J.orientation J.direction J.pathStart - H ≤ rowLevel J.orientation J.direction p ∧
      rowLevel J.orientation J.direction p < rowLevel J.orientation J.direction J.pathStart) ∧
    rowLevel J.orientation J.direction (midpointPermutation φ hφ J.orientation J.direction p) =
      rowLevel J.orientation J.direction p - 1}

/-- The upper central band has at most `H²` exceptional steps, independently of the row length. -/
theorem rowBandSteps_upper_encard (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (J : StraightRow) (hJ : (J.tiles : Set _) ⊆ φ)
    (H : ℕ) : (rowBandSteps φ hφ J H true).encard ≤ (H : ℕ∞) ^ 2 := by
  let t := rowTime J.orientation J.direction J.pathStart + J.length
  have h := decreasingSteps_encard_le_of_crossing_bounds φ hφ J.orientation J.direction
    (rowBandSteps φ hφ J H true) t
    (rowLevel J.orientation J.direction J.pathStart + 1)
    (rowLevel J.orientation J.direction J.pathStart + H) ?_
  · simpa [Int.toNat_natCast] using h
  intro p hp
  obtain ⟨hp, ht0, ht1, hl, hb⟩ := hp
  simp only [Bool.true_eq, ↓reduceIte] at hl
  have hlower := J.crossing_above φ hφ hJ p hp ht0 ht1 hl.1 t ⟨by dsimp [t]; omega, le_rfl⟩
  have hupper := midpointPath_level_antitone φ hφ J.orientation J.direction p hp
    (show (0 : ℤ) ≤ t - rowTime J.orientation J.direction p by dsimp [t]; omega)
  dsimp only at hupper
  rw [midpointPath_zero] at hupper
  change rowLevel J.orientation J.direction (midpointAtTime φ hφ J.orientation J.direction p t) ≤
    rowLevel J.orientation J.direction p at hupper
  exact ⟨hp, hb, ⟨by omega, hl.2⟩, ⟨by omega, by omega⟩⟩

/-- The lower central band has at most `H²` exceptional steps, by crossing the left boundary. -/
theorem rowBandSteps_lower_encard (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (J : StraightRow) (hJ : (J.tiles : Set _) ⊆ φ)
    (H : ℕ) : (rowBandSteps φ hφ J H false).encard ≤ (H : ℕ∞) ^ 2 := by
  let t := rowTime J.orientation J.direction J.pathStart
  have h := decreasingSteps_encard_le_of_crossing_bounds φ hφ J.orientation J.direction
    (rowBandSteps φ hφ J H false) t
    (rowLevel J.orientation J.direction J.pathStart - H)
    (rowLevel J.orientation J.direction J.pathStart - 1) ?_
  · simpa [Int.toNat_natCast] using h
  intro p hp
  obtain ⟨hp, ht0, ht1, hl, hb⟩ := hp
  simp only [Bool.false_eq_true, ↓reduceIte] at hl
  have hupper := J.crossing_below φ hφ hJ p hp ht0 ht1 hl.2 t ⟨le_rfl, by dsimp [t]; omega⟩
  have hlower := midpointPath_level_antitone φ hφ J.orientation J.direction p hp
    (show t - rowTime J.orientation J.direction p ≤ (0 : ℤ) by dsimp [t]; omega)
  dsimp only at hlower
  rw [midpointPath_zero] at hlower
  change rowLevel J.orientation J.direction p ≤
    rowLevel J.orientation J.direction (midpointAtTime φ hφ J.orientation J.direction p t) at hlower
  exact ⟨hp, hb, ⟨hl.1, by omega⟩, ⟨by omega, by omega⟩⟩

/-- A rectangle in the integer midpoint coordinates contains at most the product of its side
counts. This also proves finiteness, rather than assigning a finite count to an infinite set. -/
theorem midpointRectangle_encard (a : Fin 3) (d : Fin 2) (u₀ u₁ q₀ q₁ : ℤ) :
    {p : HexCoord | rowTime a d p ∈ Set.Icc u₀ u₁ ∧
      rowLevel a d p ∈ Set.Icc q₀ q₁}.encard ≤
      (((u₁ + 1 - u₀).toNat * (q₁ + 1 - q₀).toNat : ℕ) : ℕ∞) := by
  have hmap : Set.MapsTo (fun p => (rowTime a d p, rowLevel a d p))
      {p : HexCoord | rowTime a d p ∈ Set.Icc u₀ u₁ ∧ rowLevel a d p ∈ Set.Icc q₀ q₁}
      ((Finset.Icc u₀ u₁ : Set ℤ) ×ˢ (Finset.Icc q₀ q₁ : Set ℤ)) := by
    intro p hp
    simpa only [Set.mem_prod, Finset.mem_coe, Finset.mem_Icc, Set.mem_Icc, Set.mem_setOf_eq] using hp
  exact (Set.encard_le_encard_of_injOn hmap (rowCoordinates_injective a d).injOn).trans_eq
    (by simp only [Set.encard_prod, Set.encard_coe_eq_coe_finsetCard, Int.card_Icc,
      Nat.cast_mul])

/-- No exceptional step lies on the row itself during its central time interval. -/
theorem StraightRow.no_decreasing_on_axis (J : StraightRow)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (hJ : (J.tiles : Set _) ⊆ φ) (p : HexCoord)
    (ht0 : rowTime J.orientation J.direction J.pathStart ≤ rowTime J.orientation J.direction p)
    (ht1 : rowTime J.orientation J.direction p <
      rowTime J.orientation J.direction J.pathStart + J.length)
    (hl : rowLevel J.orientation J.direction p = rowLevel J.orientation J.direction J.pathStart) :
    rowLevel J.orientation J.direction (midpointPermutation φ hφ J.orientation J.direction p) =
      rowLevel J.orientation J.direction p := by
  let n := (rowTime J.orientation J.direction p -
    rowTime J.orientation J.direction J.pathStart).toNat
  have hn : (n : ℤ) = rowTime J.orientation J.direction p -
      rowTime J.orientation J.direction J.pathStart := Int.toNat_of_nonneg (by omega)
  have hnlt : n < J.length := by omega
  have heq : p = J.pathStart + n • rowStep J.orientation J.direction := by
    apply rowCoordinates_injective J.orientation J.direction
    apply Prod.ext
    · change rowTime J.orientation J.direction p =
        rowTime J.orientation J.direction (J.pathStart + n • rowStep J.orientation J.direction)
      rw [(J.midpoint_coordinates n).1]
      omega
    · change rowLevel J.orientation J.direction p =
        rowLevel J.orientation J.direction (J.pathStart + n • rowStep J.orientation J.direction)
      rw [(J.midpoint_coordinates n).2, hl]
  rw [heq, J.midpoint_step φ hφ hJ n hnlt,
    (J.midpoint_coordinates (n + 1)).2, (J.midpoint_coordinates n).2]

/-- The enlarged rectangle containing a tube, before restricting to exceptional steps.
Width `H` includes any fixed enlargement caused by taking tiling closure, the proof of Lemma 3.3 [`lem:straight-tube`]. -/
def rowWindow (J : StraightRow) (H : ℕ) : Set HexCoord :=
  {p | rowTime J.orientation J.direction p ∈ Set.Icc
      (rowTime J.orientation J.direction J.pathStart - H)
      (rowTime J.orientation J.direction J.pathStart + J.length + H) ∧
    rowLevel J.orientation J.direction p ∈ Set.Icc
      (rowLevel J.orientation J.direction J.pathStart - H)
      (rowLevel J.orientation J.direction J.pathStart + H)}

/-- All decreasing steps in the widened rectangle, including its two end pieces. -/
def rowWindowSteps (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (J : StraightRow) (H : ℕ) : Set HexCoord :=
  {p ∈ rowWindow J H | ActiveMidpoint φ J.orientation J.direction p ∧
    rowLevel J.orientation J.direction (midpointPermutation φ hφ J.orientation J.direction p) =
      rowLevel J.orientation J.direction p - 1}

/-- The central bands and both end pieces contain at most `8(H+1)²` decreasing steps,
uniformly in the tiling and row length. -/
theorem rowWindowSteps_encard (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (J : StraightRow) (hJ : (J.tiles : Set _) ⊆ φ)
    (H : ℕ) : (rowWindowSteps φ hφ J H).encard ≤ (8 * (H + 1) ^ 2 : ℕ) := by
  let u := rowTime J.orientation J.direction J.pathStart
  let q := rowLevel J.orientation J.direction J.pathStart
  let leftEnd : Set HexCoord := {p | rowTime J.orientation J.direction p ∈
    Set.Icc (u - H) (u - 1) ∧ rowLevel J.orientation J.direction p ∈ Set.Icc (q - H) (q + H)}
  let rightEnd : Set HexCoord := {p | rowTime J.orientation J.direction p ∈
    Set.Icc (u + J.length) (u + J.length + H) ∧
      rowLevel J.orientation J.direction p ∈ Set.Icc (q - H) (q + H)}
  have hwidth : q + (H : ℤ) + 1 - (q - H) = ((2 * H + 1 : ℕ) : ℤ) := by omega
  have hwidthLeft : u - 1 + 1 - (u - H) = (H : ℤ) := by omega
  have hwidthRight : u + (J.length : ℤ) + H + 1 - (u + J.length) = ((H + 1 : ℕ) : ℤ) := by omega
  have hleft : leftEnd.encard ≤ (H * (2 * H + 1) : ℕ) := by
    simpa only [hwidth, hwidthLeft, Int.toNat_natCast, Nat.cast_mul] using
      midpointRectangle_encard J.orientation J.direction (u - H) (u - 1) (q - H) (q + H)
  have hright : rightEnd.encard ≤ ((H + 1) * (2 * H + 1) : ℕ) := by
    simpa only [hwidth, hwidthRight, Int.toNat_natCast, Nat.cast_mul] using
      midpointRectangle_encard J.orientation J.direction (u + J.length)
        (u + J.length + H) (q - H) (q + H)
  have hsub : rowWindowSteps φ hφ J H ⊆
      (leftEnd ∪ rightEnd) ∪ (rowBandSteps φ hφ J H true ∪ rowBandSteps φ hφ J H false) := by
    intro p hp
    obtain ⟨⟨huw, hqw⟩, hactive, hb⟩ := hp
    by_cases hleft : rowTime J.orientation J.direction p < u
    · exact Or.inl (Or.inl ⟨⟨huw.1, by omega⟩, hqw⟩)
    by_cases hright : u + J.length ≤ rowTime J.orientation J.direction p
    · exact Or.inl (Or.inr ⟨⟨hright, huw.2⟩, hqw⟩)
    have ht0 : u ≤ rowTime J.orientation J.direction p := by omega
    have ht1 : rowTime J.orientation J.direction p < u + J.length := by omega
    by_cases hl : q < rowLevel J.orientation J.direction p
    · exact Or.inr (Or.inl ⟨hactive, ht0, ht1, ⟨hl, hqw.2⟩, hb⟩)
    have hne : rowLevel J.orientation J.direction p ≠ q := by
      intro heq
      have haxis := J.no_decreasing_on_axis φ hφ hJ p ht0 ht1 heq
      omega
    exact Or.inr (Or.inr ⟨hactive, ht0, ht1, ⟨hqw.1, by omega⟩, hb⟩)
  calc
    (rowWindowSteps φ hφ J H).encard ≤
        ((leftEnd ∪ rightEnd) ∪ (rowBandSteps φ hφ J H true ∪
          rowBandSteps φ hφ J H false)).encard := Set.encard_mono hsub
    _ ≤ (leftEnd.encard + rightEnd.encard) +
        ((rowBandSteps φ hφ J H true).encard + (rowBandSteps φ hφ J H false).encard) :=
      (Set.encard_union_le _ _).trans
        (add_le_add (Set.encard_union_le _ _) (Set.encard_union_le _ _))
    _ ≤ ((H * (2 * H + 1) : ℕ) : ℕ∞) + ((H + 1) * (2 * H + 1) : ℕ) +
        ((H : ℕ∞) ^ 2 + (H : ℕ∞) ^ 2) :=
      add_le_add (add_le_add hleft hright)
        (add_le_add (rowBandSteps_upper_encard φ hφ J hJ H)
          (rowBandSteps_lower_encard φ hφ J hJ H))
    _ ≤ (8 * (H + 1) ^ 2 : ℕ) := by
      exact_mod_cast (show H * (2 * H + 1) + (H + 1) * (2 * H + 1) +
        (H ^ 2 + H ^ 2) ≤ 8 * (H + 1) ^ 2 by nlinarith)

end TiltedIsing.Impl.Lozenge

end
