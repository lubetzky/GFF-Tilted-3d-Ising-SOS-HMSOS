-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFatTransformationCarrier
public import TiltedIsing.Impl.Lozenge.GeometryTorusCutCoordinates
public import TiltedIsing.Impl.Lozenge.TorusMeasure

import Mathlib.Tactic

/-! # Embedded local balls on bounded-shape RG tori

The radius-`R` balls in `rgIsFatTorus` are locally planar once their
diameter is below the period systole. The bounded-shape estimate is proved
from the actual period basis and its inverse, rather than assumed as a
chart property. -/

public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge

/-- The integer period vector with coordinates `(m,n)` in the prescribed
period basis of a general RG torus. -/
def rgPeriodVector (B : RGPeriodBasis) (m n : ℤ) : HexCoord :=
  (m * B.a + n * B.b, m * B.c + n * B.d)

/-- Every member of `rgPeriodLattice` is an integer combination of the two
specified columns of its basis. -/
theorem rgPeriodLattice_mem_integerCoordinates (B : RGPeriodBasis)
    (v : HexCoord) (hv : v ∈ rgPeriodLattice B) :
    ∃ m n : ℤ, v = rgPeriodVector B m n := by
  change v ∈ AddSubgroup.closure
    (Set.range fun i : Fin 2 => if i = 0 then (B.a, B.c) else (B.b, B.d)) at hv
  induction hv using AddSubgroup.closure_induction with
  | mem z hz =>
      obtain ⟨i, hi⟩ := hz
      fin_cases i
      · exact ⟨1, 0, by simpa [rgPeriodVector] using hi.symm⟩
      · exact ⟨0, 1, by simpa [rgPeriodVector] using hi.symm⟩
  | zero =>
      exact ⟨0, 0, by apply Prod.ext <;> simp [rgPeriodVector]⟩
  | add x y hx hy ihx ihy =>
      obtain ⟨m, n, hxv⟩ := ihx
      obtain ⟨u, v, hyv⟩ := ihy
      refine ⟨m + u, n + v, ?_⟩
      rw [hxv, hyv]
      apply Prod.ext <;> dsimp [rgPeriodVector] <;> ring
  | neg x hx ih =>
      obtain ⟨m, n, hxv⟩ := ih
      refine ⟨-m, -n, ?_⟩
      rw [hxv]
      apply Prod.ext <;> dsimp [rgPeriodVector] <;> ring

/-- The inverse period coordinates of an integer period are integers. -/
theorem rgPeriodCoordinates_integer (B : RGPeriodBasis) (v : HexCoord)
    (hv : v ∈ rgPeriodLattice B) :
    ∃ m n : ℤ, torusCutCoordinates B (realHex v) = ((m : ℝ), (n : ℝ)) := by
  obtain ⟨m, n, rfl⟩ := rgPeriodLattice_mem_integerCoordinates B v hv
  refine ⟨m, n, ?_⟩
  apply Prod.ext
  · dsimp [torusCutCoordinates, realHex, rgPeriodVector]
    push_cast
    linear_combination (m : ℝ) * B.right₁₁ + (n : ℝ) * B.right₁₂
  · dsimp [torusCutCoordinates, realHex, rgPeriodVector]
    push_cast
    linear_combination (m : ℝ) * B.right₂₁ + (n : ℝ) * B.right₂₂

/-- Every nonzero period on a torus with shape norm at most `H` has
diagonal length at least `scale/(3H)`. -/
theorem rgPeriodDistance_lower_of_shape (T : RGTorusShape) (H : ℝ)
    (hH : 0 < H) (hshape : rgTorusShapeNorm T ≤ H)
    (v : HexCoord) (hv : v ∈ rgPeriodLattice T.basis) (hv0 : v ≠ 0) :
    (T.scale : ℝ) / (3 * H) ≤ periodDistance true (realHex v) 0 := by
  obtain ⟨m, n, hcoords⟩ := rgPeriodCoordinates_integer T.basis v hv
  have hscale : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  obtain ⟨hi₁, hi₂, hi₃, hi₄⟩ :=
    torusCut_inverse_bounds T H hshape
  have hcoord :
      (T.basis.i₁₁ * (v.1 : ℝ) + T.basis.i₁₂ * (v.2 : ℝ),
       T.basis.i₂₁ * (v.1 : ℝ) + T.basis.i₂₂ * (v.2 : ℝ)) =
        ((m : ℝ), (n : ℝ)) := by
    simpa [torusCutCoordinates, realHex] using hcoords
  have hlin₁ : |(m : ℝ)| ≤ H / (T.scale : ℝ) *
      (|(v.1 : ℝ)| + |(v.2 : ℝ)|) := by
    have htriangle := abs_add_le
      (T.basis.i₁₁ * (v.1 : ℝ)) (T.basis.i₁₂ * (v.2 : ℝ))
    have hmEq : T.basis.i₁₁ * (v.1 : ℝ) + T.basis.i₁₂ * (v.2 : ℝ) = (m : ℝ) :=
      congrArg Prod.fst hcoord
    rw [hmEq] at htriangle
    simp only [abs_mul] at htriangle
    have h₁ := mul_le_mul_of_nonneg_right hi₁ (abs_nonneg (v.1 : ℝ))
    have h₂ := mul_le_mul_of_nonneg_right hi₂ (abs_nonneg (v.2 : ℝ))
    nlinarith [htriangle, h₁, h₂]
  have hlin₂ : |(n : ℝ)| ≤ H / (T.scale : ℝ) *
      (|(v.1 : ℝ)| + |(v.2 : ℝ)|) := by
    have htriangle := abs_add_le
      (T.basis.i₂₁ * (v.1 : ℝ)) (T.basis.i₂₂ * (v.2 : ℝ))
    have hnEq : T.basis.i₂₁ * (v.1 : ℝ) + T.basis.i₂₂ * (v.2 : ℝ) = (n : ℝ) :=
      congrArg Prod.snd hcoord
    rw [hnEq] at htriangle
    simp only [abs_mul] at htriangle
    have h₁ := mul_le_mul_of_nonneg_right hi₃ (abs_nonneg (v.1 : ℝ))
    have h₂ := mul_le_mul_of_nonneg_right hi₄ (abs_nonneg (v.2 : ℝ))
    nlinarith [htriangle, h₁, h₂]
  have hmn : m ≠ 0 ∨ n ≠ 0 := by
    by_contra h
    push Not at h
    have hzero :
        T.basis.i₁₁ * (v.1 : ℝ) + T.basis.i₁₂ * (v.2 : ℝ) = 0 ∧
        T.basis.i₂₁ * (v.1 : ℝ) + T.basis.i₂₂ * (v.2 : ℝ) = 0 := by
      constructor
      · have hh := congrArg Prod.fst hcoord
        simpa [h.1] using hh
      · have hh := congrArg Prod.snd hcoord
        simpa [h.2] using hh
    have hrec₁ : (v.1 : ℝ) =
        (T.basis.a : ℝ) * (T.basis.i₁₁ * (v.1 : ℝ) + T.basis.i₁₂ * (v.2 : ℝ)) +
        (T.basis.b : ℝ) * (T.basis.i₂₁ * (v.1 : ℝ) + T.basis.i₂₂ * (v.2 : ℝ)) := by
      symm
      calc
        _ = (((T.basis.a : ℝ) * T.basis.i₁₁ +
              (T.basis.b : ℝ) * T.basis.i₂₁) * (v.1 : ℝ)) +
            (((T.basis.a : ℝ) * T.basis.i₁₂ +
              (T.basis.b : ℝ) * T.basis.i₂₂) * (v.2 : ℝ)) := by ring
        _ = (v.1 : ℝ) := by rw [T.basis.left₁₁, T.basis.left₁₂]; ring
    have hrec₂ : (v.2 : ℝ) =
        (T.basis.c : ℝ) * (T.basis.i₁₁ * (v.1 : ℝ) + T.basis.i₁₂ * (v.2 : ℝ)) +
        (T.basis.d : ℝ) * (T.basis.i₂₁ * (v.1 : ℝ) + T.basis.i₂₂ * (v.2 : ℝ)) := by
      symm
      calc
        _ = (((T.basis.c : ℝ) * T.basis.i₁₁ +
              (T.basis.d : ℝ) * T.basis.i₂₁) * (v.1 : ℝ)) +
            (((T.basis.c : ℝ) * T.basis.i₁₂ +
              (T.basis.d : ℝ) * T.basis.i₂₂) * (v.2 : ℝ)) := by ring
        _ = (v.2 : ℝ) := by rw [T.basis.left₂₁, T.basis.left₂₂]; ring
    have hv₁ : (v.1 : ℝ) = 0 := by
      rw [hrec₁, hzero.1, hzero.2]
      ring
    have hv₂ : (v.2 : ℝ) = 0 := by
      rw [hrec₂, hzero.1, hzero.2]
      ring
    apply hv0
    apply Prod.ext
    · exact_mod_cast hv₁
    · exact_mod_cast hv₂
  have hlarge : (1 : ℝ) ≤ H / (T.scale : ℝ) *
      (|(v.1 : ℝ)| + |(v.2 : ℝ)|) := by
    rcases hmn with hm | hn
    · have hInt : (1 : ℤ) ≤ |m| := by
        rcases lt_or_gt_of_ne hm with hneg | hpos
        · rw [abs_of_neg hneg]
          omega
        · rw [abs_of_pos hpos]
          omega
      have hReal : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hInt
      exact hReal.trans hlin₁
    · have hInt : (1 : ℤ) ≤ |n| := by
        rcases lt_or_gt_of_ne hn with hneg | hpos
        · rw [abs_of_neg hneg]
          omega
        · rw [abs_of_pos hpos]
          omega
      have hReal : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast hInt
      exact hReal.trans hlin₂
  have hmul : (T.scale : ℝ) ≤ H *
      (|(v.1 : ℝ)| + |(v.2 : ℝ)|) := by
    have hmul' := mul_le_mul_of_nonneg_right hlarge hscale.le
    have heq : H / (T.scale : ℝ) *
        (|(v.1 : ℝ)| + |(v.2 : ℝ)|) * (T.scale : ℝ) =
        H * (|(v.1 : ℝ)| + |(v.2 : ℝ)|) := by
      field_simp [ne_of_gt hscale]
    rw [heq] at hmul'
    simpa only [one_mul] using hmul'
  have hlength : (T.scale : ℝ) / H ≤ |(v.1 : ℝ)| + |(v.2 : ℝ)| :=
    (div_le_iff₀ hH).2 (by nlinarith [hmul])
  have hdist' := (periodDistance_comparison true (realHex v) 0).1
  have hlength' : (T.scale : ℝ) / (3 * H) ≤
      coordinateLength (realHex v - 0) / 3 := by
    have hlength'' : (T.scale : ℝ) / H ≤ coordinateLength (realHex v - 0) := by
      simpa [coordinateLength, realHex] using hlength
    have hmul := mul_le_mul_of_nonneg_right hlength''
      (show 0 ≤ (1 : ℝ) / 3 by norm_num)
    have hleft : (T.scale : ℝ) / (3 * H) = ((T.scale : ℝ) / H) * (1 / 3) := by
      field_simp [ne_of_gt hH]
    have hright : coordinateLength (realHex v - 0) / 3 =
        coordinateLength (realHex v - 0) * (1 / 3) := by ring
    rw [hleft, hright]
    exact hmul
  exact hlength'.trans hdist'

/-- The covering projection of an RG torus is injective on every closed
ball whose doubled radius is less than the bounded-shape systole. -/
theorem rgTorusProjection_injOn_ball (T : RGTorusShape) (H r : ℝ)
    (hH : 0 < H) (hshape : rgTorusShapeNorm T ≤ H)
    (hr : 2 * r < (T.scale : ℝ) / (3 * H)) (center : DiagonalPoint) :
    Set.InjOn (rgTorusProjection T)
      {p : DiagonalPoint | periodDistance true p center ≤ r} := by
  intro p hp q hq heq
  change (QuotientAddGroup.mk p : RGTorusPlane T) =
    QuotientAddGroup.mk q at heq
  have hperiod : p - q ∈ (rgPeriodLattice T.basis).map realHexHom :=
    QuotientAddGroup.eq_iff_sub_mem.mp heq
  obtain ⟨v, hv, hvmap⟩ := AddSubgroup.mem_map.mp hperiod
  have hvreal : realHex v = p - q := by simpa [realHexHom] using hvmap
  by_contra hpq
  have hv0 : v ≠ 0 := by
    intro hvz
    apply hpq
    have hpqv : p - q = (0, 0) := by simpa [hvz, realHex] using hvreal.symm
    have hpq₁ : p.1 - q.1 = 0 := by
      have h := congrArg Prod.fst hpqv
      simpa using h
    have hpq₂ : p.2 - q.2 = 0 := by
      have h := congrArg Prod.snd hpqv
      simpa using h
    exact Prod.ext (sub_eq_zero.mp hpq₁) (sub_eq_zero.mp hpq₂)
  have hlower := rgPeriodDistance_lower_of_shape T H hH hshape v hv hv0
  have hdist : periodDistance true (realHex v) 0 = periodDistance true p q := by
    rw [hvreal]
    simp [periodDistance, triangularDistanceSq]
  have htri := dist_triangle (diagonalEuclideanEquiv p)
    (diagonalEuclideanEquiv center) (diagonalEuclideanEquiv q)
  have hup : periodDistance true p q ≤ 2 * r := by
    change periodDistance true p center ≤ r at hp
    change periodDistance true q center ≤ r at hq
    have hpc : dist (diagonalEuclideanEquiv p) (diagonalEuclideanEquiv center) ≤ r := by
      simpa [periodDistance_eq_orthonormal_dist] using hp
    have hqc : dist (diagonalEuclideanEquiv center) (diagonalEuclideanEquiv q) ≤ r := by
      simpa [periodDistance_eq_orthonormal_dist, dist_comm] using hq
    rw [periodDistance_eq_orthonormal_dist]
    calc
      dist (diagonalEuclideanEquiv p) (diagonalEuclideanEquiv q) ≤
          dist (diagonalEuclideanEquiv p) (diagonalEuclideanEquiv center) +
            dist (diagonalEuclideanEquiv center) (diagonalEuclideanEquiv q) := htri
      _ ≤ r + r := add_le_add hpc hqc
      _ = 2 * r := by ring
  rw [hdist] at hlower
  exact (not_lt_of_ge hlower) (lt_of_le_of_lt hup hr)

/-- Equivalent quotient triangles have centers differing by a period of
the continuous torus, so their projected centers agree. -/
theorem rgTorusProjection_triangleCenter_eq_of_quotientHex_eq
    (T : RGTorusShape) (v w : HexVertex)
    (hvw : quotientHex (rgPeriodLattice T.basis) v =
      quotientHex (rgPeriodLattice T.basis) w) :
    rgTorusProjection T (triangleCenter v) =
      rgTorusProjection T (triangleCenter w) := by
  obtain ⟨hp, hcolor⟩ := (quotientHex_eq_iff _ _ _).mp hvw
  have hcenter : triangleCenter v = triangleCenter w + realHex (v.1 - w.1) := by
    simp only [triangleCenter, hcolor]
    ext <;> simp [latticePoint, realHex] <;> split_ifs <;> simp <;> ring
  have hsub : triangleCenter v - triangleCenter w = realHex (v.1 - w.1) := by
    calc
      triangleCenter v - triangleCenter w =
          (triangleCenter w + realHex (v.1 - w.1)) - triangleCenter w := by rw [hcenter]
      _ = realHex (v.1 - w.1) := by abel
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  change triangleCenter v - triangleCenter w ∈
    (rgPeriodLattice T.basis).map realHexHom
  rw [hsub]
  exact AddSubgroup.mem_map.mpr ⟨v.1 - w.1, hp, rfl⟩

/-- The small-ball chart separates quotient triangle representatives by
their actual torus classes. This is the discrete local-chart statement used
when lifting the edge support of a fat torus pattern. -/
theorem rgTorusChart_triangle_injective (T : RGTorusShape) (H r : ℝ)
    (hH : 0 < H) (hshape : rgTorusShapeNorm T ≤ H)
    (hr : 2 * r < (T.scale : ℝ) / (3 * H)) (center : DiagonalPoint)
    (v w : HexVertex)
    (hv : periodDistance true (triangleCenter v) center ≤ r)
    (hw : periodDistance true (triangleCenter w) center ≤ r)
    (hproj : rgTorusProjection T (triangleCenter v) =
      rgTorusProjection T (triangleCenter w)) : v = w := by
  have hcenters := rgTorusProjection_injOn_ball T H r hH hshape hr center
    hv hw hproj
  rcases v with ⟨v,b⟩
  rcases w with ⟨w,c⟩
  have hfst := congrArg Prod.fst hcenters
  have hsnd := congrArg Prod.snd hcenters
  cases b <;> cases c
  · simp [triangleCenter, latticePoint] at hfst hsnd
    exact congrArg (fun p : HexCoord => (p, false)) (Prod.ext hfst hsnd)
  · simp [triangleCenter, latticePoint] at hfst
    have hreal : (3 : ℝ) * ((v.1 : ℝ) - w.1) = 1 := by linarith
    have hint : 3 * (v.1 - w.1) = 1 := by exact_mod_cast hreal
    omega
  · simp [triangleCenter, latticePoint] at hfst
    have hreal : (3 : ℝ) * ((v.1 : ℝ) - w.1) = -1 := by linarith
    have hint : 3 * (v.1 - w.1) = -1 := by exact_mod_cast hreal
    omega
  · simp [triangleCenter, latticePoint] at hfst hsnd
    exact congrArg (fun p : HexCoord => (p, true)) (Prod.ext hfst hsnd)

/-- Equivalent torus triangles whose lifted centers lie in one small chart
are the same planar triangle. -/
theorem rgTorusChart_quotientHex_injective (T : RGTorusShape) (H r : ℝ)
    (hH : 0 < H) (hshape : rgTorusShapeNorm T ≤ H)
    (hr : 2 * r < (T.scale : ℝ) / (3 * H)) (center : DiagonalPoint)
    (v w : HexVertex)
    (hv : periodDistance true (triangleCenter v) center ≤ r)
    (hw : periodDistance true (triangleCenter w) center ≤ r)
    (hvw : quotientHex (rgPeriodLattice T.basis) v =
      quotientHex (rgPeriodLattice T.basis) w) : v = w := by
  apply rgTorusChart_triangle_injective T H r hH hshape hr center v w hv hw
  exact rgTorusProjection_triangleCenter_eq_of_quotientHex_eq T v w hvw

end TiltedIsing.Impl.RG

end

/-!
## Statements

### `rgPeriodLattice_mem_integerCoordinates`

```lean
theorem rgPeriodLattice_mem_integerCoordinates (B : RGPeriodBasis)
    (v : HexCoord) (hv : v ∈ rgPeriodLattice B) :
    ∃ m n : ℤ, v = rgPeriodVector B m n
```

* Period basis: `B`.
* Period-lattice membership: `hv`.
* Integer coordinates and exact vector representation: the existential and equality.

### `rgPeriodCoordinates_integer`

```lean
theorem rgPeriodCoordinates_integer (B : RGPeriodBasis) (v : HexCoord)
    (hv : v ∈ rgPeriodLattice B) :
    ∃ m n : ℤ, torusCutCoordinates B (realHex v) = ((m : ℝ), (n : ℝ))
```

* Period basis and lattice vector: `B`, `v`, and `hv`.
* Integer inverse coordinates: `m`, `n` and the displayed equality.

### `rgPeriodDistance_lower_of_shape`

```lean
theorem rgPeriodDistance_lower_of_shape (T : RGTorusShape) (H : ℝ)
    (hH : 0 < H) (hshape : rgTorusShapeNorm T ≤ H)
    (v : HexCoord) (hv : v ∈ rgPeriodLattice T.basis) (hv0 : v ≠ 0) :
    (T.scale : ℝ) / (3 * H) ≤ periodDistance true (realHex v) 0
```

* Torus and bounded-shape constant: `T`, `H`, `hH`, `hshape`.
* Nonzero period vector: `v`, `hv`, `hv0`.
* Systole lower bound: the conclusion.

### `rgTorusProjection_injOn_ball`

```lean
theorem rgTorusProjection_injOn_ball (T : RGTorusShape) (H r : ℝ)
    (hH : 0 < H) (hshape : rgTorusShapeNorm T ≤ H)
    (hr : 2 * r < (T.scale : ℝ) / (3 * H)) (center : DiagonalPoint) :
    Set.InjOn (rgTorusProjection T)
      {p : DiagonalPoint | periodDistance true p center ≤ r}
```

* Torus chart: `T`, with the shape estimate `H`, `hH`, and `hshape`.
* Small-ball regime: `r` and `hr`.
* Ball center: `center`.
* Local injectivity of the quotient projection: the conclusion.

### `rgTorusProjection_triangleCenter_eq_of_quotientHex_eq`

```lean
theorem rgTorusProjection_triangleCenter_eq_of_quotientHex_eq
    (T : RGTorusShape) (v w : HexVertex)
    (hvw : quotientHex (rgPeriodLattice T.basis) v =
      quotientHex (rgPeriodLattice T.basis) w) :
    rgTorusProjection T (triangleCenter v) =
      rgTorusProjection T (triangleCenter w)
```

* Quotient torus and triangle representatives: `T`, `v`, and `w`.
* Equal quotient classes: `hvw`; the proof uses the period-lattice difference and the centroid translation formula.
* Projected centroid equality: the conclusion.

### `rgTorusChart_triangle_injective`

```lean
theorem rgTorusChart_triangle_injective (T : RGTorusShape) (H r : ℝ)
    (hH : 0 < H) (hshape : rgTorusShapeNorm T ≤ H)
    (hr : 2 * r < (T.scale : ℝ) / (3 * H)) (center : DiagonalPoint)
    (v w : HexVertex)
    (hv : periodDistance true (triangleCenter v) center ≤ r)
    (hw : periodDistance true (triangleCenter w) center ≤ r)
    (hproj : rgTorusProjection T (triangleCenter v) =
      rgTorusProjection T (triangleCenter w)) : v = w
```

* Bounded-shape chart and systole margin: `T`, `H`, `hH`, `hshape`, and `hr`.
* Local center and two triangle representatives: `center`, `v`, `w`, `hv`, and `hw`.
* Equality after projection: `hproj`.
* Equality of the planar triangle representatives: the conclusion.

### `rgTorusChart_quotientHex_injective`

```lean
theorem rgTorusChart_quotientHex_injective (T : RGTorusShape) (H r : ℝ)
    (hH : 0 < H) (hshape : rgTorusShapeNorm T ≤ H)
    (hr : 2 * r < (T.scale : ℝ) / (3 * H)) (center : DiagonalPoint)
    (v w : HexVertex)
    (hv : periodDistance true (triangleCenter v) center ≤ r)
    (hw : periodDistance true (triangleCenter w) center ≤ r)
    (hvw : quotientHex (rgPeriodLattice T.basis) v =
      quotientHex (rgPeriodLattice T.basis) w) : v = w
```

* Bounded-shape chart and systole margin: `T`, `H`, `hH`, `hshape`, and `hr`.
* Local center and two triangle representatives: `center`, `v`, `w`, `hv`, and `hw`.
* Equal quotient triangle classes: `hvw`.
* Unique representative within the local chart: the conclusion.
-/
