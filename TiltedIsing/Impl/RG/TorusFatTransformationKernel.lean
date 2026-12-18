-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepSiteMode
public import TiltedIsing.External.Defs.PlaneEdgeWeight
public import TiltedIsing.Impl.RG.FatPatternPressure

/-! # Local gauge for torus edge twists

This records the flat-phase part of the local kernel comparison in
`lem:torus-entropy-patches` (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). The gauge is defined on the
planar lift, so it does not assert a global gauge on the quotient torus.
The quotient edge-kernel carrier uses the normalized twist of
`TorusFirstStepSiteMode`, with orientation 2 as its zero displacement, and
its local chart restriction is identified with the actual Berezin mode
matrix.
-/

public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Dimers

/-- The lifted vertex gauge associated with the normalized orientation phases
in mode coordinates (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). Orientation 2 is the zero displacement;
the coordinate generators carry the normalized phases for orientations 1
and 0 respectively. -/
@[expose] noncomputable def rgTorusLocalTwistGauge (y : Fin 3 → ℂ) (p : HexCoord) : ℂ :=
  (torusFirstStepModeGauge y * y 1) ^ p.1 * torusFirstStepModeGauge y ^ p.2

/-- Across a lifted honeycomb edge, the ratio of the vertex gauges is
the mode-normalized orientation phase. The two nontrivial phases are the
characters of the two independent mode-coordinate displacements. -/
theorem rgTorusLocalTwistGauge_step (y : Fin 3 → ℂ) (p : HexCoord)
    (hy0 : y 0 = 1) (hy1 : y 1 ≠ 0) (hy2 : ‖y 2‖ = 1) (d : Fin 3) :
    rgTorusLocalTwistGauge y
        (p + torusFirstStepModeCoordinates
          (honeycombOffset d - honeycombOffset 2)) =
      rgTorusLocalTwistGauge y p * (torusFirstStepModeGauge y * y d) := by
  have hg : torusFirstStepModeGauge y ≠ 0 := by
    rw [torusFirstStepModeGauge]
    exact Complex.exp_ne_zero _
  have hgy1 : torusFirstStepModeGauge y * y 1 ≠ 0 := mul_ne_zero hg hy1
  have hphase : torusFirstStepModeGauge y * y 2 = 1 := by
    have harg := Complex.norm_mul_exp_arg_mul_I (y 2)
    rw [hy2] at harg
    have hunit : Complex.exp (Complex.I * ((y 2).arg : ℂ)) = y 2 := by
      calc
        Complex.exp (Complex.I * ((y 2).arg : ℂ)) =
            Complex.exp (((y 2).arg : ℂ) * Complex.I) := by congr 1; ring
        _ = y 2 := by simpa [hy2] using harg
    calc
      torusFirstStepModeGauge y * y 2 =
          Complex.exp (Complex.I * (-(y 2).arg : ℂ)) *
            Complex.exp (Complex.I * ((y 2).arg : ℂ)) := by
              rw [torusFirstStepModeGauge, hunit]
      _ = Complex.exp (Complex.I * (-(y 2).arg : ℂ) +
          Complex.I * ((y 2).arg : ℂ)) := by rw [← Complex.exp_add]
      _ = 1 := by
        rw [show Complex.I * (-(y 2).arg : ℂ) +
            Complex.I * ((y 2).arg : ℂ) = 0 by ring]
        simp
  fin_cases d <;>
    simp [rgTorusLocalTwistGauge, torusFirstStepModeCoordinates,
      honeycombOffset, hy0, hphase, zpow_add₀, hg, hgy1] <;> ring

/-- A unitary twist gives a unit-modulus gauge at every vertex of the
lifted patch, so conjugating a finite patch matrix preserves determinant
absolute values. -/
theorem rgTorusLocalTwistGauge_norm_eq_one (y : Fin 3 → ℂ) (p : HexCoord)
    (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1) :
    ‖rgTorusLocalTwistGauge y p‖ = 1 := by
  have hg : ‖torusFirstStepModeGauge y‖ = 1 := by
    rw [torusFirstStepModeGauge]
    simpa only [Complex.ofReal_neg] using
      Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
  have hgy1 : ‖torusFirstStepModeGauge y * y 1‖ = 1 := by
    rw [norm_mul, hg, hy1]
    norm_num
  simp [rgTorusLocalTwistGauge, hg, hy1]

/-- The displacement of an orientation in the first-integration mode
coordinates, measured relative to orientation 2 (§5.3 [`sec:first-integration`]). -/
@[expose] def rgTorusFirstIntegrationModeDisplacement (d : Fin 3) : HexCoord :=
  torusFirstStepModeCoordinates (honeycombOffset d - honeycombOffset 2)

/-- The corresponding edge displacement on the finite quotient. -/
@[expose] def rgTorusFirstIntegrationModeShift (T : RGTorusShape) (d : Fin 3) :
    HexCoord ⧸ torusFirstStepModePeriodLattice T :=
  QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T)
    (rgTorusFirstIntegrationModeDisplacement d)

/-- The planar Kasteleyn edge weight expressed in the mode coordinates of
`TorusFirstStepSiteMode`. The white site is shifted by orientation 2, so
orientations 2, 1, and 0 have displacements `0`, `e₁`, and `e₂`. -/
@[expose] noncomputable def rgPlanarFirstIntegrationModeKernel
    (w : LiquidHoneycombWeights) (p q : HexCoord) : ℂ :=
  ∑ d : Fin 3,
    if q = p + rgTorusFirstIntegrationModeDisplacement d then
      (planeEdgeWeight w (0, 0) (honeycombOffset d) : ℂ) else 0

/-- A source-shaped finite torus edge-kernel carrier in mode coordinates.
It is the sum over the three orientation-labelled edge orbits, so parallel
edges on a short quotient remain represented in the entry
(§5.3 [`sec:first-integration`]). -/
@[expose] noncomputable def rgTorusFirstIntegrationModeKernel
    (T : RGTorusShape) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (p q : HexCoord ⧸ torusFirstStepModePeriodLattice T) : ℂ := by
  classical
  exact ∑ d : Fin 3,
    if q = p + rgTorusFirstIntegrationModeShift T d then
      torusFirstStepModeGauge y *
        ((planeEdgeWeight w (0, 0) (honeycombOffset d) : ℂ) * y d) else 0

/-- Projection to the mode-coordinate quotient respects a local edge
displacement. -/
theorem rgTorusFirstIntegrationModeProjection_add (T : RGTorusShape)
    (p : HexCoord) (d : Fin 3) :
    QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T)
        (p + rgTorusFirstIntegrationModeDisplacement d) =
      QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T) p +
        rgTorusFirstIntegrationModeShift T d := by
  simp [rgTorusFirstIntegrationModeDisplacement,
    rgTorusFirstIntegrationModeShift]

/-- On a finite window whose quotient projection is injective and which
contains all three edge neighbors of each of its vertices, the quotient
edge-kernel carrier above is the lifted planar kernel up to the local
unitary vertex gauge (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). The chart hypotheses are supplied
by a retained square; this makes no global-gauge assertion. -/
theorem rgTorusFirstIntegrationModeKernel_chartGauge
    (T : RGTorusShape) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (V : Finset HexCoord)
    (hclosed : ∀ p ∈ V, ∀ d : Fin 3,
      p + rgTorusFirstIntegrationModeDisplacement d ∈ V)
    (hinj : Set.InjOn
      (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
      (V : Set HexCoord))
    (p q : HexCoord) (hp : p ∈ V) (hq : q ∈ V) :
    rgTorusFirstIntegrationModeKernel T w y
        (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T) p)
        (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T) q) =
      rgTorusLocalTwistGauge y q * rgPlanarFirstIntegrationModeKernel w p q *
        (rgTorusLocalTwistGauge y p)⁻¹ := by
  classical
  have hneighbor (d : Fin 3) :
      (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T) q =
        QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T) p +
          rgTorusFirstIntegrationModeShift T d) ↔
        q = p + rgTorusFirstIntegrationModeDisplacement d := by
    rw [← rgTorusFirstIntegrationModeProjection_add T p d]
    constructor
    · intro h
      exact hinj hq (hclosed p hp d) h
    · intro h
      rw [h]
  have hgp : rgTorusLocalTwistGauge y p ≠ 0 := by
    have hnorm := rgTorusLocalTwistGauge_norm_eq_one y p hy1 hy2
    intro hzero
    rw [hzero] at hnorm
    norm_num at hnorm
  have hy1nz : y 1 ≠ 0 := by
    intro hz
    rw [hz] at hy1
    norm_num at hy1
  unfold rgTorusFirstIntegrationModeKernel rgPlanarFirstIntegrationModeKernel
  simp_rw [hneighbor]
  calc
    (∑ d : Fin 3,
        (if q = p + rgTorusFirstIntegrationModeDisplacement d then
          torusFirstStepModeGauge y *
            ((planeEdgeWeight w (0, 0) (honeycombOffset d) : ℂ) * y d) else 0)) =
      ∑ d : Fin 3,
        (rgTorusLocalTwistGauge y q *
          (if q = p + rgTorusFirstIntegrationModeDisplacement d then
            (planeEdgeWeight w (0, 0) (honeycombOffset d) : ℂ) else 0) *
          (rgTorusLocalTwistGauge y p)⁻¹) := by
        apply Finset.sum_congr rfl
        intro d hd
        by_cases h : q = p + rgTorusFirstIntegrationModeDisplacement d
        · rw [if_pos h, if_pos h]
          have hstep := rgTorusLocalTwistGauge_step y p hy0 hy1nz hy2 d
          have hstep' : rgTorusLocalTwistGauge y
              (p + rgTorusFirstIntegrationModeDisplacement d) =
                rgTorusLocalTwistGauge y p * (torusFirstStepModeGauge y * y d) := by
            simpa [rgTorusFirstIntegrationModeDisplacement] using hstep
          rw [h]
          rw [hstep']
          field_simp [hgp]
        · simp [h]
    _ = rgTorusLocalTwistGauge y q *
          (∑ d : Fin 3,
            if q = p + rgTorusFirstIntegrationModeDisplacement d then
              (planeEdgeWeight w (0, 0) (honeycombOffset d) : ℂ) else 0) *
          (rgTorusLocalTwistGauge y p)⁻¹ := by
        rw [Finset.mul_sum, Finset.sum_mul]

/-- Compatibility adapter for earlier consumers. The corrected frozen
`planeEdgeWeight` already has orientation coefficients `c,b,a`, so this is
the identity on weights. -/
@[expose] def rgLiquidWeights_swapAC (w : LiquidHoneycombWeights) :
    LiquidHoneycombWeights :=
  w

/-- The full free pressure is unchanged by the identity compatibility adapter. -/
theorem freeDimerPressure_rgLiquidWeights_swapAC (w : LiquidHoneycombWeights) :
    freeDimerPressure (rgLiquidWeights_swapAC w) = freeDimerPressure w := by
  rfl

/-- The coefficient of each shifted planar mode edge for the relabelled
weights is the actual orientation coefficient in `rgBerezinModeKernel`. -/
theorem rgLiquidWeights_swapAC_planeEdgeWeight (w : LiquidHoneycombWeights)
    (d : Fin 3) :
    (planeEdgeWeight (rgLiquidWeights_swapAC w) (0, 0) (honeycombOffset d) : ℂ) =
      rgBerezinLiquidEdgeWeight w d := by
  fin_cases d <;>
    simp [rgLiquidWeights_swapAC, swapABLiquidWeights, swapBCLiquidWeights,
      planeEdgeWeight, honeycombOffset, rgBerezinLiquidEdgeWeight]

/-- The actual reindexed torus Berezin matrix is exactly the source planar
mode kernel on the relabelled weights. The sum remains indexed by the three
edge orbits, so parallel edges on a short quotient are retained. -/
theorem rgBerezinModeKernel_eq_firstIntegrationModeKernel_swapAC
    (T : RGTorusShape) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (q r : HexCoord ⧸ torusFirstStepModePeriodLattice T) :
    rgBerezinModeKernel w y q r =
      rgTorusFirstIntegrationModeKernel T (rgLiquidWeights_swapAC w) y q r := by
  rw [rgBerezinModeKernel_apply]
  unfold rgTorusFirstIntegrationModeKernel
  have hshift (d : Fin 3) :
      (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T)
          (torusFirstStepModeCoordinates (honeycombOffset d)) -
        QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T)
          (torusFirstStepModeCoordinates (honeycombOffset 2))) =
        rgTorusFirstIntegrationModeShift T d := by
    simp [rgTorusFirstIntegrationModeShift,
      rgTorusFirstIntegrationModeDisplacement, map_sub]
  apply Finset.sum_congr rfl
  intro d hd
  rw [hshift d, ← rgLiquidWeights_swapAC_planeEdgeWeight w d]

/-- The actual reindexed Berezin torus kernel restricts to the planar
first-integration kernel on a finite local chart, up to the unit vertex
gauge. The compatibility adapter leaves the corrected frozen weights
unchanged. -/
theorem rgBerezinModeKernel_chartGauge
    (T : RGTorusShape) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (V : Finset HexCoord)
    (hclosed : ∀ p ∈ V, ∀ d : Fin 3,
      p + rgTorusFirstIntegrationModeDisplacement d ∈ V)
    (hinj : Set.InjOn
      (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
      (V : Set HexCoord))
    (p q : HexCoord) (hp : p ∈ V) (hq : q ∈ V) :
    rgBerezinModeKernel w y
        (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T) p)
        (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T) q) =
      rgTorusLocalTwistGauge y q *
        rgPlanarFirstIntegrationModeKernel (rgLiquidWeights_swapAC w) p q *
        (rgTorusLocalTwistGauge y p)⁻¹ := by
  rw [rgBerezinModeKernel_eq_firstIntegrationModeKernel_swapAC]
  exact rgTorusFirstIntegrationModeKernel_chartGauge T
    (rgLiquidWeights_swapAC w) y hy0 hy1 hy2 V hclosed hinj p q hp hq

/-- The actual Berezin and planar first-integration matrices on one closed
injective chart have the same determinant absolute value. The entrywise
vertex gauge becomes diagonal multiplication on the left and right, and
unitary phases contribute determinant factors of modulus one (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem rgBerezinModeKernel_chartGauge_det_abs_eq
    (T : RGTorusShape) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    {n : ℕ} (V : Finset HexCoord)
    (hclosed : ∀ p ∈ V, ∀ d : Fin 3,
      p + rgTorusFirstIntegrationModeDisplacement d ∈ V)
    (hinj : Set.InjOn
      (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
      (V : Set HexCoord))
    (black white : Fin n → HexCoord)
    (hblack : ∀ i, black i ∈ V) (hwhite : ∀ i, white i ∈ V) :
    ‖(Matrix.of fun i j => rgBerezinModeKernel w y
      (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T) (black i))
      (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T) (white j))).det‖ =
    ‖(Matrix.of fun i j => rgPlanarFirstIntegrationModeKernel
      (rgLiquidWeights_swapAC w) (black i) (white j)).det‖ := by
  let A : Matrix (Fin n) (Fin n) ℂ := fun i j =>
    rgBerezinModeKernel w y
      (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T) (black i))
      (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T) (white j))
  let B : Matrix (Fin n) (Fin n) ℂ := fun i j =>
    rgPlanarFirstIntegrationModeKernel
      (rgLiquidWeights_swapAC w) (black i) (white j)
  let Dblack : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i =>
    (rgTorusLocalTwistGauge y (black i))⁻¹
  let Dwhite : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun j =>
    rgTorusLocalTwistGauge y (white j)
  have hmatrix : A = Dblack * B * Dwhite := by
    ext i j
    change rgBerezinModeKernel w y
      (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T) (black i))
      (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T) (white j)) = _
    rw [rgBerezinModeKernel_chartGauge T w y hy0 hy1 hy2 V hclosed hinj
      (black i) (white j) (hblack i) (hwhite j)]
    simp [Dblack, Dwhite, Matrix.diagonal_mul, Matrix.mul_diagonal] <;> ring
  have hblackdet : ‖Dblack.det‖ = 1 := by
    rw [Matrix.det_diagonal, norm_prod]
    apply Finset.prod_eq_one
    intro i hi
    rw [norm_inv, rgTorusLocalTwistGauge_norm_eq_one y (black i) hy1 hy2]
    norm_num
  have hwhitedet : ‖Dwhite.det‖ = 1 := by
    rw [Matrix.det_diagonal, norm_prod]
    apply Finset.prod_eq_one
    intro i hi
    rw [rgTorusLocalTwistGauge_norm_eq_one y (white i) hy1 hy2]
  calc
    ‖A.det‖ = ‖Dblack.det * B.det * Dwhite.det‖ := by
      rw [hmatrix, Matrix.det_mul, Matrix.det_mul]
    _ = ‖B.det‖ := by
      rw [norm_mul, norm_mul, hblackdet, hwhitedet]
      ring

end TiltedIsing.Impl.RG

end

/-!
## Statement — `rgTorusLocalTwistGauge_step`

Lean statement, verbatim:

```lean
theorem rgTorusLocalTwistGauge_step (y : Fin 3 → ℂ) (p : HexCoord)
    (hy0 : y 0 = 1) (hy1 : y 1 ≠ 0) (hy2 : ‖y 2‖ = 1) (d : Fin 3) :
    rgTorusLocalTwistGauge y
        (p + torusFirstStepModeCoordinates
          (honeycombOffset d - honeycombOffset 2)) =
      rgTorusLocalTwistGauge y p * (torusFirstStepModeGauge y * y d)
```

* Orientation normalization: `hy0` fixes phase 0 and `hy2` makes the orientation-2 mode gauge cancel its edge phase.
* Nonzero phase clause: `hy1` ensures the negative integer powers in the gauge are defined.
* Lifted edge: `p` and `d` determine the displacement relative to orientation 2.
* Conclusion: the gauge changes by the normalized phase `torusFirstStepModeGauge y * y d`.

## Statement — `rgTorusLocalTwistGauge_norm_eq_one`

Lean statement, verbatim:

```lean
theorem rgTorusLocalTwistGauge_norm_eq_one (y : Fin 3 → ℂ) (p : HexCoord)
    (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1) :
    ‖rgTorusLocalTwistGauge y p‖ = 1
```

* Unitary orientation phases: `hy1` and `hy2` state the unit modulus of the independent twist phases.
* Lifted vertex: `p : HexCoord`.
* Conclusion: the vertex gauge has modulus one.

## Statement — `rgTorusFirstIntegrationModeProjection_add`

Lean statement, verbatim:

```lean
theorem rgTorusFirstIntegrationModeProjection_add (T : RGTorusShape)
    (p : HexCoord) (d : Fin 3) :
    QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T)
        (p + rgTorusFirstIntegrationModeDisplacement d) =
      QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T) p +
        rgTorusFirstIntegrationModeShift T d
```

* Torus and lifted mode coordinate: `T` and `p`.
* Edge direction: `d` determines the displacement.
* Conclusion: projection sends the lifted edge to addition by its quotient shift.

## Statement — `rgTorusFirstIntegrationModeKernel_chartGauge`

Lean statement, verbatim:

```lean
theorem rgTorusFirstIntegrationModeKernel_chartGauge
    (T : RGTorusShape) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (V : Finset HexCoord)
    (hclosed : ∀ p ∈ V, ∀ d : Fin 3,
      p + rgTorusFirstIntegrationModeDisplacement d ∈ V)
    (hinj : Set.InjOn
      (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
      (V : Set HexCoord))
    (p q : HexCoord) (hp : p ∈ V) (hq : q ∈ V) :
    rgTorusFirstIntegrationModeKernel T w y
        (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T) p)
        (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T) q) =
      rgTorusLocalTwistGauge y q * rgPlanarFirstIntegrationModeKernel w p q *
        (rgTorusLocalTwistGauge y p)⁻¹
```

* Torus and Kasteleyn weights: `T` and `w`; the source kernel sums the three orientation-labelled local edge weights.
* Unitary phases: `hy0`, `hy1`, and `hy2` set the reference phase and unit moduli.
* Local chart: `V`, `hclosed`, and `hinj` provide neighbor closure and injectivity of the quotient lift.
* Matrix entry: `p`, `q`, `hp`, and `hq` select black and white mode-coordinate lifts inside that chart.
* Conclusion: the quotient kernel entry agrees with the planar entry up to the local vertex gauge.

This proves the local first-integration kernel identification on an injective square chart; it makes no claim about a global gauge on the torus.

## Statement — `freeDimerPressure_rgLiquidWeights_swapAC`

Lean statement, verbatim:

```lean
theorem freeDimerPressure_rgLiquidWeights_swapAC (w : LiquidHoneycombWeights) :
    freeDimerPressure (rgLiquidWeights_swapAC w) = freeDimerPressure w
```

* Weights: `w` has the source positivity, liquid inequalities, and normalization.
* Compatibility adapter: `rgLiquidWeights_swapAC` is the identity because the frozen plane weights already use orientations `(c,b,a)`.
* Conclusion: the free pressure is unchanged by the adapter.

## Statement — `rgLiquidWeights_swapAC_planeEdgeWeight`

Lean statement, verbatim:

```lean
theorem rgLiquidWeights_swapAC_planeEdgeWeight (w : LiquidHoneycombWeights)
    (d : Fin 3) :
    (planeEdgeWeight (rgLiquidWeights_swapAC w) (0, 0) (honeycombOffset d) : ℂ) =
      rgBerezinLiquidEdgeWeight w d
```

* Weights and direction: `w` and `d` range over the fixed liquid weights and each of the three oriented edges.
* Conclusion: the planar coefficient is exactly the actual Berezin orientation coefficient under the frozen `(c,b,a)` convention.

## Statement — `rgBerezinModeKernel_eq_firstIntegrationModeKernel_swapAC`

Lean statement, verbatim:

```lean
theorem rgBerezinModeKernel_eq_firstIntegrationModeKernel_swapAC
    (T : RGTorusShape) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (q r : HexCoord ⧸ torusFirstStepModePeriodLattice T) :
    rgBerezinModeKernel w y q r =
      rgTorusFirstIntegrationModeKernel T (rgLiquidWeights_swapAC w) y q r
```

* Torus and weights: `T` and `w` determine the actual reindexed Berezin kernel.
* Edge phases: `y` gives the three orientation phases.
* Entry coordinates: `q` and `r` are arbitrary black and shifted-white sites in the finite mode quotient.
* Conclusion: the actual normalized torus entry is the quotient sum of the local planar Kasteleyn coefficients, including each edge orbit separately.

## Statement — `rgBerezinModeKernel_chartGauge`

Lean statement, verbatim:

```lean
theorem rgBerezinModeKernel_chartGauge
    (T : RGTorusShape) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (V : Finset HexCoord)
    (hclosed : ∀ p ∈ V, ∀ d : Fin 3,
      p + rgTorusFirstIntegrationModeDisplacement d ∈ V)
    (hinj : Set.InjOn
      (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
      (V : Set HexCoord))
    (p q : HexCoord) (hp : p ∈ V) (hq : q ∈ V) :
    rgBerezinModeKernel w y
        (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T) p)
        (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T) q) =
      rgTorusLocalTwistGauge y q *
        rgPlanarFirstIntegrationModeKernel (rgLiquidWeights_swapAC w) p q *
        (rgTorusLocalTwistGauge y p)⁻¹
```

* Torus and actual source kernel: `T` and `w` index the real Berezin mode matrix.
* Unitary twist: `hy0`, `hy1`, and `hy2` provide the reference phase and unit moduli.
* Local patch: `V` is closed under each neighbor displacement, and `hinj` makes its quotient chart injective.
* Entry: `p`, `q`, `hp`, and `hq` select two chart vertices.
* Conclusion: the actual torus entry equals the planar Kasteleyn entry for the frozen weights, up to the normalized vertex gauge.
-/

/-!
## Statement — `rgBerezinModeKernel_chartGauge_det_abs_eq`

Lean statement, verbatim:

```lean
theorem rgBerezinModeKernel_chartGauge_det_abs_eq
    (T : RGTorusShape) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    {n : ℕ} (V : Finset HexCoord)
    (hclosed : ∀ p ∈ V, ∀ d : Fin 3,
      p + rgTorusFirstIntegrationModeDisplacement d ∈ V)
    (hinj : Set.InjOn
      (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
      (V : Set HexCoord))
    (black white : Fin n → HexCoord)
    (hblack : ∀ i, black i ∈ V) (hwhite : ∀ i, white i ∈ V) :
    ‖(Matrix.of fun i j => rgBerezinModeKernel w y
      (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T) (black i))
      (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T) (white j))).det‖ =
    ‖(Matrix.of fun i j => rgPlanarFirstIntegrationModeKernel
      (rgLiquidWeights_swapAC w) (black i) (white j)).det‖
```

* Torus, weights, phases and unit-modulus clauses: `T`, `w`, `y`, `hy0`, `hy1`, and `hy2`.
* Local chart: `V`, neighbor closure `hclosed`, and quotient injectivity `hinj`.
* Matrix indexing: `black` and `white` list the black and white mode-coordinate vertices; `hblack` and `hwhite` place them in the chart.
* Conclusion: the actual reindexed Berezin and planar Kasteleyn submatrices have equal determinant absolute values; the diagonal gauge factors have modulus one.
-/
