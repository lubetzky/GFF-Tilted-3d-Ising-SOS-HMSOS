-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusEntropyPatchesPlanarPattern

import Mathlib.Tactic

/-! # Actual Berezin kernel on quotient patch supports

The finite patch carrier uses quotient black and white vertices, while the
actual Berezin kernel uses the finite coordinate quotient. This module
connects those carriers and specializes the compiled cut-open local chart
identity (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]).
-/

public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers

/-- The canonical-completion torus Berezin kernel as a function on the
quotient black and white vertex carriers of `RGTorusPatchKernel`. -/
@[expose] noncomputable def torusEntropyPatches_actualBerezinPatchKernel
    (T : RGTorusShape) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) :
    RGTorusPatchKernel T := fun b v =>
      rgBerezinTorusKernel w y
        ((rgBerezinCoordinateIndex T).symm b.1.1)
        ((rgBerezinCoordinateIndex T).symm v.1.1)

/-- On a chart-injective finite window, the actual quotient patch kernel
entry is exactly the planar orientation sum on its lifted endpoints. -/
theorem torusEntropyPatches_actualBerezinPatchKernel_chart_entry
    (T : RGTorusShape) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (V : Finset HexCoord)
    (hchart : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      ((V : Set HexCoord) ∪ (V.biUnion (fun p => Finset.univ.image
        (fun r : Fin 3 => honeycombNeighborCoord p r)) : Set HexCoord)))
    (p q : HexCoord) (hp : p ∈ V) (hq : q ∈ V) :
    torusEntropyPatches_actualBerezinPatchKernel T w y
        ⟨quotientHex (rgPeriodLattice T.basis) (blackVertex p), by
          simp [quotientHex, blackVertex]⟩
        ⟨quotientHex (rgPeriodLattice T.basis) (whiteVertex q), by
          simp [quotientHex, whiteVertex]⟩ =
      ∑ r : Fin 3, if q = honeycombNeighborCoord p r then
        rgPlanarBerezinEdgeCoefficient w y (blackVertex p, whiteVertex q) else 0 := by
  simpa [torusEntropyPatches_actualBerezinPatchKernel, quotientHex,
    blackVertex, whiteVertex] using
    rgBerezinTorusKernel_cutOpen_chart_entry T w y V hchart p q hp hq

/-- The planar weights used by the entropy-patch matrix have the actual
Berezin edge coefficient at each of the three black-to-white directions. -/
theorem torusEntropyPatches_swapAC_edgeWeight
    (w : LiquidHoneycombWeights) (p : HexCoord) (r : Fin 3) :
    (planeEdgeWeight (rgLiquidWeights_swapAC w) p
      (honeycombNeighborCoord p r) : ℂ) = rgBerezinLiquidEdgeWeight w r := by
  have htranslate : planeEdgeWeight (rgLiquidWeights_swapAC w) p
      (honeycombNeighborCoord p r) =
      planeEdgeWeight (rgLiquidWeights_swapAC w) (0, 0) (honeycombOffset r) := by
    rcases p with ⟨p₁, p₂⟩
    fin_cases r <;>
      simp [planeEdgeWeight, honeycombNeighborCoord, honeycombOffset] <;> omega
  rw [htranslate]
  exact rgLiquidWeights_swapAC_planeEdgeWeight w r

/-- The quotient twist on one lifted edge is the ratio of its two local
vertex gauges in first-integration mode coordinates, with the reference
orientation-2 phase removed by `torusFirstStepModeGauge`. -/
theorem torusEntropyPatches_localGauge_edge
    (y : Fin 3 → ℂ)
    (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (p : HexCoord) (r : Fin 3) :
    rgTorusLocalTwistGauge y
        (torusFirstStepModeCoordinates
          (honeycombNeighborCoord p r - honeycombOffset 2)) *
      (rgTorusLocalTwistGauge y (torusFirstStepModeCoordinates p))⁻¹ =
        torusFirstStepModeGauge y * y r := by
  have hcoord : honeycombNeighborCoord p r - honeycombOffset 2 =
      p + (honeycombOffset r - honeycombOffset 2) := by
    rcases p with ⟨p₁, p₂⟩
    fin_cases r <;>
      simp [honeycombNeighborCoord, honeycombOffset] <;> ring
  have hy1nz : y 1 ≠ 0 := by
    intro hz
    rw [hz] at hy1
    norm_num at hy1
  have hy2nz : y 2 ≠ 0 := by
    intro hz
    rw [hz] at hy2
    norm_num at hy2
  have hstep := rgTorusLocalTwistGauge_step y (torusFirstStepModeCoordinates p)
    hy0 hy1nz hy2 r
  have hstep' : rgTorusLocalTwistGauge y
      (torusFirstStepModeCoordinates p +
        rgTorusFirstIntegrationModeDisplacement r) =
      rgTorusLocalTwistGauge y (torusFirstStepModeCoordinates p) *
        (torusFirstStepModeGauge y * y r) := by
    simpa [rgTorusFirstIntegrationModeDisplacement] using hstep
  have hmode : torusFirstStepModeCoordinates
      (honeycombNeighborCoord p r - honeycombOffset 2) =
        torusFirstStepModeCoordinates p +
          rgTorusFirstIntegrationModeDisplacement r := by
    rw [hcoord]
    simp [rgTorusFirstIntegrationModeDisplacement,
      torusFirstStepModeCoordinates, map_add]
  have hnonzero : rgTorusLocalTwistGauge y
      (torusFirstStepModeCoordinates p) ≠ 0 := by
    intro hz
    have hnorm := rgTorusLocalTwistGauge_norm_eq_one y
      (torusFirstStepModeCoordinates p) hy1 hy2
    rw [hz] at hnorm
    norm_num at hnorm
  rw [hmode, hstep']
  field_simp [hnonzero]

/-- Every entry of the actual torus Berezin kernel on a local chart is the
planar Kasteleyn entry times the two vertex gauges and the inverse normalized
orientation-2 phase. -/
theorem torusEntropyPatches_actualKernel_gaugeEntry
    (T : RGTorusShape) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (V : Finset HexCoord)
    (hchart : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      ((V : Set HexCoord) ∪ (V.biUnion (fun p => Finset.univ.image
        (fun r : Fin 3 => honeycombNeighborCoord p r)) : Set HexCoord)))
    (p q : HexCoord) (hp : p ∈ V) (hq : q ∈ V) :
    torusEntropyPatches_actualBerezinPatchKernel T w y
        ⟨quotientHex (rgPeriodLattice T.basis) (blackVertex p), by
          simp [quotientHex, blackVertex]⟩
        ⟨quotientHex (rgPeriodLattice T.basis) (whiteVertex q), by
          simp [quotientHex, whiteVertex]⟩ =
      (torusFirstStepModeGauge y)⁻¹ *
        (rgTorusLocalTwistGauge y (torusFirstStepModeCoordinates p))⁻¹ *
        (planeEdgeWeight (rgLiquidWeights_swapAC w) p q : ℂ) *
          rgTorusLocalTwistGauge y
            (torusFirstStepModeCoordinates (q - honeycombOffset 2)) := by
  rw [torusEntropyPatches_actualBerezinPatchKernel_chart_entry T w y V hchart p q hp hq]
  have hsum :
      (∑ r : Fin 3, if q = honeycombNeighborCoord p r then
          rgPlanarBerezinEdgeCoefficient w y (blackVertex p, whiteVertex q) else 0) =
        (torusFirstStepModeGauge y)⁻¹ *
          (rgTorusLocalTwistGauge y (torusFirstStepModeCoordinates p))⁻¹ *
          (∑ r : Fin 3, if q = honeycombNeighborCoord p r then
            (planeEdgeWeight (rgLiquidWeights_swapAC w) p q : ℂ) else 0) *
              rgTorusLocalTwistGauge y
                (torusFirstStepModeCoordinates (q - honeycombOffset 2)) := by
    calc
      _ = ∑ r : Fin 3,
          ((torusFirstStepModeGauge y)⁻¹ *
            (rgTorusLocalTwistGauge y (torusFirstStepModeCoordinates p))⁻¹ *
            (if q = honeycombNeighborCoord p r then
              (planeEdgeWeight (rgLiquidWeights_swapAC w) p q : ℂ) else 0) *
            rgTorusLocalTwistGauge y
              (torusFirstStepModeCoordinates (q - honeycombOffset 2))) := by
            apply Finset.sum_congr rfl
            intro r hr
            by_cases hqr : q = honeycombNeighborCoord p r
            · rw [if_pos hqr, if_pos hqr]
              subst q
              rw [rgPlanarBerezinEdgeCoefficient, edgeOrientation_blackNeighbor]
              rw [← torusEntropyPatches_swapAC_edgeWeight w p r]
              have hratio := torusEntropyPatches_localGauge_edge y hy0 hy1 hy2 p r
              have hg : torusFirstStepModeGauge y ≠ 0 := by
                rw [torusFirstStepModeGauge]
                exact Complex.exp_ne_zero _
              symm
              calc
                _ = ((torusFirstStepModeGauge y)⁻¹ *
                    (rgTorusLocalTwistGauge y
                      (torusFirstStepModeCoordinates
                        (honeycombNeighborCoord p r - honeycombOffset 2)) *
                      (rgTorusLocalTwistGauge y
                        (torusFirstStepModeCoordinates p))⁻¹)) *
                    (planeEdgeWeight (rgLiquidWeights_swapAC w) p
                      (honeycombNeighborCoord p r) : ℂ) := by ring
                _ = (planeEdgeWeight (rgLiquidWeights_swapAC w) p
                      (honeycombNeighborCoord p r) : ℂ) * y r := by
                    rw [hratio]
                    field_simp [hg]
            · simp [hqr]
      _ = (torusFirstStepModeGauge y)⁻¹ *
          (rgTorusLocalTwistGauge y (torusFirstStepModeCoordinates p))⁻¹ *
          (∑ r : Fin 3, if q = honeycombNeighborCoord p r then
            (planeEdgeWeight (rgLiquidWeights_swapAC w) p q : ℂ) else 0) *
              rgTorusLocalTwistGauge y
                (torusFirstStepModeCoordinates (q - honeycombOffset 2)) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hweight := selectedPatch_edgeWeight_sum
    (rgLiquidWeights_swapAC w) p q
  have hsourceSum :
      (∑ r : Fin 3, if q = honeycombNeighborCoord p r then
        (planeEdgeWeight (rgLiquidWeights_swapAC w) p q : ℂ) else 0) =
      (∑ r : Fin 3, if q = honeycombNeighborCoord p r then
        (planeEdgeWeight (rgLiquidWeights_swapAC w)
          p (honeycombNeighborCoord p r) : ℂ) else 0) := by
    apply Finset.sum_congr rfl
    intro r hr
    by_cases hqr : q = honeycombNeighborCoord p r
    · rw [if_pos hqr, if_pos hqr, hqr]
    · simp [hqr]
  rw [hsum, hsourceSum, ← hweight]

/-- Patchwise flat-gauge conjugation identifies the determinant of the
actual torus patch matrix with the planar entropy-patch matrix, provided
every selected block lies in one injective chart. -/
theorem torusEntropyPatches_patchMatrix_det_abs_eq
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    {n t : ℕ} (S : SelectedPatchSupport n t)
    (hB : Set.range S.black =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).black : Set HexCoord))
    (hW : Set.range S.white =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).white : Set HexCoord))
    (V : Finset HexCoord)
    (hchart : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      ((V : Set HexCoord) ∪ (V.biUnion (fun p => Finset.univ.image
        (fun r : Fin 3 => honeycombNeighborCoord p r)) : Set HexCoord)))
    (hblackV : ∀ i, S.patch i ≠ none → S.black i ∈ V)
    (hwhiteV : ∀ i, S.patch i ≠ none → S.white i ∈ V) :
    ‖(rgTorusPatchMatrix
      (torusEntropyPatches_quotientPatchSupport T a b P S hB hW)
      (torusEntropyPatches_actualBerezinPatchKernel T w y)).det‖ =
      ‖(selectedPatchMatrix S (rgLiquidWeights_swapAC w)).det‖ := by
  classical
  let ST := torusEntropyPatches_quotientPatchSupport T a b P S hB hW
  let K := torusEntropyPatches_actualBerezinPatchKernel T w y
  let B := selectedPatchMatrix S (rgLiquidWeights_swapAC w)
  let DL : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i =>
    if S.patch i = none then 1 else
      (torusFirstStepModeGauge y)⁻¹ *
        (rgTorusLocalTwistGauge y (torusFirstStepModeCoordinates (S.black i)))⁻¹
  let DR : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun j =>
    if S.patch j = none then 1 else
      rgTorusLocalTwistGauge y
        (torusFirstStepModeCoordinates (S.white j - honeycombOffset 2))
  have hmatrix : rgTorusPatchMatrix ST K = DL * B * DR := by
    ext i j
    by_cases hi : S.patch i = none
    · by_cases hij : i = j
      · subst j
        simp [rgTorusPatchMatrix, ST, torusEntropyPatches_quotientPatchSupport,
          K, B, DL, DR, selectedPatchMatrix, hi,
          Matrix.diagonal_mul, Matrix.mul_diagonal]
      · simp [rgTorusPatchMatrix, ST, torusEntropyPatches_quotientPatchSupport,
          K, B, DL, DR, selectedPatchMatrix, hi, hij,
          Matrix.diagonal_mul, Matrix.mul_diagonal]
    · by_cases hij : S.patch j = S.patch i
      · have hj : S.patch j ≠ none := by rw [hij]; exact hi
        have hentry := torusEntropyPatches_actualKernel_gaugeEntry T w y
          hy0 hy1 hy2 V hchart (S.black i) (S.white j)
          (hblackV i hi) (hwhiteV j hj)
        have hleft : rgTorusPatchMatrix ST K i j =
            (torusFirstStepModeGauge y)⁻¹ *
              (rgTorusLocalTwistGauge y
                (torusFirstStepModeCoordinates (S.black i)))⁻¹ *
              (planeEdgeWeight (rgLiquidWeights_swapAC w)
                (S.black i) (S.white j) : ℂ) *
              rgTorusLocalTwistGauge y
                (torusFirstStepModeCoordinates (S.white j - honeycombOffset 2)) := by
          simpa [rgTorusPatchMatrix, ST,
            torusEntropyPatches_quotientPatchSupport, K, hi, hij] using hentry
        rw [hleft]
        simp [DL, DR, B, selectedPatchMatrix, hi, hij,
          Matrix.diagonal_mul, Matrix.mul_diagonal]
      · simp [rgTorusPatchMatrix, ST, K, B, DL, DR,
          torusEntropyPatches_quotientPatchSupport, selectedPatchMatrix, hi, hij,
          Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hDL : ‖DL.det‖ = 1 := by
    have hgNorm : ‖torusFirstStepModeGauge y‖ = 1 := by
      rw [torusFirstStepModeGauge]
      simpa only [Complex.ofReal_neg] using
        Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
    rw [Matrix.det_diagonal, norm_prod]
    apply Finset.prod_eq_one
    intro i hi
    by_cases hp : S.patch i = none
    · simp [DL, hp]
    · simp [DL, hp, hgNorm, rgTorusLocalTwistGauge_norm_eq_one y
        (torusFirstStepModeCoordinates (S.black i)) hy1 hy2]
  have hDR : ‖DR.det‖ = 1 := by
    rw [Matrix.det_diagonal, norm_prod]
    apply Finset.prod_eq_one
    intro i hi
    by_cases hp : S.patch i = none
    · simp [DR, hp]
    · have hnorm := rgTorusLocalTwistGauge_norm_eq_one y
        (torusFirstStepModeCoordinates (S.white i) -
          torusFirstStepModeCoordinates (honeycombOffset 2)) hy1 hy2
      simpa [DR, hp, map_sub] using hnorm
  calc
    _ = ‖(DL * B * DR).det‖ := by rw [hmatrix]
    _ = ‖DL.det * B.det * DR.det‖ := by rw [Matrix.det_mul, Matrix.det_mul]
    _ = ‖B.det‖ := by rw [norm_mul, norm_mul, hDL, hDR]; ring

end TiltedIsing.Impl.RG

end

/-!
## Statement — `torusEntropyPatches_actualBerezinPatchKernel`

Lean definition, verbatim:

```lean
noncomputable def torusEntropyPatches_actualBerezinPatchKernel
    (T : RGTorusShape) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) :
    RGTorusPatchKernel T
```

* `T`, `w`, and `y` specify the torus, liquid edge weights, and unit-phase data.
* The result reindexes the actual `rgBerezinTorusKernel` by quotient black and white vertices.
* Source mapping: the actual canonical-completion torus kernel, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].

## Statement — `torusEntropyPatches_actualBerezinPatchKernel_chart_entry`

Lean statement, verbatim:

```lean
theorem torusEntropyPatches_actualBerezinPatchKernel_chart_entry
    (T : RGTorusShape) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (V : Finset HexCoord)
    (hchart : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      ((V : Set HexCoord) ∪ (V.biUnion (fun p => Finset.univ.image
        (fun r : Fin 3 => honeycombNeighborCoord p r)) : Set HexCoord)))
    (p q : HexCoord) (hp : p ∈ V) (hq : q ∈ V) :
    torusEntropyPatches_actualBerezinPatchKernel T w y
        ⟨quotientHex (rgPeriodLattice T.basis) (blackVertex p), by
          simp [quotientHex]⟩
        ⟨quotientHex (rgPeriodLattice T.basis) (whiteVertex q), by
          simp [quotientHex]⟩ =
      ∑ r : Fin 3, if q = honeycombNeighborCoord p r then
        rgPlanarBerezinEdgeCoefficient w y (blackVertex p, whiteVertex q) else 0
```

* The chart window is `V`; `hchart` gives injectivity on its one-step neighbor shell.
* `p`, `q`, `hp`, and `hq` select the lifted black and white endpoints.
* The conclusion identifies the actual quotient kernel entry with the local planar edge sum.
* Source mapping: actual kernel identification on retained squares, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].

## Statement — `torusEntropyPatches_swapAC_edgeWeight`

Lean statement, verbatim:

```lean
theorem torusEntropyPatches_swapAC_edgeWeight
    (w : LiquidHoneycombWeights) (p : HexCoord) (r : Fin 3) :
    (planeEdgeWeight (rgLiquidWeights_swapAC w) p
      (honeycombNeighborCoord p r) : ℂ) = rgBerezinLiquidEdgeWeight w r
```

* `w` is the frozen Berezin liquid weight family; `p` is a planar black coordinate; `r` is the edge orientation.
* The conclusion identifies the relabelled planar weight with the actual frozen Berezin coefficient.
* Source mapping: the orientation convention in the local kernel identity, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].

## Statement — `torusEntropyPatches_localGauge_edge`

Lean statement, verbatim:

```lean
theorem torusEntropyPatches_localGauge_edge
    (y : Fin 3 → ℂ)
    (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (p : HexCoord) (r : Fin 3) :
    rgTorusLocalTwistGauge y
        (torusFirstStepModeCoordinates
          (honeycombNeighborCoord p r - honeycombOffset 2)) *
      (rgTorusLocalTwistGauge y (torusFirstStepModeCoordinates p))⁻¹ =
        torusFirstStepModeGauge y * y r
```

* `y` gives the three orientation phases; `hy0`, `hy1`, and `hy2` fix the base phase and assert unit modulus for the two twists.
* `p` and `r` specify a lifted edge.
* The conclusion is the normalized edge phase as the ratio of the two local vertex gauges.
* Source mapping: flat unitary twist gauge on a selected square, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].

## Statement — `torusEntropyPatches_actualKernel_gaugeEntry`

Lean statement, verbatim:

```lean
theorem torusEntropyPatches_actualKernel_gaugeEntry
    (T : RGTorusShape) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (V : Finset HexCoord)
    (hchart : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      ((V : Set HexCoord) ∪ (V.biUnion (fun p => Finset.univ.image
        (fun r : Fin 3 => honeycombNeighborCoord p r)) : Set HexCoord)))
    (p q : HexCoord) (hp : p ∈ V) (hq : q ∈ V) :
    torusEntropyPatches_actualBerezinPatchKernel T w y
        ⟨quotientHex (rgPeriodLattice T.basis) (blackVertex p), by
          simp [quotientHex, blackVertex]⟩
        ⟨quotientHex (rgPeriodLattice T.basis) (whiteVertex q), by
          simp [quotientHex, whiteVertex]⟩ =
      (torusFirstStepModeGauge y)⁻¹ *
        (rgTorusLocalTwistGauge y (torusFirstStepModeCoordinates p))⁻¹ *
        (planeEdgeWeight (rgLiquidWeights_swapAC w) p q : ℂ) *
          rgTorusLocalTwistGauge y
            (torusFirstStepModeCoordinates (q - honeycombOffset 2))
```

* `T`, `w`, and `y` specify the actual finite quotient kernel and its phases.
* `V` and `hchart` give an injective quotient chart on the window and one-step black-neighbor shell.
* `p`, `q`, `hp`, and `hq` select the local black and white sites.
* The conclusion is the actual kernel entry expressed as the planar matrix entry with its unit vertex gauges and the inverse orientation-2 normalization phase.
* Source mapping: local actual-kernel identification and flat-gauge determinant invariance, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].
-/

/-!
## Statement — `torusEntropyPatches_patchMatrix_det_abs_eq`

Lean statement, verbatim:

```lean
theorem torusEntropyPatches_patchMatrix_det_abs_eq
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    {n t : ℕ} (S : SelectedPatchSupport n t)
    (hB : Set.range S.black =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).black : Set HexCoord))
    (hW : Set.range S.white =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).white : Set HexCoord))
    (V : Finset HexCoord)
    (hchart : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      ((V : Set HexCoord) ∪ (V.biUnion (fun p => Finset.univ.image
        (fun r : Fin 3 => honeycombNeighborCoord p r)) : Set HexCoord)))
    (hblackV : ∀ i, S.patch i ≠ none → S.black i ∈ V)
    (hwhiteV : ∀ i, S.patch i ≠ none → S.white i ∈ V) :
    ‖(rgTorusPatchMatrix
      (torusEntropyPatches_quotientPatchSupport T a b P S hB hW)
      (torusEntropyPatches_actualBerezinPatchKernel T w y)).det‖ =
      ‖(selectedPatchMatrix S (rgLiquidWeights_swapAC w)).det‖
```

* `T`, `P`, and `a`, `b` specify the torus, source matching, and translated cut.
* `w`, `y`, and `hy0`, `hy1`, `hy2` specify liquid coefficients and the two unitary twists.
* `S`, `hB`, and `hW` specify a balanced planar support whose endpoint ranges are exactly the cut-open matching.
* `V`, `hchart`, `hblackV`, and `hwhiteV` supply the local injective chart on every selected block.
* The conclusion is equality of determinant absolute values for the actual torus Berezin block matrix and the planar selected-patch matrix.
* Source mapping: flat local gauge invariance on retained squares, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].
-/
