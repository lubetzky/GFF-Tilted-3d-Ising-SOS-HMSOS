-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusEntropyPatchesMatrix
public import TiltedIsing.Impl.RG.SelectedPatchGridCopies
import Mathlib.Tactic

/-! # Patchwise gauge determinant comparison

The cut-open construction supplies a separate injective chart for each
retained square. This comparison uses those local charts independently, so
it does not require one injective chart for the union of all selected
squares (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]).
-/

public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers

/-- A bounded local coordinate window has injective quotient projection
whenever its black triangle centers lie in one sub-systolic ball. -/
theorem torusEntropyPatches_chart_injOn_of_ball
    (T : RGTorusShape) (H r : ℝ) (hH : 0 < H)
    (hshape : rgTorusShapeNorm T ≤ H)
    (hr : 2 * r < (T.scale : ℝ) / (3 * H))
    (center : DiagonalPoint) (W : Set HexCoord)
    (hbound : ∀ p ∈ W,
      periodDistance true (triangleCenter (blackVertex p)) center ≤ r) :
    Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis)) W := by
  intro p hp q hq hpq
  have hquot : quotientHex (rgPeriodLattice T.basis) (blackVertex p) =
      quotientHex (rgPeriodLattice T.basis) (blackVertex q) := by
    simpa [quotientHex, blackVertex] using hpq
  have hvertex := rgTorusChart_quotientHex_injective T H r hH hshape hr center
    (blackVertex p) (blackVertex q) (hbound p hp) (hbound q hq) hquot
  simpa [blackVertex] using congrArg (fun v : HexVertex => v.1) hvertex

/-- A finite coordinate rectangle with a one-site buffer around one
retained grid square. -/
@[expose] def torusEntropyPatches_gridPatchChartWindow
    (L : ℕ+) (o q : HexCoord) : Finset HexCoord :=
  (Finset.Ico (o.1 + (L : ℤ) * q.1 - 1)
      (o.1 + (L : ℤ) * (q.1 + 1) + 1)).product
    (Finset.Ico (o.2 + (L : ℤ) * q.2 - 1)
      (o.2 + (L : ℤ) * (q.2 + 1) + 1))

/-- On a sufficiently small grid cell, the quotient chart remains
injective on its support and the one-step neighbor shell. -/
theorem torusEntropyPatches_gridPatchChartWindow_injOn
    (T : RGTorusShape) (H : ℝ) (hH : 0 < H)
    (hshape : rgTorusShapeNorm T ≤ H)
    (L : ℕ+) (o q : HexCoord)
    (hsmall : 4 * (L : ℝ) + 12 < (T.scale : ℝ) / (3 * H)) :
    Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (((torusEntropyPatches_gridPatchChartWindow L o q : Finset HexCoord) : Set HexCoord) ∪
        (((torusEntropyPatches_gridPatchChartWindow L o q).biUnion (fun p =>
          Finset.univ.image (fun r : Fin 3 => honeycombNeighborCoord p r)) :
            Finset HexCoord) : Set HexCoord)) := by
  let W : Finset HexCoord :=
    (Finset.Ico (o.1 + (L : ℤ) * q.1 - 2)
        (o.1 + (L : ℤ) * (q.1 + 1) + 2)).product
      (Finset.Ico (o.2 + (L : ℤ) * q.2 - 2)
        (o.2 + (L : ℤ) * (q.2 + 1) + 2))
  have hinj : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (W : Set HexCoord) := by
    refine torusEntropyPatches_chart_injOn_of_ball T H
      (2 * (L : ℝ) + 6) hH hshape ?_ (realHex (o.1 + (L : ℤ) * q.1,
        o.2 + (L : ℤ) * q.2)) (W : Set HexCoord) ?_
    · nlinarith [hsmall]
    · intro p hp
      have hmem := Finset.mem_product.mp (Finset.mem_coe.mp hp)
      have hp1 := Finset.mem_Ico.mp hmem.1
      have hp2 := Finset.mem_Ico.mp hmem.2
      have hlo1i : (-2 : ℤ) ≤ p.1 - (o.1 + (L : ℤ) * q.1) := by omega
      have hhi1i : p.1 - (o.1 + (L : ℤ) * q.1) < (L : ℤ) + 2 := by
        have htop : o.1 + (L : ℤ) * (q.1 + 1) + 2 =
            o.1 + (L : ℤ) * q.1 + (L : ℤ) + 2 := by ring
        have hp1right := hp1.2
        rw [htop] at hp1right
        omega
      have hlo2i : (-2 : ℤ) ≤ p.2 - (o.2 + (L : ℤ) * q.2) := by omega
      have hhi2i : p.2 - (o.2 + (L : ℤ) * q.2) < (L : ℤ) + 2 := by
        have htop : o.2 + (L : ℤ) * (q.2 + 1) + 2 =
            o.2 + (L : ℤ) * q.2 + (L : ℤ) + 2 := by ring
        have hp2right := hp2.2
        rw [htop] at hp2right
        omega
      have hlo1 : -2 ≤ (p.1 : ℝ) - (o.1 + (L : ℤ) * q.1 : ℤ) := by
        exact_mod_cast hlo1i
      have hhi1 : (p.1 : ℝ) - (o.1 + (L : ℤ) * q.1 : ℤ) < (L : ℝ) + 2 := by
        exact_mod_cast hhi1i
      have hlo2 : -2 ≤ (p.2 : ℝ) - (o.2 + (L : ℤ) * q.2 : ℤ) := by
        exact_mod_cast hlo2i
      have hhi2 : (p.2 : ℝ) - (o.2 + (L : ℤ) * q.2 : ℤ) < (L : ℝ) + 2 := by
        exact_mod_cast hhi2i
      have hcoord1 : |(p.1 : ℝ) + 2 / 3 - (o.1 + (L : ℤ) * q.1 : ℤ)| ≤ (L : ℝ) + 3 := by
        apply abs_le.mpr
        constructor <;> nlinarith [hlo1, hhi1]
      have hcoord2 : |(p.2 : ℝ) + 1 / 3 - (o.2 + (L : ℤ) * q.2 : ℤ)| ≤ (L : ℝ) + 3 := by
        apply abs_le.mpr
        constructor <;> nlinarith [hlo2, hhi2]
      have hmetric := (periodDistance_comparison true
        (triangleCenter (blackVertex p))
        (realHex (o.1 + (L : ℤ) * q.1, o.2 + (L : ℤ) * q.2))).2
      change periodDistance true
          (triangleCenter (blackVertex p))
          (realHex (o.1 + (L : ℤ) * q.1, o.2 + (L : ℤ) * q.2)) ≤ _
      rw [show triangleCenter (blackVertex p) =
          ((p.1 : ℝ) + 2 / 3, (p.2 : ℝ) + 1 / 3) by
            simp [triangleCenter, blackVertex, latticePoint]] at hmetric
      rw [coordinateLength, Prod.fst_sub, Prod.snd_sub,
        realHex] at hmetric
      dsimp [realHex] at hmetric
      calc
        periodDistance true
            (triangleCenter (blackVertex p))
            (realHex (o.1 + (L : ℤ) * q.1, o.2 + (L : ℤ) * q.2)) ≤
          coordinateLength
            (triangleCenter (blackVertex p) -
              realHex (o.1 + (L : ℤ) * q.1, o.2 + (L : ℤ) * q.2)) := hmetric
        _ ≤ 2 * (L : ℝ) + 6 := by
          simp only [triangleCenter, blackVertex, latticePoint, realHex]
          dsimp [coordinateLength]
          nlinarith [hcoord1, hcoord2]
  apply hinj.mono
  intro p hp
  rcases hp with hp | hp
  · have hm := Finset.mem_product.mp (Finset.mem_coe.mp hp)
    have hm1 := Finset.mem_Ico.mp hm.1
    have hm2 := Finset.mem_Ico.mp hm.2
    have hleft : o.1 + (L : ℤ) * q.1 - 2 ≤ p.1 := by omega
    have hright : p.1 < o.1 + (L : ℤ) * (q.1 + 1) + 2 := by omega
    have hlow : o.2 + (L : ℤ) * q.2 - 2 ≤ p.2 := by omega
    have hhigh : p.2 < o.2 + (L : ℤ) * (q.2 + 1) + 2 := by omega
    change p ∈ W
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_Ico.mpr ⟨hleft, hright⟩,
      Finset.mem_Ico.mpr ⟨hlow, hhigh⟩⟩
  · obtain ⟨x, hx, hpx⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hp)
    obtain ⟨r, -, hr⟩ := Finset.mem_image.mp hpx
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hx)
    have hx₁' := Finset.mem_Ico.mp hx₁
    have hx₂' := Finset.mem_Ico.mp hx₂
    have hcoord : honeycombNeighborCoord x r ∈ W := by
      fin_cases r <;>
        simp [W, torusEntropyPatches_gridPatchChartWindow,
          honeycombNeighborCoord, honeycombOffset, Finset.mem_product,
          Finset.mem_Ico] at * <;> omega
    exact Finset.mem_coe.mpr (hr ▸ hcoord)

/-- Every vertex of a retained grid square has its coordinate in that
square's buffered local chart window. -/
theorem torusEntropyPatches_gridSquare_coordinate_mem_window
    (L : ℕ+) (o q : HexCoord) (v : HexVertex)
    (hv : v ∈ selectedPatchGridSquare L o q) :
    v.1 ∈ torusEntropyPatches_gridPatchChartWindow L o q := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := (mem_selectedPatchGridSquare L o q v).mp hv
  apply Finset.mem_product.mpr
  constructor
  · apply Finset.mem_Ico.mpr
    constructor
    · omega
    · omega
  · apply Finset.mem_Ico.mpr
    constructor
    · omega
    · omega

/-- Every patch in an entropy support copied to a retained grid square is
contained in that square's buffered injective chart. -/
theorem torusEntropyPatches_supportOnGrid_patchCharts
    (T : RGTorusShape) (H : ℝ) (hH : 0 < H)
    (hshape : rgTorusShapeNorm T ≤ H) (L : ℕ+) (o : HexCoord)
    (Q : Finset HexCoord) (M : Dimers.PlaneHoneycombMatching)
    (hsmall : 4 * (L : ℝ) + 12 < (T.scale : ℝ) / (3 * H)) :
    ∀ p : Fin (Fintype.card Q),
      ∃ V : Finset HexCoord,
        Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
          ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
            (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) ∧
        ∀ i, (selectedPatchSupportOnGrid L o Q M).patch i = some p →
          (selectedPatchSupportOnGrid L o Q M).black i ∈ V ∧
          (selectedPatchSupportOnGrid L o Q M).white i ∈ V := by
  intro p
  let q := (Fintype.equivFin Q).symm p
  let V := torusEntropyPatches_gridPatchChartWindow L o q.val
  refine ⟨V, ?_, ?_⟩
  · exact torusEntropyPatches_gridPatchChartWindow_injOn T H hH hshape L o q.val hsmall
  · intro i hi
    have hindex : (finProdFinEquiv.symm i).2 = p := by
      simpa [selectedPatchSupportOnGrid, SelectedPatchSupport.copies] using hi
    have hindex' : i.modNat = p := by simpa using hindex
    have hblackBase := selectedPatch_entropyBlack_mem_square L M
      (finProdFinEquiv.symm i).1
    have hwhiteBase := selectedPatch_entropyWhite_mem_square L M
      (finProdFinEquiv.symm i).1
    have hblackSquare : blackVertex ((selectedPatchSupportOnGrid L o Q M).black i) ∈
        selectedPatchGridSquare L o q.val := by
      have heq : blackVertex ((selectedPatchSupportOnGrid L o Q M).black i) =
          translateHex (selectedPatchGridOrigin L o q.val)
            (blackVertex ((selectedPatchSupportOfEntropy L M).black
              (finProdFinEquiv.symm i).1)) := by
        simp [selectedPatchSupportOnGrid, SelectedPatchSupport.copies,
          selectedPatchGridOrigin, translateHex, blackVertex, q, hindex']
      rw [heq]
      exact selectedPatch_entropySquare_translate L o q.val
        (blackVertex ((selectedPatchSupportOfEntropy L M).black
          (finProdFinEquiv.symm i).1)) hblackBase
    have hwhiteSquare : whiteVertex ((selectedPatchSupportOnGrid L o Q M).white i) ∈
        selectedPatchGridSquare L o q.val := by
      have heq : whiteVertex ((selectedPatchSupportOnGrid L o Q M).white i) =
          translateHex (selectedPatchGridOrigin L o q.val)
            (whiteVertex ((selectedPatchSupportOfEntropy L M).white
              (finProdFinEquiv.symm i).1)) := by
        simp [selectedPatchSupportOnGrid, SelectedPatchSupport.copies,
          selectedPatchGridOrigin, translateHex, whiteVertex, q, hindex']
      rw [heq]
      exact selectedPatch_entropySquare_translate L o q.val
        (whiteVertex ((selectedPatchSupportOfEntropy L M).white
          (finProdFinEquiv.symm i).1)) hwhiteBase
    constructor
    · have hcoord := torusEntropyPatches_gridSquare_coordinate_mem_window
        L o q.val _ hblackSquare
      simpa [V, blackVertex] using hcoord
    · have hcoord := torusEntropyPatches_gridSquare_coordinate_mem_window
        L o q.val _ hwhiteSquare
      simpa [V, whiteVertex] using hcoord

/-- The actual torus Berezin patch matrix and the planar entropy-patch
matrix have equal determinant absolute values when each selected patch has
its own injective cut-open chart. -/
theorem torusEntropyPatches_patchMatrix_det_abs_eq_of_patchCharts
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    {n t : ℕ} (S : SelectedPatchSupport n t)
    (hB : Set.range S.black =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).black : Set HexCoord))
    (hW : Set.range S.white =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).white : Set HexCoord))
    (hcharts : ∀ p : Fin t, ∃ V : Finset HexCoord,
      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
          (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) ∧
      ∀ i, S.patch i = some p → S.black i ∈ V ∧ S.white i ∈ V) :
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
          B, DL, DR, selectedPatchMatrix, hi,
          Matrix.diagonal_mul, Matrix.mul_diagonal]
      · simp [rgTorusPatchMatrix, ST, torusEntropyPatches_quotientPatchSupport,
          B, DL, DR, selectedPatchMatrix, hi, hij,
          Matrix.diagonal_mul, Matrix.mul_diagonal]
    · by_cases hij : S.patch j = S.patch i
      · have hj : S.patch j ≠ none := by rw [hij]; exact hi
        obtain ⟨p, hpi⟩ := Option.ne_none_iff_exists'.mp hi
        have hpj : S.patch j = some p := hij.trans hpi
        obtain ⟨V, hchart, hmem⟩ := hcharts p
        have hentry := torusEntropyPatches_actualKernel_gaugeEntry T w y
          hy0 hy1 hy2 V hchart (S.black i) (S.white j)
          (hmem i hpi).1 (hmem j hpj).2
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
## Statement — `torusEntropyPatches_chart_injOn_of_ball`

Lean statement, verbatim:

```lean
theorem torusEntropyPatches_chart_injOn_of_ball
    (T : RGTorusShape) (H r : ℝ) (hH : 0 < H)
    (hshape : rgTorusShapeNorm T ≤ H)
    (hr : 2 * r < (T.scale : ℝ) / (3 * H))
    (center : DiagonalPoint) (W : Set HexCoord)
    (hbound : ∀ p ∈ W,
      periodDistance true (triangleCenter (blackVertex p)) center ≤ r) :
    Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis)) W
```

* `T`, `H`, `hH`, `hshape`, and `hr` give the bounded-shape systole chart.
* `center`, `W`, and `hbound` put all black triangle representatives for coordinates in the window in one chart ball.
* Conclusion: the coordinate quotient projection is injective on `W`.
* Source mapping: local chart injectivity on retained squares, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].
-/

/-!
## Statement — `torusEntropyPatches_gridPatchChartWindow_injOn`

Lean statement, verbatim:

```lean
theorem torusEntropyPatches_gridPatchChartWindow_injOn
    (T : RGTorusShape) (H : ℝ) (hH : 0 < H)
    (hshape : rgTorusShapeNorm T ≤ H)
    (L : ℕ+) (o q : HexCoord)
    (hsmall : 4 * (L : ℝ) + 12 < (T.scale : ℝ) / (3 * H)) :
    Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (((torusEntropyPatches_gridPatchChartWindow L o q : Finset HexCoord) : Set HexCoord) ∪
        (((torusEntropyPatches_gridPatchChartWindow L o q).biUnion (fun p =>
          Finset.univ.image (fun r : Fin 3 => honeycombNeighborCoord p r)) :
            Finset HexCoord) : Set HexCoord))
```

* `T`, `H`, `hH`, and `hshape` give the bounded-shape torus and its uniform local chart bound.
* `L`, `o`, and `q` specify one translated square in the finite planar grid.
* `hsmall` places the square and its radius-one neighbor shell inside a sub-systolic ball.
* The conclusion gives quotient injectivity on the chart window and its neighbor shell.
* Source mapping: local chart injectivity for each retained square, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].
-/

/-!
## Statement — `torusEntropyPatches_patchMatrix_det_abs_eq_of_patchCharts`

Lean statement, verbatim:

```lean
theorem torusEntropyPatches_patchMatrix_det_abs_eq_of_patchCharts
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    {n t : ℕ} (S : SelectedPatchSupport n t)
    (hB : Set.range S.black =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).black : Set HexCoord))
    (hW : Set.range S.white =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).white : Set HexCoord))
    (hcharts : ∀ p : Fin t, ∃ V : Finset HexCoord,
      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
          (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) ∧
      ∀ i, S.patch i = some p → S.black i ∈ V ∧ S.white i ∈ V) :
    ‖(rgTorusPatchMatrix
      (torusEntropyPatches_quotientPatchSupport T a b P S hB hW)
      (torusEntropyPatches_actualBerezinPatchKernel T w y)).det‖ =
      ‖(selectedPatchMatrix S (rgLiquidWeights_swapAC w)).det‖
```

* `T`, `P`, and `a`, `b` specify the quotient torus, pattern, and translated cut.
* `w`, `y`, and the three phase conditions fix the coefficients and unitary twists.
* `S`, `hB`, and `hW` specify the balanced patch support on the finite cut-open matching.
* `hcharts` supplies a separate injective chart containing both color lists for each patch.
* The conclusion identifies the actual torus determinant absolute value with its planar counterpart.
* Source mapping: per-square flat unitary gauge, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].

## Statement — `torusEntropyPatches_gridSquare_coordinate_mem_window`

Lean statement verbatim:

```lean
theorem torusEntropyPatches_gridSquare_coordinate_mem_window
    (L : ℕ+) (o q : HexCoord) (v : HexVertex)
    (hv : v ∈ selectedPatchGridSquare L o q) :
    v.1 ∈ torusEntropyPatches_gridPatchChartWindow L o q
```

* Grid length, anchor, and square index: `(L : ℕ+) (o q : HexCoord)`.
* Candidate vertex and square-membership hypothesis: `(v : HexVertex) (hv : ...)`.
* Buffered chart-window conclusion: `v.1 ∈ torusEntropyPatches_gridPatchChartWindow L o q`.

## Statement — `torusEntropyPatches_supportOnGrid_patchCharts`

Lean statement verbatim:

```lean
theorem torusEntropyPatches_supportOnGrid_patchCharts
    (T : RGTorusShape) (H : ℝ) (hH : 0 < H)
    (hshape : rgTorusShapeNorm T ≤ H) (L : ℕ+) (o : HexCoord)
    (Q : Finset HexCoord) (M : Dimers.PlaneHoneycombMatching)
    (hsmall : 4 * (L : ℝ) + 12 < (T.scale : ℝ) / (3 * H)) :
    ∀ p : Fin (Fintype.card Q),
      ∃ V : Finset HexCoord,
        Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
          ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
            (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) ∧
        ∀ i, (selectedPatchSupportOnGrid L o Q M).patch i = some p →
          (selectedPatchSupportOnGrid L o Q M).black i ∈ V ∧
          (selectedPatchSupportOnGrid L o Q M).white i ∈ V
```

* Torus shape and bounded local chart: `T`, `H`, `hH`, `hshape`, and `hsmall`.
* Patch side and anchor: `L` and `o`.
* Finite retained grid and planar matching: `Q` and `M`.
* Quantified retained patch: `∀ p : Fin (Fintype.card Q)`.
* Local chart and endpoint membership: the two conjuncts under `∃ V` give injective projection with its neighbor shell and place both color endpoints of every index labeled `p` in `V`.
-/
