-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusEntropyPatchesGridAssembly
public import TiltedIsing.Impl.RG.TorusEntropyPatchesMatrixBlocks
public import TiltedIsing.Impl.RG.SelectedPatchEntropyMatrix
public import TiltedIsing.Impl.Dimers.EntropyTorusEntropyLimit
public import TiltedIsing.Impl.RG.TorusEntropyPatches
public import TiltedIsing.Impl.RG.TorusFatTransformationExterior

import Mathlib.Tactic

/-! # Assemble the torus entropy-patch transformation

Lemma 5.14 [`lem:torus-entropy-patches`]. This module connects the cut-open finite matching,
`fatCoverage`, the planar entropy patch, and the actual canonical-completion
Berezin kernel on each selected local chart.
-/

public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers Grassmann MeasureTheory

/-- Apply `fatCoverage` to a finite cut-open matching, assemble the retained
grid blocks with an identity complement, and transfer the determinant and
exterior transformation to the actual torus Berezin matrix (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]).
The planar entropy gain and retained finite cells are explicit proof inputs
to this carrier assembly. -/
private theorem torusEntropyPatches_cutOpenGridAssembly_of_shape
    (H : ℝ) (hH : 0 < H)
    (T : RGTorusShape) (hshape : rgTorusShapeNorm T ≤ H) (P : RGTorusPattern T)
    (w : LiquidHoneycombWeights) (η : ℝ) (hη : 0 < η)
    (L : ℕ+) (hsmall : 4 * (L : ℝ) + 12 < (T.scale : ℝ) / (3 * H))
    (hlarge : 32 ≤ η * (L : ℝ))
    (M : Dimers.PlaneHoneycombMatching)
    (hgain : Real.exp ((freeDimerPressure (rgLiquidWeights_swapAC w) -
      min (min η 1) (η / (|freeDimerPressure w| + 1)) / 2) * (L : ℝ)^2) ≤
        ‖(selectedPatchMatrix (selectedPatchSupportOfEntropy L M)
          (rgLiquidWeights_swapAC w)).det‖)
    (a b : ℝ) (cells : Finset HexCoord)
    (hcell : ∀ q ∈ cells, cellTriangles L q ⊆ triangleSupport
      (torusEntropyPatches_cutOpenSelectedPattern T a b P).tiles)
    (hmiss : ((triangleSupport
        (torusEntropyPatches_cutOpenSelectedPattern T a b P).tiles \
          cells.biUnion (cellTriangles L)).card : ℝ) ≤
        (min (min η 1) (η / (|freeDimerPressure w| + 1)) / 2) *
          (torusEntropyPatches_cutOpenSelectedPattern T a b P).edges.card) :
    let Q := torusEntropyPatches_cutOpenSelectedPattern T a b P
    ∃ n t : ℕ, ∃ S : SelectedPatchSupport n t,
      ∃ ST : RGTorusPatchSupport T n t,
      n = P.1.card ∧
      ∃ (hB : Set.range S.black =
          ((torusEntropyPatches_cutOpenSelectedPattern T a b P).black : Set HexCoord))
        (hW : Set.range S.white =
          ((torusEntropyPatches_cutOpenSelectedPattern T a b P).white : Set HexCoord)),
        ST = torusEntropyPatches_quotientPatchSupport T a b P S hB hW ∧
        (∀ p : Fin t, ∃ V : Finset HexCoord,
          Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
            ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
              (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) ∧
          ∀ i, S.patch i = some p → S.black i ∈ V ∧ S.white i ∈ V) ∧
        (Fintype.card S.Residual : ℝ) ≤ η * P.1.card ∧
      (Fintype.card S.dual.Residual : ℝ) ≤ η * P.1.card ∧
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
        Real.exp ((freeDimerPressure w - η) * P.1.card) ≤
          ‖(rgTorusPatchMatrix ST
            (torusEntropyPatches_actualBerezinPatchKernel T w y)).det‖ ∧
        ∀ (N : ℕ) (bvec v : Fin n → GeneratorSpace N) (weight : ℂ),
          weight • (ExteriorAlgebra.ιMulti ℂ n bvec * ExteriorAlgebra.ιMulti ℂ n v) =
            (weight / (rgTorusPatchMatrix ST
              (torusEntropyPatches_actualBerezinPatchKernel T w y)).det) •
              (ExteriorAlgebra.ιMulti ℂ n
                (fun i => ∑ j, rgTorusPatchMatrix ST
                  (torusEntropyPatches_actualBerezinPatchKernel T w y) j i • bvec j) *
                ExteriorAlgebra.ιMulti ℂ n v) := by
  classical
  let Q := torusEntropyPatches_cutOpenSelectedPattern T a b P
  let γ := min (min η 1) (η / (|freeDimerPressure w| + 1))
  let w' := rgLiquidWeights_swapAC w
  have hp' : freeDimerPressure w' = freeDimerPressure w :=
    freeDimerPressure_rgLiquidWeights_swapAC w
  have htiles : Q.tiles = rgTorusCutOpenPlanarEdges T a b P := by
    simpa [Q] using torusEntropyPatches_cutOpenSelectedPattern_tiles T a b P
  have hmissGrid :
      ((triangleSupport Q.tiles \ cells.biUnion (cellTriangles L))).card ≤
        (γ / 2) * Q.edges.card := by
    simpa [Q, γ] using hmiss
  have hmissGrid' :
      ((triangleSupport Q.tiles \ cells.biUnion (cellTriangles L))).card ≤
        (min (min η 1) (η / (|freeDimerPressure w'| + 1)) / 2) * Q.edges.card := by
    simpa [hp'] using hmissGrid
  have hgain' : Real.exp ((freeDimerPressure w' -
      min (min η 1) (η / (|freeDimerPressure w'| + 1)) / 2) * (L : ℝ)^2) ≤
      ‖(selectedPatchMatrix (selectedPatchSupportOfEntropy L M) w').det‖ := by
    simpa [w', hp'] using hgain
  obtain ⟨n, t, S, hn, hB, hW, hdet, hres, hdual, hcharts⟩ :=
    torusEntropyPatches_gridAssembly T H hH hshape
      L hsmall Q cells hcell M w' η hη hmissGrid' hgain' hlarge
  have hQcard : Q.edges.card = P.1.card := by
    calc
      Q.edges.card = Q.tiles.card := (selectedPatchPattern_tiles_card Q).symm
      _ = (rgTorusCutOpenPlanarEdges T a b P).card := by rw [htiles]
      _ = P.1.card := rgTorusCutOpenPlanarEdges_card T a b P
  have hnP : n = P.1.card := hn.trans hQcard
  have hresP : (Fintype.card S.Residual : ℝ) ≤ η * P.1.card := by
    rw [← hQcard]
    exact hres
  have hdualP : (Fintype.card S.dual.Residual : ℝ) ≤ η * P.1.card := by
    rw [← hQcard]
    exact hdual
  let ST := torusEntropyPatches_quotientPatchSupport T a b P S hB hW
  refine ⟨n, t, S, ST, hnP, hB, hW, rfl, hcharts, hresP, hdualP, ?_⟩
  intro y hy0 hy1 hy2
  have hmatrix := torusEntropyPatches_patchMatrix_det_abs_eq_of_patchCharts
    T a b P w y hy0 hy1 hy2 S hB hW hcharts
  have hdetPlanar : Real.exp ((freeDimerPressure w - η) * P.1.card) ≤
      ‖(selectedPatchMatrix S w').det‖ := by
    have hgrid := hdet
    simpa [hp', hQcard] using hgrid
  have hmatrix' : ‖(rgTorusPatchMatrix ST
      (torusEntropyPatches_actualBerezinPatchKernel T w y)).det‖ =
      ‖(selectedPatchMatrix S w').det‖ := by
    simpa [ST] using hmatrix
  have hdetTorus : Real.exp ((freeDimerPressure w - η) * P.1.card) ≤
      ‖(rgTorusPatchMatrix ST
        (torusEntropyPatches_actualBerezinPatchKernel T w y)).det‖ := by
    calc
      _ ≤ ‖(selectedPatchMatrix S w').det‖ := hdetPlanar
      _ = ‖(rgTorusPatchMatrix ST
          (torusEntropyPatches_actualBerezinPatchKernel T w y)).det‖ := hmatrix'.symm
  refine ⟨hdetTorus, ?_⟩
  intro N bvec v weight
  have hdetne : (rgTorusPatchMatrix ST
      (torusEntropyPatches_actualBerezinPatchKernel T w y)).det ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hdetTorus
    have hpos : 0 < Real.exp ((freeDimerPressure w - η) * P.1.card) := Real.exp_pos _
    linarith
  exact rgTorusFat_exteriorTransformation_of_det_ne_zero ST
    (torusEntropyPatches_actualBerezinPatchKernel T w y) hdetne bvec v weight

/-- Specialize the bounded-shape estimate to an admissible family. -/
theorem torusEntropyPatches_cutOpenGridAssembly
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ F.tori) (P : RGTorusPattern T)
    (w : LiquidHoneycombWeights) (η : ℝ) (hη : 0 < η)
    (L : ℕ+) (hsmall : 4 * (L : ℝ) + 12 < (T.scale : ℝ) / (3 * F.shapeConstant))
    (hlarge : 32 ≤ η * (L : ℝ))
    (M : Dimers.PlaneHoneycombMatching)
    (hgain : Real.exp ((freeDimerPressure (rgLiquidWeights_swapAC w) -
      min (min η 1) (η / (|freeDimerPressure w| + 1)) / 2) * (L : ℝ)^2) ≤
        ‖(selectedPatchMatrix (selectedPatchSupportOfEntropy L M)
          (rgLiquidWeights_swapAC w)).det‖)
    (a b : ℝ) (cells : Finset HexCoord)
    (hcell : ∀ q ∈ cells, cellTriangles L q ⊆ triangleSupport
      (torusEntropyPatches_cutOpenSelectedPattern T a b P).tiles)
    (hmiss : ((triangleSupport
        (torusEntropyPatches_cutOpenSelectedPattern T a b P).tiles \
          cells.biUnion (cellTriangles L)).card : ℝ) ≤
        (min (min η 1) (η / (|freeDimerPressure w| + 1)) / 2) *
          (torusEntropyPatches_cutOpenSelectedPattern T a b P).edges.card) :
    let Q := torusEntropyPatches_cutOpenSelectedPattern T a b P
    ∃ n t : ℕ, ∃ S : SelectedPatchSupport n t,
      ∃ ST : RGTorusPatchSupport T n t,
      n = P.1.card ∧
      ∃ (hB : Set.range S.black =
          ((torusEntropyPatches_cutOpenSelectedPattern T a b P).black : Set HexCoord))
        (hW : Set.range S.white =
          ((torusEntropyPatches_cutOpenSelectedPattern T a b P).white : Set HexCoord)),
        ST = torusEntropyPatches_quotientPatchSupport T a b P S hB hW ∧
        (∀ p : Fin t, ∃ V : Finset HexCoord,
          Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
            ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
              (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) ∧
          ∀ i, S.patch i = some p → S.black i ∈ V ∧ S.white i ∈ V) ∧
        (Fintype.card S.Residual : ℝ) ≤ η * P.1.card ∧
      (Fintype.card S.dual.Residual : ℝ) ≤ η * P.1.card ∧
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
        Real.exp ((freeDimerPressure w - η) * P.1.card) ≤
          ‖(rgTorusPatchMatrix ST
            (torusEntropyPatches_actualBerezinPatchKernel T w y)).det‖ ∧
        ∀ (N : ℕ) (bvec v : Fin n → GeneratorSpace N) (weight : ℂ),
          weight • (ExteriorAlgebra.ιMulti ℂ n bvec * ExteriorAlgebra.ιMulti ℂ n v) =
            (weight / (rgTorusPatchMatrix ST
              (torusEntropyPatches_actualBerezinPatchKernel T w y)).det) •
              (ExteriorAlgebra.ιMulti ℂ n
                (fun i => ∑ j, rgTorusPatchMatrix ST
                  (torusEntropyPatches_actualBerezinPatchKernel T w y) j i • bvec j) *
                ExteriorAlgebra.ιMulti ℂ n v) :=
  torusEntropyPatches_cutOpenGridAssembly_of_shape F.shapeConstant F.shapeConstant_pos T
    (F.bounded_shape T hT) P w η hη L hsmall hlarge M hgain a b cells hcell hmiss

/-- A uniform upper bound for normalized liquid pressure, obtained from the
source Jensen representation and the bound on normalized edge weights
(§5.1 [`sec:fat-determinant`]). -/
theorem freeDimerPressure_le_log_two (w : LiquidHoneycombWeights) :
    freeDimerPressure w ≤ Real.log 2 := by
  rcases fatPatternPositivePressure w with ⟨hformula, hpos⟩
  let u := pressureRelabelFirstMax w
  have hformula' : freeDimerPressure w = (2 * Real.pi)⁻¹ *
      (∫ t in -Real.pi..Real.pi,
        Real.log (max 1 ‖(u.b : ℂ) + (u.c : ℂ) *
          Complex.exp (Complex.I * (t : ℂ))‖)) := by
    simpa [u] using hformula
  have hb : u.b ≤ 1 := by
    have h := le_trans (le_max_left u.b u.c)
      (le_max_right u.a (max u.b u.c))
    rw [u.max_eq_one] at h
    exact h
  have hc : u.c ≤ 1 := by
    have h := le_trans (le_max_right u.b u.c)
      (le_max_right u.a (max u.b u.c))
    rw [u.max_eq_one] at h
    exact h
  let f : ℝ → ℝ := fun t =>
    Real.log (max 1 ‖(u.b : ℂ) + (u.c : ℂ) *
      Complex.exp (Complex.I * (t : ℂ))‖)
  have hpoint (t : ℝ) : f t ≤ Real.log 2 := by
    have hexp : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    have hnorm : ‖(u.b : ℂ) + (u.c : ℂ) *
        Complex.exp (Complex.I * (t : ℂ))‖ ≤ 2 := by
      calc
        _ ≤ ‖(u.b : ℂ)‖ + ‖(u.c : ℂ) *
            Complex.exp (Complex.I * (t : ℂ))‖ := norm_add_le _ _
        _ = u.b + u.c := by
          simp [hexp, abs_of_nonneg u.b_pos.le,
            abs_of_nonneg u.c_pos.le]
        _ ≤ 2 := by linarith
    have hmax : max 1 ‖(u.b : ℂ) + (u.c : ℂ) *
        Complex.exp (Complex.I * (t : ℂ))‖ ≤ 2 :=
      max_le (by norm_num) hnorm
    dsimp [f]
    exact Real.log_le_log (by positivity) hmax
  have hfcont : Continuous f := by
    dsimp [f]
    apply Continuous.log
    · fun_prop
    · intro t
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hfi : IntervalIntegrable f volume (-Real.pi) Real.pi :=
    hfcont.intervalIntegrable _ _
  have hci : IntervalIntegrable (fun _ : ℝ => Real.log 2)
      volume (-Real.pi) Real.pi := intervalIntegrable_const
  have hint : (∫ t in -Real.pi..Real.pi, f t) ≤
      ∫ t in -Real.pi..Real.pi, Real.log 2 :=
    intervalIntegral.integral_mono_on (μ := volume) (a := -Real.pi)
      (b := Real.pi) (by linarith [Real.pi_pos]) hfi hci
      (fun t _ => hpoint t)
  rw [hformula']
  have hscale : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  calc
    (2 * Real.pi)⁻¹ * (∫ t in -Real.pi..Real.pi, f t) ≤
        (2 * Real.pi)⁻¹ * (∫ t in -Real.pi..Real.pi, Real.log 2) :=
      mul_le_mul_of_nonneg_left hint hscale
    _ = Real.log 2 := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
      field_simp
      ring

/-- The torus entropy-patch node (Lemma 5.14 [`lem:torus-entropy-patches`]), with the selected
charts and their actual quotient support. All thresholds work simultaneously
for every normalized liquid weight, including every compact liquid-slope set. -/
theorem torusEntropyPatchesNode_uniformWeights_of_shape
    (H : ℝ) (hH : 0 < H)
    (hexistence : FreeLiquidLawExistenceInput)
    (hInput : HoneycombTorusParitySignInput)
    (η : ℝ) (hη : 0 < η) :
    ∃ ε₀ R₀ : {x : ℝ // 0 < x},
      ∀ (ε R : {x : ℝ // 0 < x}), ε.1 ≤ ε₀.1 → R₀.1 ≤ R.1 →
        ∃ N₀ : ℕ, ∀ (w : LiquidHoneycombWeights) (T : RGTorusShape),
          rgTorusShapeNorm T ≤ H → N₀ ≤ T.scale →
          ∀ P : RGTorusPattern T, rgIsFatTorusPattern T P ε R →
            ∃ a b : ℝ, ∃ n t : ℕ,
              ∃ S : SelectedPatchSupport n t,
              ∃ ST : RGTorusPatchSupport T n t,
                n = P.1.card ∧
                ∃ (hB : Set.range S.black =
                    ((torusEntropyPatches_cutOpenSelectedPattern T a b P).black : Set HexCoord))
                  (hW : Set.range S.white =
                    ((torusEntropyPatches_cutOpenSelectedPattern T a b P).white : Set HexCoord)),
                  ST = torusEntropyPatches_quotientPatchSupport T a b P S hB hW ∧
                  (∀ p : Fin t, ∃ V : Finset HexCoord,
                    Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
                      ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
                        (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) ∧
                    ∀ i, S.patch i = some p → S.black i ∈ V ∧ S.white i ∈ V) ∧
                  (Fintype.card S.Residual : ℝ) ≤ η * P.1.card ∧
                (Fintype.card S.dual.Residual : ℝ) ≤ η * P.1.card ∧
                ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
                  Real.exp ((freeDimerPressure w - η) * P.1.card) ≤
                    ‖(rgTorusPatchMatrix ST
                      (torusEntropyPatches_actualBerezinPatchKernel T w y)).det‖ ∧
                  ∀ (N : ℕ) (bvec v : Fin n → GeneratorSpace N) (weight : ℂ),
                    weight • (ExteriorAlgebra.ιMulti ℂ n bvec * ExteriorAlgebra.ιMulti ℂ n v) =
                      (weight / (rgTorusPatchMatrix ST
                        (torusEntropyPatches_actualBerezinPatchKernel T w y)).det) •
                        (ExteriorAlgebra.ιMulti ℂ n
                          (fun i => ∑ j, rgTorusPatchMatrix ST
                            (torusEntropyPatches_actualBerezinPatchKernel T w y) j i • bvec j) *
                          ExteriorAlgebra.ιMulti ℂ n v) := by
  classical
  let γ := min (min η 1) (η / (Real.log 2 + 1))
  have hγpos : 0 < γ := by
    dsimp [γ]
    exact lt_min (lt_min hη (by norm_num)) (div_pos hη (by positivity))
  let δ := γ / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨Lmin, hLmin⟩ := selectedPatchSupportOfEntropy_gain_of_externalInputs
    hexistence (freeLiquidEntropyPressure_discharge_of_paritySignInput hInput)
    δ hδ
  obtain ⟨Lnat, hLnat⟩ := exists_nat_gt (max (Lmin : ℝ) (32 / η))
  have hLnatPos : 0 < Lnat := by
    have hgt := lt_of_le_of_lt (le_max_right (Lmin : ℝ) (32 / η)) hLnat
    have hpositive : (0 : ℝ) < 32 / η := by positivity
    exact Nat.pos_of_ne_zero (by
      intro hz
      simp [hz] at hgt
      linarith)
  let L : ℕ+ := ⟨Lnat, hLnatPos⟩
  have hLmin' : Lmin ≤ L := by
    exact_mod_cast (lt_of_le_of_lt (le_max_left (Lmin : ℝ) (32 / η)) hLnat).le
  have hLlarge : 32 ≤ η * (L : ℝ) := by
    have hgt := lt_of_le_of_lt (le_max_right (Lmin : ℝ) (32 / η)) hLnat
    have hdiv := (div_lt_iff₀ hη).mp hgt
    change 32 ≤ η * (Lnat : ℝ)
    nlinarith [hdiv]
  obtain ⟨εcov, Rcov, hεcov, hRcov, hcoverage⟩ :=
    torusEntropyPatches_cover_liftedPattern (γ / 4) (by positivity) L
  let εcovPos : {x : ℝ // 0 < x} := ⟨εcov, hεcov⟩
  let RcovPos : {x : ℝ // 0 < x} := ⟨Rcov, hRcov⟩
  let ε₀ : {x : ℝ // 0 < x} := ⟨εcov / 2, by positivity⟩
  let R₀ : {x : ℝ // 0 < x} := RcovPos
  refine ⟨ε₀, R₀, ?_⟩
  intro ε R hε hR
  -- The scale threshold may depend on the fixed fat radius, as in the source order.
  let X := 12 * H * (2 * R.1 + 20)
  let Narea := 2 * 1025 * X / εcov
  let Ncut := 6 * H * (R.1 + 10)
  let Ngrid := 3 * H * (4 * (L : ℝ) + 12)
  let Nreal := max (max Narea Ncut) Ngrid
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt Nreal
  refine ⟨N₀, ?_⟩
  intro w T hshape hscale P hfat
  let γw := min (min η 1) (η / (|freeDimerPressure w| + 1))
  have hγle : γ ≤ γw := by
    have hpressure := freeDimerPressure_le_log_two w
    have hpressurePos := (fatPatternPositivePressure w).2
    have habs : |freeDimerPressure w| = freeDimerPressure w :=
      abs_of_pos hpressurePos
    have hden : |freeDimerPressure w| + 1 ≤ Real.log 2 + 1 := by
      rw [habs]
      linarith
    have hquot : η / (Real.log 2 + 1) ≤
        η / (|freeDimerPressure w| + 1) :=
      div_le_div_of_nonneg_left hη.le (by positivity) hden
    dsimp [γ, γw]
    exact min_le_min le_rfl hquot
  have hscaleReal : Nreal < (T.scale : ℝ) := by
    exact lt_of_lt_of_le hN₀ (by exact_mod_cast hscale)
  have hNarea : Narea < (T.scale : ℝ) := by
    have hle : Narea ≤ Nreal := by
      dsimp [Nreal]
      exact le_trans (le_max_left Narea Ncut) (le_max_left (max Narea Ncut) Ngrid)
    exact lt_of_le_of_lt hle hscaleReal
  have hNcut : Ncut < (T.scale : ℝ) := by
    have hle : Ncut ≤ Nreal := by
      dsimp [Nreal]
      exact le_trans (le_max_right Narea Ncut) (le_max_left (max Narea Ncut) Ngrid)
    exact lt_of_le_of_lt hle hscaleReal
  have hNgrid : Ngrid < (T.scale : ℝ) := by
    have hle : Ngrid ≤ Nreal := by
      dsimp [Nreal]
      exact le_max_right (max Narea Ncut) Ngrid
    exact lt_of_le_of_lt hle hscaleReal
  have hscalePos : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hcutSmall : 2 * (R.1 + 10) < (T.scale : ℝ) / (3 * H) := by
    apply (lt_div_iff₀ (by positivity : 0 < 3 * H)).2
    dsimp [Ncut] at hNcut
    nlinarith [hNcut]
  have hgridSmall : 4 * (L : ℝ) + 12 <
      (T.scale : ℝ) / (3 * H) := by
    apply (lt_div_iff₀ (by positivity : 0 < 3 * H)).2
    dsimp [Ngrid] at hNgrid
    nlinarith [hNgrid]
  obtain ⟨τ, hcutfat⟩ := torusEntropyPatches_cutOpenFinitePattern_isFat_of_areaAverage
    T H hH hshape P ε R hfat hcutSmall
  let ab := rgTorusCutPhaseRealRepresentatives τ
  let qfat := X / (T.scale : ℝ)
  have hX : 0 < X := by
    dsimp [X]
    have hκ : 0 < 2 * R.1 + 20 := by linarith [R.2]
    have h12 : (0 : ℝ) < 12 := by norm_num
    exact mul_pos (mul_pos h12 hH) hκ
  have hqfat : 0 < qfat := by dsimp [qfat]; exact div_pos hX hscalePos
  have h64 : (0 : ℝ) < 64 := by norm_num
  have h16 : (0 : ℝ) < 16 := by norm_num
  let εcut : {x : ℝ // 0 < x} :=
    ⟨ε.1 + qfat + 64 * (16 * qfat), by
      exact add_pos (add_pos ε.2 hqfat)
        (mul_pos h64 (mul_pos h16 hqfat))⟩
  have hratio : 1025 * qfat ≤ εcov / 2 := by
    have hnum : 2 * 1025 * X < εcov * (T.scale : ℝ) := by
      have hquot := (div_lt_iff₀ hεcov).mp hNarea
      dsimp [Narea, X, qfat] at hquot
      nlinarith [hquot]
    have hratio' : (1025 * X) / (T.scale : ℝ) ≤ εcov / 2 := by
      apply (div_le_iff₀ hscalePos).2
      dsimp [X, qfat] at hnum ⊢
      nlinarith [hnum]
    simpa [qfat, X, mul_div_assoc] using hratio'
  have hεcut : εcut.1 ≤ εcov := by
    have hεsmall : ε.1 ≤ εcov / 2 := by
      dsimp [ε₀] at hε
      exact hε
    dsimp [εcut, qfat]
    nlinarith [hεsmall, hratio]
  have hcutfat' : IsFat (coveredRegion
      (rgTorusCutOpenPlanarEdges T ab.1 ab.2 P : Set _)) εcut R := by
    simpa [εcut, qfat, X, ab] using hcutfat
  let Q := torusEntropyPatches_cutOpenSelectedPattern T ab.1 ab.2 P
  have hfatCoverage : IsFat (coveredRegion (Q.tiles : Set _)) εcovPos R := by
    have hεmono : εcut.1 ≤ εcovPos.1 := by simpa [εcovPos] using hεcut
    have hmono := hcutfat'.mono_error hεmono
    simpa [Q, torusEntropyPatches_cutOpenSelectedPattern_tiles] using hmono
  obtain ⟨cells, hcell, _, hmiss, _⟩ := hcoverage Q.tiles
    (selectedPatchPattern_tiles_adjacent Q) εcovPos R
    (by dsimp [ε₀, εcovPos]; linarith) (by simpa [R₀, RcovPos] using hR) hfatCoverage
  have hmissGrid : ((triangleSupport Q.tiles \
      cells.biUnion (cellTriangles L)).card : ℝ) ≤ (γ / 2) * Q.edges.card := by
    have htri := selectedPatchPattern_triangleSupport_card Q
    rw [htri] at hmiss
    norm_num [Nat.cast_mul] at hmiss
    nlinarith [hmiss]
  have hmissGridW : ((triangleSupport Q.tiles \
      cells.biUnion (cellTriangles L)).card : ℝ) ≤ (γw / 2) * Q.edges.card := by
    have hcard : 0 ≤ (Q.edges.card : ℝ) := Nat.cast_nonneg _
    nlinarith [hmissGrid, hγle]
  let w' := rgLiquidWeights_swapAC w
  obtain ⟨M, hgain⟩ := hLmin L hLmin' w'
  have hgainBase : Real.exp ((freeDimerPressure w' - γ / 2) * (L : ℝ)^2) ≤
      ‖(selectedPatchMatrix (selectedPatchSupportOfEntropy L M) w').det‖ := by
    simpa [δ, γ] using hgain
  have hgainGrid : Real.exp ((freeDimerPressure w' - γw / 2) * (L : ℝ)^2) ≤
      ‖(selectedPatchMatrix (selectedPatchSupportOfEntropy L M) w').det‖ := by
    calc
      _ ≤ Real.exp ((freeDimerPressure w' - γ / 2) * (L : ℝ)^2) := by
        apply Real.exp_le_exp.mpr
        nlinarith [hγle, sq_nonneg (L : ℝ)]
      _ ≤ _ := hgainBase
  have hgainInput : Real.exp ((freeDimerPressure (rgLiquidWeights_swapAC w) -
      min (min η 1) (η / (|freeDimerPressure w| + 1)) / 2) * (L : ℝ)^2) ≤
      ‖(selectedPatchMatrix (selectedPatchSupportOfEntropy L M)
        (rgLiquidWeights_swapAC w)).det‖ := by
    simpa [w', γw, freeDimerPressure_rgLiquidWeights_swapAC] using hgainGrid
  obtain ⟨n, t, S, ST, hn, hB, hW, hST, hcharts, hres, hdual, htransform⟩ :=
    torusEntropyPatches_cutOpenGridAssembly_of_shape H hH T hshape P w η hη L hgridSmall
      hLlarge M hgainInput ab.1 ab.2 cells hcell hmissGridW
  exact ⟨ab.1, ab.2, n, t, S, ST, hn, hB, hW, hST, hcharts, hres, hdual, htransform⟩

/-- Specialize the bounded-shape estimate to an admissible family. -/
theorem torusEntropyPatchesNode_uniformWeights_of_paritySignInput
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput)
    (hInput : HoneycombTorusParitySignInput)
    (η : ℝ) (hη : 0 < η) :
    ∃ ε₀ R₀ : {x : ℝ // 0 < x},
      ∀ (ε R : {x : ℝ // 0 < x}), ε.1 ≤ ε₀.1 → R₀.1 ≤ R.1 →
        ∃ N₀ : ℕ, ∀ (w : LiquidHoneycombWeights) (T : RGTorusShape),
          T ∈ F.tori → N₀ ≤ T.scale →
          ∀ P : RGTorusPattern T, rgIsFatTorusPattern T P ε R →
            ∃ a b : ℝ, ∃ n t : ℕ,
              ∃ S : SelectedPatchSupport n t,
              ∃ ST : RGTorusPatchSupport T n t,
                n = P.1.card ∧
                ∃ (hB : Set.range S.black =
                    ((torusEntropyPatches_cutOpenSelectedPattern T a b P).black : Set HexCoord))
                  (hW : Set.range S.white =
                    ((torusEntropyPatches_cutOpenSelectedPattern T a b P).white : Set HexCoord)),
                  ST = torusEntropyPatches_quotientPatchSupport T a b P S hB hW ∧
                  (∀ p : Fin t, ∃ V : Finset HexCoord,
                    Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
                      ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
                        (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) ∧
                    ∀ i, S.patch i = some p → S.black i ∈ V ∧ S.white i ∈ V) ∧
                  (Fintype.card S.Residual : ℝ) ≤ η * P.1.card ∧
                (Fintype.card S.dual.Residual : ℝ) ≤ η * P.1.card ∧
                ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
                  Real.exp ((freeDimerPressure w - η) * P.1.card) ≤
                    ‖(rgTorusPatchMatrix ST
                      (torusEntropyPatches_actualBerezinPatchKernel T w y)).det‖ ∧
                  ∀ (N : ℕ) (bvec v : Fin n → GeneratorSpace N) (weight : ℂ),
                    weight • (ExteriorAlgebra.ιMulti ℂ n bvec * ExteriorAlgebra.ιMulti ℂ n v) =
                      (weight / (rgTorusPatchMatrix ST
                        (torusEntropyPatches_actualBerezinPatchKernel T w y)).det) •
                        (ExteriorAlgebra.ιMulti ℂ n
                          (fun i => ∑ j, rgTorusPatchMatrix ST
                            (torusEntropyPatches_actualBerezinPatchKernel T w y) j i • bvec j) *
                          ExteriorAlgebra.ιMulti ℂ n v) :=
  by
  obtain ⟨ε₀, R₀, h⟩ := torusEntropyPatchesNode_uniformWeights_of_shape F.shapeConstant
    F.shapeConstant_pos hexistence hInput η hη
  refine ⟨ε₀, R₀, fun ε R hε hR => ?_⟩
  obtain ⟨N₀, hN₀⟩ := h ε R hε hR
  exact ⟨N₀, fun w T hT => hN₀ w T (F.bounded_shape T hT)⟩

/-- The fixed-weight determinant and exterior-product corollary for normalized
liquid weights in an admissible bounded-shape family (Lemma 5.14 [`lem:torus-entropy-patches`]).
The output covers winding and full-torus patterns as well as contractible
ones. -/
theorem torusEntropyPatchesNode_of_paritySignInput
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput)
    (hInput : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (η : ℝ) (hη : 0 < η) :
    ∃ ε₀ R₀ : {x : ℝ // 0 < x},
      ∀ (ε R : {x : ℝ // 0 < x}), ε.1 ≤ ε₀.1 → R₀.1 ≤ R.1 →
        ∃ N₀ : ℕ, ∀ (T : RGTorusShape), T ∈ F.tori → N₀ ≤ T.scale →
          ∀ P : RGTorusPattern T, rgIsFatTorusPattern T P ε R →
            ∃ a b : ℝ, ∃ n t : ℕ,
              ∃ S : SelectedPatchSupport n t,
              ∃ ST : RGTorusPatchSupport T n t,
                n = P.1.card ∧
                Set.range S.black =
                  ((torusEntropyPatches_cutOpenSelectedPattern T a b P).black : Set HexCoord) ∧
                Set.range S.white =
                  ((torusEntropyPatches_cutOpenSelectedPattern T a b P).white : Set HexCoord) ∧
                (Fintype.card S.Residual : ℝ) ≤ η * P.1.card ∧
                (Fintype.card S.dual.Residual : ℝ) ≤ η * P.1.card ∧
                ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
                  Real.exp ((freeDimerPressure w - η) * P.1.card) ≤
                    ‖(rgTorusPatchMatrix ST
                      (torusEntropyPatches_actualBerezinPatchKernel T w y)).det‖ ∧
                  ∀ (N : ℕ) (bvec v : Fin n → GeneratorSpace N) (weight : ℂ),
                    weight • (ExteriorAlgebra.ιMulti ℂ n bvec * ExteriorAlgebra.ιMulti ℂ n v) =
                      (weight / (rgTorusPatchMatrix ST
                        (torusEntropyPatches_actualBerezinPatchKernel T w y)).det) •
                        (ExteriorAlgebra.ιMulti ℂ n
                          (fun i => ∑ j, rgTorusPatchMatrix ST
                            (torusEntropyPatches_actualBerezinPatchKernel T w y) j i • bvec j) *
                          ExteriorAlgebra.ιMulti ℂ n v) := by
  obtain ⟨ε₀, R₀, huniform⟩ :=
    torusEntropyPatchesNode_uniformWeights_of_paritySignInput F hexistence hInput η hη
  refine ⟨ε₀, R₀, ?_⟩
  intro ε R hε hR
  obtain ⟨N₀, hpatch⟩ := huniform ε R hε hR
  refine ⟨N₀, ?_⟩
  intro T hT hN P hP
  obtain ⟨a, b, n, t, S, ST, hn, hB, hW, _, _, hres, hdual, htransform⟩ :=
    hpatch w T hT hN P hP
  exact ⟨a, b, n, t, S, ST, hn, hB, hW, hres, hdual, htransform⟩

end TiltedIsing.Impl.RG

end

/-!
## Statement — `torusEntropyPatches_cutOpenGridAssembly`

Lean statement, verbatim: see the declaration above. Its clauses map as follows.

* The actual planar entropy input is `M` and `hgain`, for the orientation-relabelled weights.
* The admissible-family bounded shape context is `F`, `hT`, and
  `F.bounded_shape T hT` in the proof.
* Fatness of the cut-open finite matching is `hcutfat`; `hε` and `hR`
  specialize the planar `fatCoverage` thresholds.
* Full support size and endpoint ranges are `n = P.1.card` and the two
  range equalities for `S`; `ST` is their actual quotient reindexing.
* Determinant gain is the norm inequality, equal to the source complex
  determinant absolute value.
* The exceptional black and dual form counts are `S.Residual` and
  `S.dual.Residual`.
* Arbitrary unitary twists are `y 0 = 1`, `‖y 1‖ = 1`, and `‖y 2‖ = 1`;
  the final universal identity is the actual torus exterior-product
  transformation.
* The selected local charts and twist-gauge determinant identity are
  provided by `torusEntropyPatches_patchMatrix_det_abs_eq_of_patchCharts`.
-/

/-!
## Statement — `freeDimerPressure_le_log_two`

Lean statement, verbatim:

```lean
theorem freeDimerPressure_le_log_two (w : LiquidHoneycombWeights) :
    freeDimerPressure w ≤ Real.log 2
```

* Normalized liquid weights: `w : LiquidHoneycombWeights` encodes strict
  positivity, the liquid triangle inequalities, and `max(a,b,c)=1`.
* Uniform bound: the conclusion bounds `freeDimerPressure w` by `log 2`,
  independently of the weight and hence on every compact liquid-slope set.
-/

/-!
## Statement — `lem:torus-entropy-patches`

```lean
theorem torusEntropyPatchesNode_uniformWeights_of_paritySignInput
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput)
    (hInput : HoneycombTorusParitySignInput)
    (η : ℝ) (hη : 0 < η) :
    ∃ ε₀ R₀ : {x : ℝ // 0 < x},
      ∀ (ε R : {x : ℝ // 0 < x}), ε.1 ≤ ε₀.1 → R₀.1 ≤ R.1 →
        ∃ N₀ : ℕ, ∀ (w : LiquidHoneycombWeights) (T : RGTorusShape),
          T ∈ F.tori → N₀ ≤ T.scale →
          ∀ P : RGTorusPattern T, rgIsFatTorusPattern T P ε R →
            ∃ a b : ℝ, ∃ n t : ℕ,
              ∃ S : SelectedPatchSupport n t,
              ∃ ST : RGTorusPatchSupport T n t,
                n = P.1.card ∧
                ∃ (hB : Set.range S.black =
                    ((torusEntropyPatches_cutOpenSelectedPattern T a b P).black : Set HexCoord))
                  (hW : Set.range S.white =
                    ((torusEntropyPatches_cutOpenSelectedPattern T a b P).white : Set HexCoord)),
                  ST = torusEntropyPatches_quotientPatchSupport T a b P S hB hW ∧
                  (∀ p : Fin t, ∃ V : Finset HexCoord,
                    Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
                      ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
                        (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) ∧
                    ∀ i, S.patch i = some p → S.black i ∈ V ∧ S.white i ∈ V) ∧
                  (Fintype.card S.Residual : ℝ) ≤ η * P.1.card ∧
                (Fintype.card S.dual.Residual : ℝ) ≤ η * P.1.card ∧
                ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
                  Real.exp ((freeDimerPressure w - η) * P.1.card) ≤
                    ‖(rgTorusPatchMatrix ST
                      (torusEntropyPatches_actualBerezinPatchKernel T w y)).det‖ ∧
                  ∀ (N : ℕ) (bvec v : Fin n → GeneratorSpace N) (weight : ℂ),
                    weight • (ExteriorAlgebra.ιMulti ℂ n bvec * ExteriorAlgebra.ιMulti ℂ n v) =
                      (weight / (rgTorusPatchMatrix ST
                        (torusEntropyPatches_actualBerezinPatchKernel T w y)).det) •
                        (ExteriorAlgebra.ιMulti ℂ n
                          (fun i => ∑ j, rgTorusPatchMatrix ST
                            (torusEntropyPatches_actualBerezinPatchKernel T w y) j i • bvec j) *
                          ExteriorAlgebra.ιMulti ℂ n v)
```

* `F` fixes the admissible bounded-shape torus family.
* `hexistence` and `hInput` are exactly the free-liquid and honeycomb-parity inputs.
* `η` and `hη` fix a positive tolerance.
* `ε₀`, `R₀` and `N₀` precede `w`, so all thresholds are uniform over
  normalized liquid weights. `N₀` may depend on the chosen `ε` and `R`.
* `T ∈ F.tori`, `N₀ ≤ T.scale` and `rgIsFatTorusPattern T P ε R`
  select sufficiently large tori and all their fat patterns, including
  winding patterns and the whole torus.
* `a,b` identify the cut. `hB,hW` identify the complete cut-open endpoint
  sets, and the equality for `ST` preserves those endpoints and patch labels
  in the quotient. Each `V` gives a patch chart injective on its coordinates
  and their honeycomb neighbors.
* `n = P.1.card` counts dimers, half the vertices of the source support.
  Both residual counts bound exceptional forms by `η * P.1.card`.
* `y 0 = 1` is the source normalization `y₁ = 1`; the two other phases
  have unit norm. The same patch data work for every twist.
* The determinant lower bound is measured in complex norm and uses the
  actual torus Berezin patch matrix. The final equality is its
  exterior-product transformation, with the determinant divided into the scalar.
-/
