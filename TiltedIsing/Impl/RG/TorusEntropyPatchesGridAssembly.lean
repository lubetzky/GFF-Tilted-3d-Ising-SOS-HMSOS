-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusEntropyPatchesMatrixBlocks
public import TiltedIsing.Impl.RG.SelectedPatchFill
public import TiltedIsing.Impl.RG.SelectedPatchWhiteResidual
import Mathlib.Tactic

/-! # Assemble retained planar grid cells on the torus patch carrier

See the proof of Lemma 5.14 [`lem:torus-entropy-patches`]. Entropy patches are copied into retained finite cells,
the balanced unused vertices receive an identity block, and each patch
keeps its own injective torus chart.
-/

public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers

/-- A retained grid support still has local charts after its unused
balanced coordinates are filled by the identity complement. -/
theorem torusEntropyPatches_fill_gridPatchCharts
    {T : RGTorusShape} {n t : ℕ} (G : SelectedPatchSupport n t)
    (B W : Finset HexCoord) (hBW : B.card = W.card)
    (hB : ∀ i, G.black i ∈ B) (hW : ∀ i, G.white i ∈ W)
    (hcharts : ∀ p : Fin t, ∃ V : Finset HexCoord,
      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
          (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) ∧
      ∀ i, G.patch i = some p → G.black i ∈ V ∧ G.white i ∈ V) :
    ∀ p : Fin (t + 0), ∃ V : Finset HexCoord,
      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
          (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) ∧
      ∀ i, (G.fill B W hBW hB hW).patch i = some p →
        (G.fill B W hBW hB hW).black i ∈ V ∧
        (G.fill B W hBW hB hW).white i ∈ V := by
  intro p
  obtain ⟨V, hV, hmem⟩ := hcharts (Fin.cast (Nat.add_zero t) p)
  refine ⟨V, hV, ?_⟩
  intro i hi
  cases i using Fin.addCases with
  | left j =>
      have hj : G.patch j = some (Fin.cast (Nat.add_zero t) p) := by
        simpa [SelectedPatchSupport.fill, SelectedPatchSupport.join] using hi
      have hm := hmem j hj
      simpa [SelectedPatchSupport.fill, SelectedPatchSupport.join] using hm
  | right j =>
      simp [SelectedPatchSupport.fill, SelectedPatchSupport.join,
        selectedPatchIdentitySupport] at hi

/-- Scalar form of the retained-cell boundary count (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]).
The boundary coordinates and unused vertices together cost at most the
missed area plus sixteen side lengths per retained cell. -/
theorem torusEntropyPatches_gridResidualCount
    (r ell c a i u : ℝ)
    (hres : r ≤ 8 * ell * c + u)
    (hcount : i * c + u = a)
    (hinterior : ell ^ 2 - 8 * ell ≤ i)
    (hc : 0 ≤ c) :
    r ≤ a - ell ^ 2 * c + 16 * ell * c := by
  have hmul := mul_le_mul_of_nonneg_right hinterior hc
  linarith [hres, hcount, hmul]

/-- The side-length condition pays the grid boundary cost (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem torusEntropyPatches_gridBoundaryEta
    (ell η c a : ℝ) (hell : 0 < ell) (hlarge : 32 ≤ η * ell)
    (hcell : ell ^ 2 * c ≤ a) (hc : 0 ≤ c) :
    16 * ell * c ≤ η / 2 * a := by
  have hscaled := mul_le_mul_of_nonneg_right hlarge hc
  have hdivide := div_le_div_of_nonneg_right hcell (le_of_lt hell)
  nlinarith [hscaled, hdivide]

/-- Missed-cell and boundary losses combine into the requested exceptional
form bound (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem torusEntropyPatches_gridResidualEta
    (r a ell c η : ℝ)
    (hres : r ≤ a - ell ^ 2 * c + 16 * ell * c)
    (hboundary : 16 * ell * c ≤ η / 2 * a)
    (hmiss : a - ell ^ 2 * c ≤ η / 2 * a) :
    r ≤ η * a := by
  linarith [hres, hboundary, hmiss]

/-- The determinant-loss tolerance bounds the missed-area term (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem torusEntropyPatches_gridMissEta
    (d γ η a : ℝ)
    (hmiss : d ≤ γ / 4 * a) (hγη : γ ≤ η)
    (hη : 0 ≤ η) (ha : 0 ≤ a) :
    d ≤ η / 2 * a := by
  have hγ4 : γ / 4 ≤ η / 4 :=
    div_le_div_of_nonneg_right hγη (by norm_num : (0 : ℝ) ≤ 4)
  have hscale : γ / 4 * a ≤ η / 4 * a := mul_le_mul_of_nonneg_right hγ4 ha
  have hquarter : η / 4 * a ≤ η / 2 * a := by
    apply mul_le_mul_of_nonneg_right _ ha
    linarith
  exact hmiss.trans (hscale.trans hquarter)

/-- Convert the missed-cell fraction into the exponential determinant
comparison used by the block assembly (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem torusEntropyPatches_gridExponentGain
    (p η γ B a : ℝ)
    (hγη : γ ≤ η) (hγone : γ ≤ 1)
    (hγnon : 0 ≤ γ) (hanon : 0 ≤ a)
    (hγp : γ * (|p| + 1) ≤ η)
    (hcell : a ≤ B) (hmiss : B - a ≤ γ / 4 * B) :
    (p - η) * B ≤ (p - γ / 2) * a := by
  let d := B - a
  have hdn : 0 ≤ d := by dsimp [d]; linarith [hcell]
  have hBnon : 0 ≤ B := le_trans hanon hcell
  have hd : d ≤ γ / 2 * B := by
    dsimp [d]
    nlinarith [hmiss, hγnon, hBnon]
  have hcoeff : |p - γ / 2| ≤ |p| + 1 := by
    calc
      |p - γ / 2| ≤ |p| + |γ / 2| := abs_sub p (γ / 2)
      _ = |p| + γ / 2 := by rw [abs_of_nonneg (by positivity : 0 ≤ γ / 2)]
      _ ≤ |p| + 1 := by linarith [hγone]
  have hcost : |p - γ / 2| * d ≤ η / 2 * B := by
    calc
      |p - γ / 2| * d ≤ (|p| + 1) * d := mul_le_mul_of_nonneg_right hcoeff hdn
      _ ≤ (|p| + 1) * (γ / 2 * B) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      _ ≤ η / 2 * B := by
        have hmul := mul_le_mul_of_nonneg_right hγp hBnon
        nlinarith [hmul]
  have hpd : (p - γ / 2) * d ≤ η / 2 * B := by
    calc
      (p - γ / 2) * d ≤ |p - γ / 2| * d :=
        mul_le_mul_of_nonneg_right (le_abs_self (p - γ / 2)) hdn
      _ ≤ η / 2 * B := hcost
  have hmargin : 0 ≤ (η - γ / 2) * B - η / 2 * B := by
    calc
      0 ≤ ((η - γ) / 2) * B :=
        mul_nonneg (div_nonneg (sub_nonneg.mpr hγη) (by norm_num)) hBnon
      _ = (η - γ / 2) * B - η / 2 * B := by ring
  have hstep : (p - η) * B ≤ (p - γ / 2) * B - (p - γ / 2) * d := by
    linarith [hmargin, hpd]
  calc
    (p - η) * B ≤ (p - γ / 2) * B - (p - γ / 2) * d := hstep
    _ = (p - γ / 2) * (B - d) := by ring
    _ = (p - γ / 2) * a := by simp [d]

/-- The finite selected grid support embeds into the ambient pattern and is
balanced when filled (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
structure TorusEntropyPatchesGridSupportData
    (L : ℕ+) (Q : SelectedPatchPattern) (cells : Finset HexCoord)
    (M : Dimers.PlaneHoneycombMatching) where
  gridSubset : cells.biUnion (selectedPatchGridSquare L 0) ⊆ triangleSupport Q.tiles
  blackSubset : ∀ i, (selectedPatchSupportOnGrid L 0 cells M).black i ∈ Q.black
  whiteSubset : ∀ i, (selectedPatchSupportOnGrid L 0 cells M).white i ∈ Q.white
  balanced : Q.black.card = Q.white.card

/-- Construct the range and balance data for the finite grid support.
Grid squares lie in the ambient pattern; both colors of every
retained patch vertex lie in their source ranges; the source ranges balance. -/
theorem torusEntropyPatches_gridSupportData
    (L : ℕ+) (Q : SelectedPatchPattern) (cells : Finset HexCoord)
    (hcell : ∀ q ∈ cells, cellTriangles L q ⊆ triangleSupport Q.tiles)
    (M : Dimers.PlaneHoneycombMatching) :
    TorusEntropyPatchesGridSupportData L Q cells M := by
  classical
  let G := selectedPatchSupportOnGrid L 0 cells M
  have hcellGrid : ∀ q ∈ cells, selectedPatchGridSquare L 0 q ⊆ triangleSupport Q.tiles := by
    intro q hq v hv
    rw [selectedPatchGridSquare_zero_eq_cellTriangles] at hv
    exact hcell q hq hv
  have hgridSub : cells.biUnion (selectedPatchGridSquare L 0) ⊆ triangleSupport Q.tiles := by
    intro v hv
    obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hv
    exact hcellGrid q hq hv
  have hblackSub : ∀ i, G.black i ∈ Q.black := by
    intro i
    have hv := selectedPatchSupportOnGrid_black_mem L 0 cells M i
    have hv' : blackVertex (G.black i) ∈ triangleSupport Q.tiles := by
      exact hgridSub (by simpa [G] using hv)
    rw [selectedPatchPattern_triangleSupport] at hv'
    have hmem : blackVertex (G.black i) ∈
        (Q.black.product {true}) ∪ (Q.white.product {false}) := by
      simpa only [selectedPatchAmbientVertices] using hv'
    rcases Finset.mem_union.mp hmem with hb | hw
    · exact (Finset.mem_product.mp hb).1
    · have hcolor : (blackVertex (G.black i)).2 = true := rfl
      have hfalse : (blackVertex (G.black i)).2 = false :=
        Finset.mem_singleton.mp (Finset.mem_product.mp hw).2
      have heq : true = false := hcolor.symm.trans hfalse
      cases heq
  have hwhiteSub : ∀ i, G.white i ∈ Q.white := by
    intro i
    have hv := selectedPatchSupportOnGrid_white_mem L 0 cells M i
    have hv' : whiteVertex (G.white i) ∈ triangleSupport Q.tiles := by
      exact hgridSub (by simpa [G] using hv)
    rw [selectedPatchPattern_triangleSupport] at hv'
    have hmem : whiteVertex (G.white i) ∈
        (Q.black.product {true}) ∪ (Q.white.product {false}) := by
      simpa only [selectedPatchAmbientVertices] using hv'
    rcases Finset.mem_union.mp hmem with hb | hw
    · have hfalse : (whiteVertex (G.white i)).2 = false := rfl
      have htrue : (whiteVertex (G.white i)).2 = true :=
        Finset.mem_singleton.mp (Finset.mem_product.mp hb).2
      have heq : true = false := htrue.symm.trans hfalse
      cases heq
    · exact (Finset.mem_product.mp hw).1
  have hBW : Q.black.card = Q.white.card := by
    rw [selectedPatchPattern_black_card, selectedPatchPattern_white_card]
  exact ⟨hgridSub, hblackSub, hwhiteSub, hBW⟩

/-- Convert a retained disjoint grid union into the corresponding count and
missed determinant density (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem torusEntropyPatches_gridAreaCount
    (L : ℕ+) (Q : SelectedPatchPattern) (cells : Finset HexCoord)
    (hgridSub : cells.biUnion (selectedPatchGridSquare L 0) ⊆ triangleSupport Q.tiles)
    (η : ℝ) (w : LiquidHoneycombWeights)
    (hmiss : ((triangleSupport Q.tiles \ cells.biUnion (selectedPatchGridSquare L 0)).card : ℝ) ≤
      (min (min η 1) (η / (|freeDimerPressure w| + 1)) / 2) * Q.edges.card) :
    ((L : ℝ)^2 * cells.card ≤ Q.edges.card) ∧
      ((Q.edges.card : ℝ) - (L : ℝ)^2 * cells.card ≤
        (min (min η 1) (η / (|freeDimerPressure w| + 1)) / 4) * Q.edges.card) := by
  have hcardGrid : (cells.biUnion (selectedPatchGridSquare L 0)).card =
      cells.card * (2 * (L : ℕ)^2) := by
    rw [Finset.card_biUnion]
    · simp [selectedPatchGridSquare_card, mul_comm, mul_left_comm, mul_assoc]
    · intro q hq r hr hqr
      exact selectedPatchGridSquare_disjoint L L.pos 0 q r hqr
  have htriCard : (triangleSupport Q.tiles).card = 2 * Q.edges.card :=
    selectedPatchPattern_triangleSupport_card Q
  have hdiffEq :
      (triangleSupport Q.tiles \ cells.biUnion (selectedPatchGridSquare L 0)).card +
          (cells.biUnion (selectedPatchGridSquare L 0)).card =
        (triangleSupport Q.tiles).card :=
    Finset.card_sdiff_add_card_eq_card hgridSub
  have hcellCount : (L : ℝ)^2 * cells.card ≤ Q.edges.card := by
    have hleN := Finset.card_le_card hgridSub
    rw [hcardGrid, htriCard] at hleN
    have hleR : (cells.card : ℝ) * (2 * (L : ℝ)^2) ≤ 2 * Q.edges.card := by
      exact_mod_cast hleN
    nlinarith [hleR]
  have hdeNat := hdiffEq
  rw [hcardGrid, htriCard] at hdeNat
  have hdeReal₀ :
      ((triangleSupport Q.tiles \ cells.biUnion (selectedPatchGridSquare L 0)).card : ℝ) +
        (cells.card : ℝ) * (2 * (L : ℝ)^2) = 2 * Q.edges.card := by
    exact_mod_cast hdeNat
  have hdeReal :
      ((triangleSupport Q.tiles \ cells.biUnion (selectedPatchGridSquare L 0)).card : ℝ) +
        2 * (L : ℝ)^2 * cells.card = 2 * Q.edges.card := by
    convert hdeReal₀ using 1 <;> ring
  have hmissReal :
      (Q.edges.card : ℝ) - (L : ℝ)^2 * cells.card ≤
        (min (min η 1) (η / (|freeDimerPressure w| + 1)) / 4) * Q.edges.card := by
    have hmhalf :
        ((triangleSupport Q.tiles \ cells.biUnion (selectedPatchGridSquare L 0)).card : ℝ) / 2 ≤
          (min (min η 1) (η / (|freeDimerPressure w| + 1)) / 4) * Q.edges.card := by
      nlinarith [hmiss]
    have hhalf :
        (Q.edges.card : ℝ) - (L : ℝ)^2 * cells.card =
          ((triangleSupport Q.tiles \ cells.biUnion (selectedPatchGridSquare L 0)).card : ℝ) / 2 := by
      nlinarith [hdeReal]
    rw [hhalf]
    exact hmhalf
  exact ⟨hcellCount, hmissReal⟩

/-- Retained disjoint grid cells inside a planar pattern produce the
balanced support used by the torus determinant comparison. The determinant
loss is charged to missed cells and the patch boundary; the residual and
dual-residual clauses count exceptional black forms (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem torusEntropyPatches_gridAssemblyNumeric
    (T : RGTorusShape) (H : ℝ) (hH : 0 < H)
    (hshape : rgTorusShapeNorm T ≤ H) (L : ℕ+)
    (hsmall : 4 * (L : ℝ) + 12 < (T.scale : ℝ) / (3 * H))
    (Q : SelectedPatchPattern) (cells : Finset HexCoord)
    (hcell : ∀ q ∈ cells, cellTriangles L q ⊆ triangleSupport Q.tiles)
    (M : Dimers.PlaneHoneycombMatching) (w : LiquidHoneycombWeights)
    (η : ℝ) (hη : 0 < η)
    (hmiss : ((triangleSupport Q.tiles \ cells.biUnion (cellTriangles L)).card : ℝ) ≤
      (min (min η 1) (η / (|freeDimerPressure w| + 1)) / 2) * Q.edges.card)
    (hgain : Real.exp ((freeDimerPressure w -
      min (min η 1) (η / (|freeDimerPressure w| + 1)) / 2) * (L : ℝ)^2) ≤
      ‖(selectedPatchMatrix (selectedPatchSupportOfEntropy L M) w).det‖)
    (hlarge : 32 ≤ η * (L : ℝ)) :
    let D := torusEntropyPatches_gridSupportData L Q cells hcell M
    let G := selectedPatchSupportOnGrid L 0 cells M
    let B := Q.black
    let W := Q.white
    let S := G.fill B W D.balanced D.blackSubset D.whiteSubset
    (entropyInteriorSize L M * cells.card + (B \ Finset.univ.image G.black).card = Q.edges.card) ∧
      Set.range S.black = (Q.black : Set HexCoord) ∧
      Set.range S.white = (Q.white : Set HexCoord) ∧
      Real.exp ((freeDimerPressure w - η) * Q.edges.card) ≤
        ‖(selectedPatchMatrix S w).det‖ ∧
      (Fintype.card S.Residual : ℝ) ≤ η * Q.edges.card ∧
      (Fintype.card S.dual.Residual : ℝ) ≤ η * Q.edges.card := by
  classical
  let D := torusEntropyPatches_gridSupportData L Q cells hcell M
  let G := selectedPatchSupportOnGrid L 0 cells M
  let B := Q.black
  let W := Q.white
  have hgridSub : cells.biUnion (selectedPatchGridSquare L 0) ⊆ triangleSupport Q.tiles := D.gridSubset
  have hblackSub : ∀ i, G.black i ∈ B := D.blackSubset
  have hwhiteSub : ∀ i, G.white i ∈ W := D.whiteSubset
  have hBW : B.card = W.card := D.balanced
  let S := G.fill B W D.balanced D.blackSubset D.whiteSubset
  have hsize : (entropyInteriorSize L M : ℝ) * cells.card +
      (B \ Finset.univ.image G.black).card = B.card := by
    have hs := selectedPatch_fill_size G B hblackSub
    have hs' : entropyInteriorSize L M * cells.card +
        (B \ Finset.univ.image G.black).card = B.card := by
      simpa [G, selectedPatchSupportOnGrid, Fintype.card_coe] using hs
    exact_mod_cast hs'
  have hgridGain := selectedPatchSupportOnGrid_estimate_of_gain L 0 cells M w
    (min (min η 1) (η / (|freeDimerPressure w| + 1)) / 2) hgain
  have hdetGrid : Real.exp ((freeDimerPressure w -
      min (min η 1) (η / (|freeDimerPressure w| + 1)) / 2) *
        (L : ℝ)^2 * cells.card) ≤ ‖(selectedPatchMatrix S w).det‖ := by
    simpa [S] using (selectedPatch_fill_det G B W hBW hblackSub hwhiteSub w).symm ▸ hgridGain.1
  have hcellUnion : cells.biUnion (cellTriangles L) =
      cells.biUnion (selectedPatchGridSquare L 0) := by
    apply Finset.ext
    intro v
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨q, hq, hv⟩
      exact ⟨q, hq, (selectedPatchGridSquare_zero_eq_cellTriangles L q).symm ▸ hv⟩
    · rintro ⟨q, hq, hv⟩
      exact ⟨q, hq, (selectedPatchGridSquare_zero_eq_cellTriangles L q) ▸ hv⟩
  have hmiss' : ((triangleSupport Q.tiles \ cells.biUnion (selectedPatchGridSquare L 0)).card : ℝ) ≤
      (min (min η 1) (η / (|freeDimerPressure w| + 1)) / 2) * Q.edges.card := by
    have hm := hmiss
    rw [hcellUnion] at hm
    exact hm
  have ⟨hcellCount, hmissReal⟩ :=
    torusEntropyPatches_gridAreaCount L Q cells hgridSub η w hmiss'
  let γ := min (min η 1) (η / (|freeDimerPressure w| + 1))
  let p := freeDimerPressure w
  have hγη : γ ≤ η := le_trans (min_le_left _ _) (min_le_left _ _)
  have hγone : γ ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hγnon : 0 ≤ γ := by positivity
  have hanon : 0 ≤ (L : ℝ)^2 * cells.card := mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hγp : γ * (|p| + 1) ≤ η := by
    have hmin : γ ≤ η / (|p| + 1) := min_le_right _ _
    have hden : 0 < |freeDimerPressure w| + 1 := by positivity
    have hden' : |p| + 1 = |freeDimerPressure w| + 1 := by simp [p]
    rw [hden'] at hmin
    exact (le_div_iff₀ hden).mp hmin
  have hbaseGain' := torusEntropyPatches_gridExponentGain
    p η γ (Q.edges.card : ℝ) ((L : ℝ)^2 * cells.card)
    hγη hγone hγnon hanon hγp hcellCount (by simpa [γ] using hmissReal)
  have hbaseGain : (freeDimerPressure w - η) * Q.edges.card ≤
      (freeDimerPressure w - γ / 2) * ((L : ℝ)^2 * cells.card) := by
    simpa [p, γ] using hbaseGain'
  have hdetGrid' : Real.exp ((freeDimerPressure w -
      min (min η 1) (η / (|freeDimerPressure w| + 1)) / 2) *
        ((L : ℝ)^2 * cells.card)) ≤ ‖(selectedPatchMatrix S w).det‖ := by
    have hexp : (freeDimerPressure w -
        min (min η 1) (η / (|freeDimerPressure w| + 1)) / 2) *
          ((L : ℝ)^2 * cells.card) =
        (freeDimerPressure w -
          min (min η 1) (η / (|freeDimerPressure w| + 1)) / 2) *
            (L : ℝ)^2 * cells.card := by ring
    rw [hexp]
    exact hdetGrid
  have hdet : Real.exp ((freeDimerPressure w - η) * Q.edges.card) ≤
      ‖(selectedPatchMatrix S w).det‖ :=
    (Real.exp_le_exp.mpr hbaseGain).trans hdetGrid'
  have hresNat := (selectedPatch_fill_residual_card_le G B W hBW hblackSub hwhiteSub).trans
      (Nat.add_le_add_right hgridGain.2 _)
  have hresBound : (Fintype.card S.Residual : ℝ) ≤
      Q.edges.card - (L : ℝ)^2 * cells.card + 16 * (L : ℝ) * cells.card := by
    have hres' : (Fintype.card S.Residual : ℝ) ≤
        8 * (L : ℝ) * cells.card + (B \ Finset.univ.image G.black).card := by
      exact_mod_cast hresNat
    have hcount : (entropyInteriorSize L M : ℝ) * cells.card +
        (B \ Finset.univ.image G.black).card = Q.edges.card := by
      have heq := hsize
      rw [selectedPatchPattern_black_card] at heq
      exact heq
    have hinterior : (L : ℝ)^2 - 8 * (L : ℝ) ≤ entropyInteriorSize L M :=
      selectedPatchInterior_color_count L M true
    exact torusEntropyPatches_gridResidualCount
      (Fintype.card S.Residual : ℝ) (L : ℝ) (cells.card : ℝ)
      (Q.edges.card : ℝ) (entropyInteriorSize L M : ℝ)
      ((B \ Finset.univ.image G.black).card : ℝ)
      hres' hcount hinterior (Nat.cast_nonneg cells.card)
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast L.pos
  have hcellbound : (L : ℝ)^2 * cells.card ≤ Q.edges.card := hcellCount
  have hγle : min (min η 1) (η / (|freeDimerPressure w| + 1)) ≤ η :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have hmissη := torusEntropyPatches_gridMissEta
    ((Q.edges.card : ℝ) - (L : ℝ)^2 * cells.card)
    (min (min η 1) (η / (|freeDimerPressure w| + 1))) η (Q.edges.card : ℝ)
    hmissReal hγle (le_of_lt hη) (Nat.cast_nonneg Q.edges.card)
  have hres : (Fintype.card S.Residual : ℝ) ≤ η * Q.edges.card := by
    have hbound := torusEntropyPatches_gridBoundaryEta
      (L : ℝ) η (cells.card : ℝ) (Q.edges.card : ℝ)
      hLpos hlarge hcellbound (Nat.cast_nonneg cells.card)
    exact torusEntropyPatches_gridResidualEta
      (Fintype.card S.Residual : ℝ) (Q.edges.card : ℝ) (L : ℝ)
      (cells.card : ℝ) η hresBound hbound hmissη
  have hdualNat := (selectedPatch_fill_white_residual_card_le G B W hBW hblackSub hwhiteSub).trans
      (Nat.add_le_add_right
        (selectedPatchSupportOnGrid_white_residual_card_le L 0 cells M) _)
  have hdualBound : (Fintype.card S.dual.Residual : ℝ) ≤
      Q.edges.card - (L : ℝ)^2 * cells.card + 16 * (L : ℝ) * cells.card := by
    have hdual' : (Fintype.card S.dual.Residual : ℝ) ≤
        8 * (L : ℝ) * cells.card + (B \ Finset.univ.image G.black).card := by
      exact_mod_cast hdualNat
    have hcount : (entropyInteriorSize L M : ℝ) * cells.card +
        (B \ Finset.univ.image G.black).card = Q.edges.card := by
      have heq := hsize
      rw [selectedPatchPattern_black_card] at heq
      exact heq
    have hinterior : (L : ℝ)^2 - 8 * (L : ℝ) ≤ entropyInteriorSize L M :=
      selectedPatchInterior_color_count L M true
    have hdual'' : (Fintype.card S.dual.Residual : ℝ) ≤
        8 * (L : ℝ) * cells.card + (B \ Finset.univ.image G.black).card := by
      exact hdual'
    exact torusEntropyPatches_gridResidualCount
      (Fintype.card S.dual.Residual : ℝ) (L : ℝ) (cells.card : ℝ)
      (Q.edges.card : ℝ) (entropyInteriorSize L M : ℝ)
      ((B \ Finset.univ.image G.black).card : ℝ)
      hdual'' hcount hinterior (Nat.cast_nonneg cells.card)
  have hdual : (Fintype.card S.dual.Residual : ℝ) ≤ η * Q.edges.card := by
    have hbound := torusEntropyPatches_gridBoundaryEta
      (L : ℝ) η (cells.card : ℝ) (Q.edges.card : ℝ)
      hLpos hlarge hcellbound (Nat.cast_nonneg cells.card)
    exact torusEntropyPatches_gridResidualEta
      (Fintype.card S.dual.Residual : ℝ) (Q.edges.card : ℝ) (L : ℝ)
      (cells.card : ℝ) η hdualBound hbound hmissη
  have hsizeNat : entropyInteriorSize L M * cells.card +
      (B \ Finset.univ.image G.black).card = B.card := by
    have hs := selectedPatch_fill_size G B D.blackSubset
    simpa [G, selectedPatchSupportOnGrid, Fintype.card_coe] using hs
  refine ⟨?_, ?_, ?_, hdet, hres, hdual⟩
  · simpa [B, selectedPatchPattern_black_card] using hsizeNat
  · simpa [S] using selectedPatch_fill_black_range G B W D.balanced D.blackSubset D.whiteSubset
  · simpa [S] using selectedPatch_fill_white_range G B W D.balanced D.blackSubset D.whiteSubset

/-- Attach the injective torus charts to the balanced determinant support
constructed by `torusEntropyPatches_gridAssemblyNumeric` (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem torusEntropyPatches_gridAssembly
    (T : RGTorusShape) (H : ℝ) (hH : 0 < H)
    (hshape : rgTorusShapeNorm T ≤ H) (L : ℕ+)
    (hsmall : 4 * (L : ℝ) + 12 < (T.scale : ℝ) / (3 * H))
    (Q : SelectedPatchPattern) (cells : Finset HexCoord)
    (hcell : ∀ q ∈ cells, cellTriangles L q ⊆ triangleSupport Q.tiles)
    (M : Dimers.PlaneHoneycombMatching) (w : LiquidHoneycombWeights)
    (η : ℝ) (hη : 0 < η)
    (hmiss : ((triangleSupport Q.tiles \ cells.biUnion (cellTriangles L)).card : ℝ) ≤
      (min (min η 1) (η / (|freeDimerPressure w| + 1)) / 2) * Q.edges.card)
    (hgain : Real.exp ((freeDimerPressure w -
      min (min η 1) (η / (|freeDimerPressure w| + 1)) / 2) * (L : ℝ)^2) ≤
      ‖(selectedPatchMatrix (selectedPatchSupportOfEntropy L M) w).det‖)
    (hlarge : 32 ≤ η * (L : ℝ)) :
    ∃ n t : ℕ, ∃ S : SelectedPatchSupport n t,
      n = Q.edges.card ∧
      Set.range S.black = (Q.black : Set HexCoord) ∧
      Set.range S.white = (Q.white : Set HexCoord) ∧
      Real.exp ((freeDimerPressure w - η) * Q.edges.card) ≤
        ‖(selectedPatchMatrix S w).det‖ ∧
      (Fintype.card S.Residual : ℝ) ≤ η * Q.edges.card ∧
      (Fintype.card S.dual.Residual : ℝ) ≤ η * Q.edges.card ∧
      ∀ p : Fin t, ∃ V : Finset HexCoord,
        Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
          ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
            (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) ∧
        ∀ i, S.patch i = some p → S.black i ∈ V ∧ S.white i ∈ V := by
  classical
  obtain ⟨hn, hblack, hwhite, hdet, hres, hdual⟩ :=
    torusEntropyPatches_gridAssemblyNumeric T H hH hshape L hsmall Q cells hcell M w η hη
      hmiss hgain hlarge
  let D := torusEntropyPatches_gridSupportData L Q cells hcell M
  let G := selectedPatchSupportOnGrid L 0 cells M
  let B := Q.black
  let W := Q.white
  let S := G.fill B W D.balanced D.blackSubset D.whiteSubset
  have hcharts := torusEntropyPatches_supportOnGrid_patchCharts T H hH hshape L 0
    cells M hsmall
  have hfilledCharts := torusEntropyPatches_fill_gridPatchCharts G Q.black Q.white
    D.balanced D.blackSubset D.whiteSubset hcharts
  have hn' : entropyInteriorSize L M * Fintype.card (↥cells) +
      (B \ Finset.univ.image G.black).card = Q.edges.card := by
    simpa [Fintype.card_coe] using hn
  refine ⟨entropyInteriorSize L M * Fintype.card (↥cells) +
      (B \ Finset.univ.image G.black).card, Fintype.card (↥cells) + 0, S,
      hn', hblack, hwhite, hdet, hres, hdual, ?_⟩
  intro p
  exact hfilledCharts p

end TiltedIsing.Impl.RG

end

/-!
## Statement — `torusEntropyPatches_gridAssembly`

Lean statement verbatim:

```lean
theorem torusEntropyPatches_gridAssembly
    (T : RGTorusShape) (H : ℝ) (hH : 0 < H)
    (hshape : rgTorusShapeNorm T ≤ H) (L : ℕ+)
    (hsmall : 4 * (L : ℝ) + 12 < (T.scale : ℝ) / (3 * H))
    (Q : SelectedPatchPattern) (cells : Finset HexCoord)
    (hcell : ∀ q ∈ cells, cellTriangles L q ⊆ triangleSupport Q.tiles)
    (hmiss : ((triangleSupport Q.tiles \ cells.biUnion (cellTriangles L)).card : ℝ) ≤
      (min (min η 1) (η / (|freeDimerPressure w| + 1)) / 2) * Q.edges.card)
    (M : Dimers.PlaneHoneycombMatching) (w : LiquidHoneycombWeights)
    (η : ℝ) (hη : 0 < η)
    (hgain : Real.exp ((freeDimerPressure w -
      min (min η 1) (η / (|freeDimerPressure w| + 1)) / 2) * (L : ℝ)^2) ≤
      ‖(selectedPatchMatrix (selectedPatchSupportOfEntropy L M) w).det‖)
    (hlarge : 32 ≤ η * (L : ℝ)) :
    ∃ n t : ℕ, ∃ S : SelectedPatchSupport n t,
      n = Q.edges.card ∧
      Set.range S.black = (Q.black : Set HexCoord) ∧
      Set.range S.white = (Q.white : Set HexCoord) ∧
      Real.exp ((freeDimerPressure w - η) * Q.edges.card) ≤
        ‖(selectedPatchMatrix S w).det‖ ∧
      (Fintype.card S.Residual : ℝ) ≤ η * Q.edges.card ∧
      (Fintype.card S.dual.Residual : ℝ) ≤ η * Q.edges.card ∧
      ∀ p : Fin t, ∃ V : Finset HexCoord,
        Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
          ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
            (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) ∧
        ∀ i, S.patch i = some p → S.black i ∈ V ∧ S.white i ∈ V
```

* The torus bounded-chart regime is `T`, `H`, `hH`, `hshape`, and `hsmall`; the planar patch size is `L`.
* The finite matching and retained cells are `Q`, `cells`, `hcell`, and `hmiss`.
* The planar entropy input is `M`, `w`, and `hgain`; the requested total error is `η` with `hη` and the patch-boundary size condition `hlarge`.
* The existential support has the full pattern size and endpoint ranges in the first three conjuncts.
* The determinant and both exceptional-form counts are the next three conjuncts.
* The final conjunct supplies a local injective chart for every retained patch label.
-/
