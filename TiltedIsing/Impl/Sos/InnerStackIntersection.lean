-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.SortingPeriodic
public import TiltedIsing.Impl.Lozenge.Projection
public import TiltedIsing.Impl.Lozenge.GeometryPaths

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Lozenge

/-- A monotone reference in the finite periodic carrier used for the lifted stack argument. -/
abbrev PeriodicMonotoneReference (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :=
  {φ : ℤ × ℤ × ℤ → Bool //
    φ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧ IsMonotoneSurface φ}

/-- The cube on the common lift whose positive-axis face lies on a stack row. -/
def innerStackFaceBaseCoords (axis : Fin 3) (normalLevel fixedTransverse x₂ : ℤ) :
    ℤ × ℤ × ℤ :=
  if axis = 0 then (normalLevel - 1, x₂, fixedTransverse)
  else (fixedTransverse, x₂, normalLevel - 1)

/-- A finite inner wall stack on a lift. `axis = 0` is a row of normal-`x₁` faces,
and `axis = 2` is a row of normal-`x₃` faces. `orientationPositive` records which side of the
oriented bond is occupied, and `wallFaces` ties the row to its intermediate surface. The row runs
in `x₂` (the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
structure InnerWallStack (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (H : ℤ × ℤ × ℤ → Bool) where
  intermediateCarrier : H ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M
  intermediateHmsos : IsHMSOSSurface H
  axis : Fin 3
  axis_cases : axis = 0 ∨ axis = 2
  orientationPositive : Bool
  normalLevel : ℤ
  fixedTransverse : ℤ
  firstX₂ : ℤ
  lastX₂ : ℤ
  ordered : firstX₂ ≤ lastX₂
  wallFaces : ∀ x₂, x₂ ∈ Finset.Icc firstX₂ lastX₂ →
    H (innerStackFaceBaseCoords axis normalLevel fixedTransverse x₂) = orientationPositive ∧
      H (innerStackFaceBaseCoords axis normalLevel fixedTransverse x₂ +
        TiltedIsing.unitVec axis) = !orientationPositive

/-- The reference height whose level set records the common faces of a stack. For a normal-`x₁`
row this is the `x₁` sorting height; for a normal-`x₃` row it is the vertical graph height
(the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
noncomputable def innerStackReferenceHeight (φ : ℤ × ℤ × ℤ → Bool)
    {n Θ₁ Θ₂ : ℕ+} {M : ℕ} {H : ℤ × ℤ × ℤ → Bool}
    (s : InnerWallStack n Θ₁ Θ₂ M H) : ℤ → ℤ :=
  if s.axis = 0 then
    fun x₂ => charge (fiber 0 φ (0, x₂, s.fixedTransverse))
  else
    fun x₂ => TiltedIsing.columnHeight φ (s.fixedTransverse, x₂)

/-- The finite row of actual oriented plaquettes shared by the intermediate surface and the
reference surface. Membership requires the endpoint spins of the same bond to agree in both
configurations, so the sign of its wall is retained. The orientation and height-set facts below
are proved from the stack and monotonicity hypotheses (the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
noncomputable def innerStackCommonFaces (φ : ℤ × ℤ × ℤ → Bool)
    {n Θ₁ Θ₂ : ℕ+} {M : ℕ} {H : ℤ × ℤ × ℤ → Bool}
    (s : InnerWallStack n Θ₁ Θ₂ M H) : Finset ℤ := by
  classical
  exact
  (Finset.Icc s.firstX₂ s.lastX₂).filter (fun x₂ =>
    H (innerStackFaceBaseCoords s.axis s.normalLevel s.fixedTransverse x₂) =
        φ (innerStackFaceBaseCoords s.axis s.normalLevel s.fixedTransverse x₂) ∧
      H (innerStackFaceBaseCoords s.axis s.normalLevel s.fixedTransverse x₂ +
          TiltedIsing.unitVec s.axis) =
        φ (innerStackFaceBaseCoords s.axis s.normalLevel s.fixedTransverse x₂ +
          TiltedIsing.unitVec s.axis))

/-- The diagonal projection records the normal direction and the row coordinate. A fixed first
coordinate is one lozenge orientation; consecutive row coordinates form a straight row. -/
def innerStackFaceBase {n Θ₁ Θ₂ : ℕ+} {M : ℕ} {H : ℤ × ℤ × ℤ → Bool}
    (s : InnerWallStack n Θ₁ Θ₂ M H) (x₂ : ℤ) :
    ℤ × ℤ × ℤ :=
  innerStackFaceBaseCoords s.axis s.normalLevel s.fixedTransverse x₂

/-- Project each common reference face to its actual honeycomb edge. -/
def innerStackDiagonalProjection {n Θ₁ Θ₂ : ℕ+} {M : ℕ} {H : ℤ × ℤ × ℤ → Bool}
    (s : InnerWallStack n Θ₁ Θ₂ M H) (F : Finset ℤ) :
    Finset (HexVertex × HexVertex) :=
  F.image (fun x₂ => plaquetteEdge (innerStackFaceBase s x₂) s.axis)

def innerStackStraightProjectedRow {n Θ₁ Θ₂ : ℕ+} {M : ℕ} {H : ℤ × ℤ × ℤ → Bool}
    (s : InnerWallStack n Θ₁ Θ₂ M H) (lo hi : ℤ) :
    Finset (HexVertex × HexVertex) :=
  (Finset.Icc lo hi).image (fun x₂ => plaquetteEdge (innerStackFaceBase s x₂) s.axis)

/-- The repository's straight-row carrier for the diagonal projection of an inner stack
interval. Normal-`x₁` faces advance in direction 0; normal-`x₃` faces advance in direction 1.
Both projected base points advance by `(0,1)` as `x₂` increases (the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
def innerStackStraightRow {n Θ₁ Θ₂ : ℕ+} {M : ℕ} {H : ℤ × ℤ × ℤ → Bool}
    (s : InnerWallStack n Θ₁ Θ₂ M H) (lo hi : ℤ) : StraightRow where
  start := if s.axis = 0 then diagProj (innerStackFaceBase s lo)
    else diagProj (innerStackFaceBase s lo) - (1, 1)
  orientation := s.axis
  direction := if s.axis = 0 then 0 else 1
  length := (hi - lo).toNat + 1

/-- The `k`th tile in the explicit `StraightRow` is the projection of the stack face `k`
steps after `lo`. -/
theorem innerStackStraightRow_tile {n Θ₁ Θ₂ : ℕ+} {M : ℕ} {H : ℤ × ℤ × ℤ → Bool}
    (s : InnerWallStack n Θ₁ Θ₂ M H) (lo hi : ℤ) (k : ℕ) :
    (innerStackStraightRow s lo hi).tile k =
      plaquetteEdge (innerStackFaceBase s (lo + k)) s.axis := by
  rcases s.axis_cases with haxis | haxis
  · ext <;> simp [innerStackStraightRow, StraightRow.tile, rowStep,
      innerStackFaceBase, innerStackFaceBaseCoords, plaquetteEdge, diagProj,
      blackVertex, whiteVertex, honeycombNeighborCoord, haxis] <;> ring_nf
  · ext <;> simp [innerStackStraightRow, StraightRow.tile, rowStep,
      innerStackFaceBase, innerStackFaceBaseCoords, plaquetteEdge, diagProj,
      blackVertex, whiteVertex, honeycombNeighborCoord, haxis] <;> ring_nf

/-- The finite projection of an interval of common faces is precisely the tile set of the
explicit `StraightRow` above. -/
theorem innerStackStraightProjectedRow_eq_tiles {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    {H : ℤ × ℤ × ℤ → Bool} (s : InnerWallStack n Θ₁ Θ₂ M H) (lo hi : ℤ)
    (hlohi : lo ≤ hi) :
    innerStackDiagonalProjection s (Finset.Icc lo hi) =
      (innerStackStraightRow s lo hi).tiles := by
  classical
  let g : ℤ → ℕ := fun x₂ => (x₂ - lo).toNat
  let J := innerStackStraightRow s lo hi
  have hindices : (Finset.Icc lo hi).image g =
      Finset.range ((hi - lo).toNat + 1) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨x₂, ⟨hxlo, hxhi⟩, rfl⟩
      have hnonneg₁ : 0 ≤ x₂ - lo := by omega
      have hnonneg₂ : 0 ≤ hi - lo := by omega
      have hcast₁ : ((x₂ - lo).toNat : ℤ) = x₂ - lo :=
        Int.toNat_of_nonneg hnonneg₁
      have hcast₂ : ((hi - lo).toNat : ℤ) = hi - lo :=
        Int.toNat_of_nonneg hnonneg₂
      have hkn : (x₂ - lo).toNat ≤ (hi - lo).toNat := by
        have hle : ((x₂ - lo).toNat : ℤ) ≤ ((hi - lo).toNat : ℤ) := by
          rw [hcast₁, hcast₂]
          omega
        exact_mod_cast hle
      simpa [g] using Nat.lt_succ_of_le hkn
    · intro hk
      have hnonneg : 0 ≤ hi - lo := by omega
      have hcast : ((hi - lo).toNat : ℤ) = hi - lo := Int.toNat_of_nonneg hnonneg
      have hkn : k ≤ (hi - lo).toNat := Nat.le_of_lt_succ hk
      have hkcast : (k : ℤ) ≤ hi - lo := by
        rw [← hcast]
        exact_mod_cast hkn
      refine ⟨lo + k, ?_, ?_⟩
      · exact ⟨by omega, by omega⟩
      · dsimp [g]
        have hsub : lo + (k : ℤ) - lo = (k : ℤ) := by ring
        rw [hsub]
        simp
  calc
    innerStackDiagonalProjection s (Finset.Icc lo hi) =
        (Finset.Icc lo hi).image (fun x₂ => J.tile (g x₂)) := by
          apply Finset.image_congr
          intro x₂ hx
          change plaquetteEdge (innerStackFaceBase s x₂) s.axis = J.tile (g x₂)
          have hxlo := (Finset.mem_Icc.mp hx).1
          have hnonneg : 0 ≤ x₂ - lo := by omega
          have hkx : lo + (g x₂ : ℤ) = x₂ := by
            dsimp [g]
            rw [Int.toNat_of_nonneg hnonneg]
            omega
          have hbase : innerStackFaceBase s x₂ =
              innerStackFaceBase s (lo + (g x₂ : ℤ)) := congrArg
                (innerStackFaceBase s) hkx.symm
          rw [hbase]
          simpa [J] using (innerStackStraightRow_tile s lo hi (g x₂)).symm
    _ = ((Finset.Icc lo hi).image g).image J.tile := by
          change Finset.image (J.tile ∘ g) (Finset.Icc lo hi) = _
          exact Finset.image_comp
    _ = (Finset.range ((hi - lo).toNat + 1)).image
        J.tile := by rw [← hindices]
    _ = J.tiles := by rfl

private theorem int_antitone_of_succ_le (h : ℤ → ℤ)
    (hs : ∀ x, h (x + 1) ≤ h x) :
    ∀ x y, x ≤ y → h y ≤ h x := by
  intro x y hxy
  have hnat : 0 ≤ y - x := sub_nonneg.mpr hxy
  let n := Int.toNat (y - x)
  have hy : y = x + (n : ℤ) := by
    dsimp [n]
    omega
  have hiterate : ∀ n : ℕ, h (x + n) ≤ h x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have hstep := hs (x + n)
        simpa [Nat.cast_add, Int.natCast_succ, add_assoc] using le_trans hstep ih
  rw [hy]
  exact hiterate n

private theorem innerStackReferenceHeight_antitone (φ : ℤ × ℤ × ℤ → Bool)
    (hφ : IsMonotoneSurface φ) (hends : ∀ i : Fin 3, HasFiberEnds i φ)
    {n Θ₁ Θ₂ : ℕ+} {M : ℕ} {H : ℤ × ℤ × ℤ → Bool}
    (s : InnerWallStack n Θ₁ Θ₂ M H) :
    ∀ x y, x ≤ y → innerStackReferenceHeight φ s y ≤
      innerStackReferenceHeight φ s x := by
  intro x y hxy
  rcases s.axis_cases with haxis | haxis
  · have hstep (k : ℤ) :
        charge (fiber 0 φ (0, k + 1, s.fixedTransverse)) ≤
          charge (fiber 0 φ (0, k, s.fixedTransverse)) := by
      apply charge_mono
      · exact hends 0 (0, k + 1, s.fixedTransverse)
      · exact hends 0 (0, k, s.fixedTransverse)
      · intro z
        have hm := hφ.2.1 (z, k, s.fixedTransverse)
        simpa [AntitoneIn, stepCube, setCubeCoord, cubeCoord, fiber] using hm
    simp only [innerStackReferenceHeight, if_pos haxis]
    exact int_antitone_of_succ_le
      (fun x₂ => charge (fiber 0 φ (0, x₂, s.fixedTransverse))) hstep x y hxy
  · have hstep (k : ℤ) :
        TiltedIsing.columnHeight φ (s.fixedTransverse, k + 1) ≤
          TiltedIsing.columnHeight φ (s.fixedTransverse, k) :=
      columnHeight_antitone_x2 φ (hends 2) hφ.2.1 s.fixedTransverse k
    have haxis0 : s.axis ≠ 0 := by
      intro heq
      have hbad : (2 : Fin 3) = 0 := haxis.symm.trans heq
      exact (by decide : (2 : Fin 3) ≠ 0) hbad
    simp only [innerStackReferenceHeight, if_neg haxis0]
    exact int_antitone_of_succ_le
      (fun x₂ => TiltedIsing.columnHeight φ (s.fixedTransverse, x₂)) hstep x y hxy

/-- On a monotone reference, a row position is a reference plaquette exactly when its sorting
height equals the normal level (the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
private theorem innerStack_referencePlaquette_iff_height (φ : ℤ × ℤ × ℤ → Bool)
    (hφ : IsMonotoneSurface φ) (hends : ∀ i : Fin 3, HasFiberEnds i φ)
    {n Θ₁ Θ₂ : ℕ+} {M : ℕ} {H : ℤ × ℤ × ℤ → Bool}
    (s : InnerWallStack n Θ₁ Θ₂ M H) (x₂ : ℤ) :
    IsSurfacePlaquette φ
        (innerStackFaceBaseCoords s.axis s.normalLevel s.fixedTransverse x₂) s.axis ↔
      innerStackReferenceHeight φ s x₂ = s.normalLevel := by
  rcases s.axis_cases with haxis | haxis
  · have hbase : innerStackFaceBaseCoords s.axis s.normalLevel s.fixedTransverse x₂ =
        (s.normalLevel - 1, x₂, s.fixedTransverse) := by
      simp [innerStackFaceBaseCoords, haxis]
    have href : innerStackReferenceHeight φ s x₂ = charge (fiber 0 φ
        (0, x₂, s.fixedTransverse)) := by
      simp [innerStackReferenceHeight, haxis]
    rw [hbase, haxis, href]
    let ω := fiber 0 φ (0, x₂, s.fixedTransverse)
    change IsSurfacePlaquette φ (s.normalLevel - 1, x₂, s.fixedTransverse) 0 ↔
      charge ω = s.normalLevel
    have hω : HasEnds ω := hends 0 (0, x₂, s.fixedTransverse)
    have hanti : Antitone ω := antitone_int_of_succ_le (f := ω) (by
      intro z
      have hm := hφ.1 (z, x₂, s.fixedTransverse)
      simpa [ω, AntitoneIn, stepCube, setCubeCoord, cubeCoord, fiber] using hm)
    have hgraph : ω = sorted ω := sorted_unique ω hω ω hω hanti rfl
    have hcut (z : ℤ) : ω z = decide (z < charge ω) := by
      calc
        ω z = sorted ω z := congrFun hgraph z
        _ = decide (z < charge ω) := rfl
    have hface : IsSurfacePlaquette φ (s.normalLevel - 1, x₂, s.fixedTransverse) 0 ↔
        (ω (s.normalLevel - 1) = true ∧ ω s.normalLevel = false) := by
      simp [IsSurfacePlaquette, ω, fiber, setCubeCoord, TiltedIsing.unitVec]
    rw [hface, hcut (s.normalLevel - 1), hcut s.normalLevel]
    simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  · have hbase : innerStackFaceBaseCoords s.axis s.normalLevel s.fixedTransverse x₂ =
        (s.fixedTransverse, x₂, s.normalLevel - 1) := by
      simp [innerStackFaceBaseCoords, haxis]
    have href : innerStackReferenceHeight φ s x₂ =
        TiltedIsing.columnHeight φ (s.fixedTransverse, x₂) := by
      simp [innerStackReferenceHeight, haxis]
    rw [hbase, haxis, href]
    let ω := fiber 2 φ (s.fixedTransverse, x₂, 0)
    have hω : HasEnds ω := hends 2 (s.fixedTransverse, x₂, 0)
    have hanti : Antitone ω := antitone_int_of_succ_le (f := ω) (by
      intro z
      have hm := hφ.2.2 (s.fixedTransverse, x₂, z)
      simpa [ω, AntitoneIn, stepCube, setCubeCoord, cubeCoord, fiber] using hm)
    have hgraph : ω = sorted ω := sorted_unique ω hω ω hω hanti rfl
    have hcharge : charge ω = TiltedIsing.columnHeight φ (s.fixedTransverse, x₂) :=
      charge_column_eq_columnHeight φ (s.fixedTransverse, x₂)
    have hcut (z : ℤ) : ω z = decide (z < charge ω) := by
      calc
        ω z = sorted ω z := congrFun hgraph z
        _ = decide (z < charge ω) := rfl
    have hface : IsSurfacePlaquette φ (s.fixedTransverse, x₂, s.normalLevel - 1) 2 ↔
        (ω (s.normalLevel - 1) = true ∧ ω s.normalLevel = false) := by
      simp [IsSurfacePlaquette, ω, fiber, setCubeCoord, TiltedIsing.unitVec]
    rw [hface, ← hcharge, hcut (s.normalLevel - 1), hcut s.normalLevel]
    simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    omega

/-- A negatively oriented intermediate wall row has no common oriented reference plaquettes.
This is a consequence of the actual surface-plaquette intersection and the stack's wall-face
values, rather than part of the common-face definition (the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
theorem innerStackCommonFaces_eq_empty_of_negative (φ : ℤ × ℤ × ℤ → Bool)
    {n Θ₁ Θ₂ : ℕ+} {M : ℕ} {H : ℤ × ℤ × ℤ → Bool}
    (s : InnerWallStack n Θ₁ Θ₂ M H) (hnegative : ¬ s.orientationPositive)
    (hφ : IsMonotoneSurface φ) :
    innerStackCommonFaces φ s = ∅ := by
  classical
  ext x₂
  constructor
  · intro hx
    simp only [innerStackCommonFaces, Finset.mem_filter] at hx
    rcases hx with ⟨hrow, hfaces⟩
    have hwall := s.wallFaces x₂ hrow
    have hbase := hfaces.1.symm.trans hwall.1
    have hupper := hfaces.2.symm.trans hwall.2
    have hmono : φ (innerStackFaceBaseCoords s.axis s.normalLevel s.fixedTransverse x₂ +
        TiltedIsing.unitVec s.axis) ≤
      φ (innerStackFaceBaseCoords s.axis s.normalLevel s.fixedTransverse x₂) := by
      rcases s.axis_cases with haxis | haxis
      · let c := innerStackFaceBaseCoords s.axis s.normalLevel s.fixedTransverse x₂
        have hcoord : c + TiltedIsing.unitVec 0 = stepCube c 0 := by
          cases c with
          | mk x yz => cases yz with
            | mk y z => simp [stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec]
        simpa [haxis, c] using (calc
          φ (c + TiltedIsing.unitVec 0) = φ (stepCube c 0) := congrArg φ hcoord
          _ ≤ φ c := hφ.1 c)
      · let c := innerStackFaceBaseCoords s.axis s.normalLevel s.fixedTransverse x₂
        have hcoord : c + TiltedIsing.unitVec 2 = stepCube c 2 := by
          cases c with
          | mk x yz => cases yz with
            | mk y z => simp [stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec]
        simpa [haxis, c] using (calc
          φ (c + TiltedIsing.unitVec 2) = φ (stepCube c 2) := congrArg φ hcoord
          _ ≤ φ c := hφ.2.2 c)
    have horientation : s.orientationPositive = false := by
      cases hp : s.orientationPositive <;> simp_all
    have hφbase : φ (innerStackFaceBaseCoords s.axis s.normalLevel s.fixedTransverse x₂) = false :=
      by simpa [horientation] using hbase
    have hφupper : φ (innerStackFaceBaseCoords s.axis s.normalLevel s.fixedTransverse x₂ +
        TiltedIsing.unitVec s.axis) = true := by simpa [horientation] using hupper
    have hbad : (true : Bool) ≤ false := by simpa [hφupper, hφbase] using hmono
    exact False.elim ((by decide : ¬ ((true : Bool) ≤ false)) hbad)
  · intro hx
    simp at hx

/-- For a positively oriented row, the common plaquettes are exactly the finite level set of the
reference sorting height. The wall-face values supply the intermediate-surface half of the
intersection; monotonicity and fiber ends identify the reference half (the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
theorem innerStackCommonFaces_eq_heightLevel (φ : ℤ × ℤ × ℤ → Bool)
    {n Θ₁ Θ₂ : ℕ+} {M : ℕ} {H : ℤ × ℤ × ℤ → Bool}
    (s : InnerWallStack n Θ₁ Θ₂ M H) (hpositive : s.orientationPositive)
    (hφ : IsMonotoneSurface φ) (hends : ∀ i : Fin 3, HasFiberEnds i φ) :
    innerStackCommonFaces φ s =
      (Finset.Icc s.firstX₂ s.lastX₂).filter
        (fun x₂ => innerStackReferenceHeight φ s x₂ = s.normalLevel) := by
  classical
  ext x₂
  simp only [innerStackCommonFaces, Finset.mem_filter]
  constructor
  · rintro ⟨hrow, hfaces⟩
    refine ⟨hrow, ?_⟩
    have hwall := s.wallFaces x₂ hrow
    have htrue : s.orientationPositive = true := by simpa using hpositive
    have hHbase : H (innerStackFaceBaseCoords s.axis s.normalLevel s.fixedTransverse x₂) = true :=
      by simpa [htrue] using hwall.1
    have hHupper : H (innerStackFaceBaseCoords s.axis s.normalLevel s.fixedTransverse x₂ +
        TiltedIsing.unitVec s.axis) = false := by simpa [htrue] using hwall.2
    have hφbase : φ (innerStackFaceBaseCoords s.axis s.normalLevel s.fixedTransverse x₂) = true :=
      hfaces.1.symm.trans hHbase
    have hφupper : φ (innerStackFaceBaseCoords s.axis s.normalLevel s.fixedTransverse x₂ +
        TiltedIsing.unitVec s.axis) = false := hfaces.2.symm.trans hHupper
    have hφface : IsSurfacePlaquette φ
        (innerStackFaceBaseCoords s.axis s.normalLevel s.fixedTransverse x₂) s.axis :=
      ⟨hφbase, hφupper⟩
    have hφheight :=
      (innerStack_referencePlaquette_iff_height φ hφ hends s x₂).mp hφface
    exact hφheight
  · rintro ⟨hrow, hheight⟩
    refine ⟨hrow, ?_⟩
    have hφface := (innerStack_referencePlaquette_iff_height φ hφ hends s x₂).mpr hheight
    rcases hφface with ⟨hφbase, hφupper⟩
    have hwall := s.wallFaces x₂ hrow
    have htrue : s.orientationPositive = true := by simpa using hpositive
    have hHbase : H (innerStackFaceBaseCoords s.axis s.normalLevel s.fixedTransverse x₂) = true :=
      by simpa [htrue] using hwall.1
    have hHupper : H (innerStackFaceBaseCoords s.axis s.normalLevel s.fixedTransverse x₂ +
        TiltedIsing.unitVec s.axis) = false := by simpa [htrue] using hwall.2
    exact ⟨hHbase.trans hφbase.symm, hHupper.trans hφupper.symm⟩

private theorem finite_level_set_interval (h : ℤ → ℤ)
    (hanti : ∀ x y, x ≤ y → h y ≤ h x) (a b c : ℤ) (hab : a ≤ b) :
    let F := (Finset.Icc a b).filter (fun x => h x = c)
    F = ∅ ∨ ∃ lo hi, lo ≤ hi ∧ F = Finset.Icc lo hi := by
  classical
  dsimp
  by_cases hne : ((Finset.Icc a b).filter (fun x => h x = c)).Nonempty
  · let F := (Finset.Icc a b).filter (fun x => h x = c)
    let lo := F.min' hne
    let hi := F.max' hne
    have hlo : lo ∈ F := Finset.min'_mem F hne
    have hhi : hi ∈ F := Finset.max'_mem F hne
    have hloVal : h lo = c := (Finset.mem_filter.mp hlo).2
    have hhiVal : h hi = c := (Finset.mem_filter.mp hhi).2
    right
    have hlohi : lo ≤ hi := by
      have hminmax : lo ≤ hi := Finset.min'_le F hi hhi
      exact hminmax
    refine ⟨lo, hi, hlohi, ?_⟩
    ext x
    constructor
    · intro hx
      have hxlo : lo ≤ x := Finset.min'_le F x hx
      have hxhi : x ≤ hi := Finset.le_max' F x hx
      exact Finset.mem_Icc.mpr ⟨hxlo, hxhi⟩
    · intro hx
      have hxlo : lo ≤ x := (Finset.mem_Icc.mp hx).1
      have hxhi : x ≤ hi := (Finset.mem_Icc.mp hx).2
      have hxleft : h x ≤ c := by simpa [hloVal] using hanti lo x hxlo
      have hxright : c ≤ h x := by simpa [hhiVal] using hanti x hi hxhi
      have hxab : x ∈ Finset.Icc a b := by
        have hloa : a ≤ lo := (Finset.mem_Icc.mp (Finset.mem_filter.mp hlo).1).1
        have hhib : hi ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hhi).1).2
        exact Finset.mem_Icc.mpr ⟨le_trans hloa hxlo, le_trans hxhi hhib⟩
      exact Finset.mem_filter.mpr ⟨hxab, le_antisymm hxleft hxright⟩
  · left
    exact Finset.not_nonempty_iff_eq_empty.mp hne

/-- Inner stack intersection (the proof of Lemma 3.20 [`lem:sos-stack-cover`]): a negative wall row has no
common reference faces. For a positive row on a monotone reference, the common faces in the
finite row along `x₂` are empty or one interval. The interval is the straight row after diagonal
projection; every index in that row has the same normal axis and consecutive `x₂` coordinate. -/
theorem sosStackCover_innerStackIntersection (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (φ : PeriodicMonotoneReference n Θ₁ Θ₂ M) (H : ℤ × ℤ × ℤ → Bool)
    (s : InnerWallStack n Θ₁ Θ₂ M H) :
    innerStackCommonFaces φ.1 s = ∅ ∨
      ∃ (lo hi : ℤ) (J : StraightRow), innerStackCommonFaces φ.1 s = Finset.Icc lo hi ∧
        J.tiles = innerStackDiagonalProjection s (innerStackCommonFaces φ.1 s) := by
  by_cases hpositive : s.orientationPositive
  · have hends : ∀ i : Fin 3, HasFiberEnds i φ.1 :=
      fun i => hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M φ.1 φ.2.1 i
    have hφ : IsMonotoneSurface φ.1 := φ.2.2
    have hcommon := innerStackCommonFaces_eq_heightLevel φ.1 s hpositive hφ hends
    have hanti := innerStackReferenceHeight_antitone φ.1 hφ hends s
    have hset := finite_level_set_interval (innerStackReferenceHeight φ.1 s) hanti
        s.firstX₂ s.lastX₂ s.normalLevel s.ordered
    rcases hset with hempty | ⟨lo, hi, hlohi, hinterval⟩
    · left
      rw [hcommon]
      exact hempty
    · right
      have hc : innerStackCommonFaces φ.1 s = Finset.Icc lo hi := by
        rw [hcommon]
        exact hinterval
      refine ⟨lo, hi, innerStackStraightRow s lo hi, hc, ?_⟩
      rw [hc]
      exact (innerStackStraightProjectedRow_eq_tiles s lo hi hlohi).symm
  · left
    exact innerStackCommonFaces_eq_empty_of_negative φ.1 s hpositive φ.2.2

/-!
## `lem:sos-stack-cover#inner-stack-intersection`

```lean
theorem sosStackCover_innerStackIntersection (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (φ : PeriodicMonotoneReference n Θ₁ Θ₂ M) (H : ℤ × ℤ × ℤ → Bool)
    (s : InnerWallStack n Θ₁ Θ₂ M H) :
    innerStackCommonFaces φ.1 s = ∅ ∨
      ∃ (lo hi : ℤ) (J : StraightRow), innerStackCommonFaces φ.1 s = Finset.Icc lo hi ∧
        J.tiles = innerStackDiagonalProjection s (innerStackCommonFaces φ.1 s)
```

* Source hypothesis, a monotone reference on the periodic lift: `φ : PeriodicMonotoneReference ...`;
  its subtype carries `φ.2.2 : IsMonotoneSurface φ.1`.
* Source hypothesis, an intermediate surface on that lift: `H` and the `intermediateCarrier`
  field of `s`.
* Source hypothesis, a finite row along `x₂` with normal axis `x₁` or `x₃`: `s` and its
  `axis_cases` field.
* Source quantifier, for every such stack: the binders `n Θ₁ Θ₂ M φ H s` in the declaration.
* Source conclusion, the common-face intersection is empty or one interval: the disjunction and
  `Finset.Icc` equality.
* Source conclusion, the interval projects to a straight row of identical lozenges: the witness
  `J : StraightRow` and equality of `J.tiles` with the diagonal projection.
* `innerStackCommonFaces` records equality of both endpoint spins for the same bond
  in `H` and `φ`; negative-row emptiness and the positive height-level characterization are proved
  in `innerStackCommonFaces_eq_empty_of_negative` and
  `innerStackCommonFaces_eq_heightLevel`.

```text
'TiltedIsing.Impl.Sos.sosStackCover_innerStackIntersection' depends on axioms:
  [propext, Classical.choice, Quot.sound]
```
-/

end TiltedIsing.Impl.Sos

end
