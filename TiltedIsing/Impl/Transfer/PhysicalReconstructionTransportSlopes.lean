-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalReconstructionPalmGeometry
public import TiltedIsing.Impl.Transfer.LiftSublinearGrowth

import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic

/-!
# Plaquette transport for the physical reference slopes

The orientation-i wall plaquettes over a physical base edge are exactly the integer levels between
the two graph heights. This is the deterministic counting step for the source mass transport in
`lem:physical-reconstruction#transport-slopes`, the proof of Lemma 6.15 [`lem:physical-reconstruction`].
-/

@[expose] public section

open MeasureTheory
open TiltedIsing.Impl.Dimers
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open scoped ENNReal

namespace TiltedIsing.Impl.Transfer

/-- The positive physical base step in one of the two horizontal directions. -/
def physicalSlopeBaseStep (i : Fin 2) : HexCoord :=
  if i = 0 then (1, 0) else (0, 1)

/-- The corresponding three-dimensional normal. -/
def physicalSlopeNormal (i : Fin 2) : Fin 3 := ⟨i.val, by omega⟩

@[simp] theorem physicalSlopeNormal_zero : physicalSlopeNormal (0 : Fin 2) = 0 := by
  simp [physicalSlopeNormal]

@[simp] theorem physicalSlopeNormal_one : physicalSlopeNormal (1 : Fin 2) = 1 := by
  simp [physicalSlopeNormal]

@[simp] theorem physicalSlopeBaseStep_zero : physicalSlopeBaseStep (0 : Fin 2) = (1, 0) := by
  simp [physicalSlopeBaseStep]

@[simp] theorem physicalSlopeBaseStep_one : physicalSlopeBaseStep (1 : Fin 2) = (0, 1) := by
  simp [physicalSlopeBaseStep]

/-- The lower-corner cube at physical base point `z` and vertical level `k`. -/
def physicalSlopeCube (z : HexCoord) (k : ℤ) : ℤ × ℤ × ℤ := (z.1, z.2, k)

private theorem physicalSlopeUnit_zero : TiltedIsing.unitVec (0 : Fin 3) = (1, 0, 0) := rfl

private theorem physicalSlopeUnit_one : TiltedIsing.unitVec (1 : Fin 3) = (0, 1, 0) := rfl

/-- A normal-i plaquette at `z` occurs precisely at a vertical level between the two graph
heights (the proof of Lemma 6.15 [`lem:physical-reconstruction`]). -/
theorem physicalSlopePlaquette_iff_heightInterval
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (TiltedIsing.Impl.Lozenge.matchingSurface M))
    (i : Fin 2) (z : HexCoord) (k : ℤ) :
    IsSurfacePlaquette (TiltedIsing.Impl.Lozenge.matchingSurface M)
      (physicalSlopeCube z k) (physicalSlopeNormal i) ↔
      TiltedIsing.columnHeight (TiltedIsing.Impl.Lozenge.matchingSurface M)
          (z + physicalSlopeBaseStep i) ≤ k ∧
        k < TiltedIsing.columnHeight (TiltedIsing.Impl.Lozenge.matchingSurface M) z := by
  by_cases hi : i = 0
  · subst i
    rw [physicalSlopeNormal_zero, physicalSlopeBaseStep_zero]
    simp only [IsSurfacePlaquette, physicalSlopeCube]
    rw [physicalSlopeUnit_zero]
    simp only [Prod.mk_add_mk, add_zero, zero_add]
    have hcoord : ((z + (1, 0)).1, (z + (1, 0)).2, k) =
        (z.1 + 1, z.2, k) := by ext <;> simp
    have hg₂ : TiltedIsing.Impl.Lozenge.matchingSurface M (z.1 + 1, z.2, k) =
        decide (k < TiltedIsing.columnHeight
          (TiltedIsing.Impl.Lozenge.matchingSurface M) (z + (1, 0))) := by
      have h := hgraph (z + (1, 0)) k
      simpa only [hcoord] using h
    rw [hgraph z k, hg₂]
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨h₂, h₁⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨h₂, h₁⟩
  · have hi' : i = 1 := Fin.ext (by have := i.isLt; omega)
    subst i
    rw [physicalSlopeNormal_one, physicalSlopeBaseStep_one]
    simp only [IsSurfacePlaquette, physicalSlopeCube]
    rw [physicalSlopeUnit_one]
    simp only [Prod.mk_add_mk, add_zero, zero_add]
    have hcoord : ((z + (0, 1)).1, (z + (0, 1)).2, k) =
        (z.1, z.2 + 1, k) := by ext <;> simp
    have hg₂ : TiltedIsing.Impl.Lozenge.matchingSurface M (z.1, z.2 + 1, k) =
        decide (k < TiltedIsing.columnHeight
          (TiltedIsing.Impl.Lozenge.matchingSurface M) (z + (0, 1))) := by
      have h := hgraph (z + (0, 1)) k
      simpa only [hcoord] using h
    rw [hgraph z k, hg₂]
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨h₂, h₁⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨h₂, h₁⟩

/-- The source plaquettes over a fixed physical edge correspond to the integer interval between
the adjacent fiber heights. -/
theorem physicalSlopePlaquette_level_set
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (TiltedIsing.Impl.Lozenge.matchingSurface M))
    (i : Fin 2) (z : HexCoord) :
    {k : ℤ | IsSurfacePlaquette (TiltedIsing.Impl.Lozenge.matchingSurface M)
      (physicalSlopeCube z k)
      (physicalSlopeNormal i)} =
      Set.Ico
        (TiltedIsing.columnHeight (TiltedIsing.Impl.Lozenge.matchingSurface M)
          (z + physicalSlopeBaseStep i))
        (TiltedIsing.columnHeight (TiltedIsing.Impl.Lozenge.matchingSurface M) z) := by
  ext k
  exact physicalSlopePlaquette_iff_heightInterval M hgraph i z k

private theorem physicalSlopeMatchingSurface_antitone
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) (i : Fin 3) :
    AntitoneIn i (TiltedIsing.Impl.Lozenge.matchingSurface M) := by
  intro c
  have hmono := TiltedIsing.Impl.Lozenge.matchingSurface_monotone M
  by_cases htop : TiltedIsing.Impl.Lozenge.matchingSurface M (stepCube c i) = true
  · have hdown := hmono (stepCube c i) i (by simpa using htop)
    have hcoord : stepCube c i - TiltedIsing.unitVec i = c := by
      rcases c with ⟨x, y, z⟩
      fin_cases i <;> simp [stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec,
        Prod.mk_sub_mk]
    rw [hcoord] at hdown
    simp [htop, hdown]
  · cases hval : TiltedIsing.Impl.Lozenge.matchingSurface M (stepCube c i) with
    | false => simp [hval]
    | true => exact False.elim (htop hval)

/-- The graph height decreases along each positive horizontal direction because the lifted
matching surface is coordinatewise monotone. -/
theorem physicalSlopeHeight_antitone
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (TiltedIsing.Impl.Lozenge.matchingSurface M))
    (i : Fin 2) (z : HexCoord) :
    TiltedIsing.columnHeight (TiltedIsing.Impl.Lozenge.matchingSurface M)
        (z + physicalSlopeBaseStep i) ≤
      TiltedIsing.columnHeight (TiltedIsing.Impl.Lozenge.matchingSurface M) z := by
  have hends := (TiltedIsing.Impl.Transfer.matchingSurface_graph_iff_vertical_ends M).mp hgraph
  have hanti := physicalSlopeMatchingSurface_antitone M
  by_cases hi : i = 0
  · subst i
    rw [physicalSlopeBaseStep_zero]
    simp only [Prod.add_def, add_zero, zero_add]
    rw [← charge_column_eq_columnHeight, ← charge_column_eq_columnHeight]
    apply charge_mono
      (fiber 2 (TiltedIsing.Impl.Lozenge.matchingSurface M)
        (z.1 + 1, z.2, 0))
      (fiber 2 (TiltedIsing.Impl.Lozenge.matchingSurface M) (z.1, z.2, 0))
    · exact hends (z.1 + 1, z.2, 0)
    · exact hends (z.1, z.2, 0)
    · intro q
      have h := hanti 0 (z.1, z.2, q)
      simpa [AntitoneIn, stepCube, setCubeCoord, cubeCoord, fiber,
        TiltedIsing.unitVec] using h
  · have hi' : i = 1 := Fin.ext (by have := i.isLt; omega)
    subst i
    rw [physicalSlopeBaseStep_one]
    simp only [Prod.add_def, add_zero, zero_add]
    rw [← charge_column_eq_columnHeight, ← charge_column_eq_columnHeight]
    apply charge_mono
      (fiber 2 (TiltedIsing.Impl.Lozenge.matchingSurface M)
        (z.1, z.2 + 1, 0))
      (fiber 2 (TiltedIsing.Impl.Lozenge.matchingSurface M) (z.1, z.2, 0))
    · exact hends (z.1, z.2 + 1, 0)
    · exact hends (z.1, z.2, 0)
    · intro q
      have h := hanti 1 (z.1, z.2, q)
      simpa [AntitoneIn, stepCube, setCubeCoord, cubeCoord, fiber,
        TiltedIsing.unitVec] using h

/-- The number of normal-i plaquettes between two graph columns is the drop in their heights. -/
theorem physicalSlopePlaquette_count
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (TiltedIsing.Impl.Lozenge.matchingSurface M))
    (i : Fin 2) (z : HexCoord) :
    Set.ncard {k : ℤ | IsSurfacePlaquette
      (TiltedIsing.Impl.Lozenge.matchingSurface M) (physicalSlopeCube z k)
      (physicalSlopeNormal i)} =
      (TiltedIsing.columnHeight (TiltedIsing.Impl.Lozenge.matchingSurface M) z -
        TiltedIsing.columnHeight (TiltedIsing.Impl.Lozenge.matchingSurface M)
          (z + physicalSlopeBaseStep i)).toNat := by
  rw [physicalSlopePlaquette_level_set M hgraph i z]
  have hmono := physicalSlopeHeight_antitone M hgraph i z
  simp only [Set.ncard_Ico, Int.card_Ico]

/-- The reference height on the Palm-rooted graph, expressed in the matching-surface
coordinates. The shift by `(1,1)` puts the root horizontal face over physical square zero. -/
noncomputable def physicalPalmReferenceHeight
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) (z : HexCoord) : ℤ :=
  TiltedIsing.columnHeight (TiltedIsing.Impl.Lozenge.matchingSurface M) (z + (1, 1)) - 1

/-- The rooted horizontal face fixes the reference height at zero. -/
theorem physicalPalmReferenceHeight_zero
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (TiltedIsing.Impl.Lozenge.matchingSurface M))
    (hroot : M.val (blackVertex 0) = 2) :
    physicalPalmReferenceHeight M (0, 0) = 0 := by
  have hanchor := physicalHorizontalAnchor_root M hgraph hroot
  dsimp [physicalHorizontalAnchor] at hanchor
  have hfirst := congrArg Prod.fst hanchor
  change 1 - TiltedIsing.columnHeight (matchingSurface M) (1, 1) = 0 at hfirst
  have hheight : TiltedIsing.columnHeight (matchingSurface M) (1, 1) = 1 := by
    omega
  simp [physicalPalmReferenceHeight, hheight]

/-- A horizontal-face anchor receives exactly the reference-height drop across its adjacent
physical edge (the proof of Lemma 6.15 [`lem:physical-reconstruction`]). This is the deterministic incoming-mass
identity used on the Palm section. -/
theorem physicalSlopePlaquette_count_eq_referenceDrop
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (TiltedIsing.Impl.Lozenge.matchingSurface M))
    (hroot : M.val (blackVertex 0) = 2) (i : Fin 2) :
    (Set.ncard {k : ℤ | IsSurfacePlaquette (matchingSurface M)
      (physicalSlopeCube (1, 1) k) (physicalSlopeNormal i)} : ℤ) =
      physicalPalmReferenceHeight M (0, 0) -
        physicalPalmReferenceHeight M (physicalSlopeBaseStep i) := by
  rw [physicalSlopePlaquette_count M hgraph i (1, 1)]
  have hdrop : 0 ≤
      TiltedIsing.columnHeight (matchingSurface M) (1, 1) -
        TiltedIsing.columnHeight (matchingSurface M)
          ((1, 1) + physicalSlopeBaseStep i) := by
    exact sub_nonneg.mpr (physicalSlopeHeight_antitone M hgraph i (1, 1))
  rw [Int.toNat_of_nonneg hdrop]
  have hrootHeight : TiltedIsing.columnHeight (matchingSurface M) (1, 1) = 1 := by
    have hanchor := physicalHorizontalAnchor_root M hgraph hroot
    dsimp [physicalHorizontalAnchor] at hanchor
    have hfirst := congrArg Prod.fst hanchor
    change 1 - TiltedIsing.columnHeight (matchingSurface M) (1, 1) = 0 at hfirst
    omega
  simp only [physicalPalmReferenceHeight]
  rw [hrootHeight]
  simp only [Prod.mk_add_mk, zero_add, add_zero]
  have hbase : (1, 1) + physicalSlopeBaseStep i =
      physicalSlopeBaseStep i + (1, 1) := by ext <;> simp [add_comm]
  rw [hbase]
  omega

private theorem physicalSlope_matchingHeight_liftShift
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) (v p : HexCoord) :
    matchingHeight (TiltedIsing.Impl.Transfer.liftShift v M) p =
      matchingHeight M (p + v) - matchingHeight M v := by
  let N := translatePlaneMatching (-v) M
  let f : HexCoord → ℤ := fun q => matchingHeight M (q + v) - matchingHeight M v
  have hzero : f 0 = 0 := by simp [f]
  have he : ∀ q, f (q + (1, 0)) = f q + matchingEastStep N q := by
    intro q
    have hstep : matchingEastStep N q = matchingEastStep M (q + v) := by
      simp [N, translatePlaneMatching, matchingEastStep, translateHex, blackVertex]
      rfl
    have hheight := matchingHeight_east M (q + v)
    have harg : q + (1, 0) + v = (q + v) + (1, 0) := by ext <;> simp <;> ring
    change matchingHeight M (q + (1, 0) + v) - matchingHeight M v =
      (matchingHeight M (q + v) - matchingHeight M v) + matchingEastStep N q
    rw [harg, hheight, hstep]
    ring
  have hn : ∀ q, f (q + (0, 1)) = f q + matchingNorthStep N q := by
    intro q
    have hstep : matchingNorthStep N q = matchingNorthStep M (q + v) := by
      simp [N, translatePlaneMatching, matchingNorthStep, translateHex, whiteVertex]
      rfl
    have hheight := matchingHeight_north M (q + v)
    have harg : q + (0, 1) + v = (q + v) + (0, 1) := by ext <;> simp <;> ring
    change matchingHeight M (q + (0, 1) + v) - matchingHeight M v =
      (matchingHeight M (q + v) - matchingHeight M v) + matchingNorthStep N q
    rw [harg, hheight, hstep]
    ring
  have h := matchingHeight_unique N f he hn p
  change f p = matchingHeight N p + f 0 at h
  rw [hzero, add_zero] at h
  simpa [N, f, TiltedIsing.Impl.Transfer.liftShift] using h.symm

private theorem physicalSlope_surface_liftShift
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) (v : HexCoord)
    (c : ℤ × ℤ × ℤ) :
    matchingSurface (TiltedIsing.Impl.Transfer.liftShift v M) c =
      matchingSurface M (c + (v.1 + matchingHeight M v,
        v.2 + matchingHeight M v, matchingHeight M v)) := by
  have hp : diagProj (c + (v.1 + matchingHeight M v,
      v.2 + matchingHeight M v, matchingHeight M v)) = diagProj c + v := by
    ext <;> simp [diagProj] <;> ring
  simp only [matchingSurface, hp, physicalSlope_matchingHeight_liftShift]
  change decide (c.2.2 ≤ matchingHeight M (diagProj c + v) - matchingHeight M v) =
    decide (c.2.2 + matchingHeight M v ≤ matchingHeight M (diagProj c + v))
  apply Bool.decide_congr
  omega

private theorem physicalSlope_graph_liftShift
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (matchingSurface M)) (v : HexCoord) :
    IsGraphConfiguration (matchingSurface (TiltedIsing.Impl.Transfer.liftShift v M)) := by
  have hends := (matchingSurface_graph_iff_vertical_ends M).mp hgraph
  have hshift : HasFiberEnds 2
      (matchingSurface (TiltedIsing.Impl.Transfer.liftShift v M)) := by
    intro c
    let n := matchingHeight M v
    obtain ⟨⟨L, hL⟩, ⟨R, hR⟩⟩ :=
      hends (c.1 + v.1 + n, c.2.1 + v.2 + n, 0)
    refine ⟨⟨L - n, ?_⟩, ⟨R - n, ?_⟩⟩
    · intro z hz
      have hsurf := physicalSlope_surface_liftShift M v (c.1, c.2.1, z)
      have hcoord :
          (c.1, c.2.1, z) + (v.1 + n, v.2 + n, n) =
            (c.1 + v.1 + n, c.2.1 + v.2 + n, z + n) := by
        ext <;> simp [n] <;> ring
      have hsource := hL (z + n) (by omega)
      rw [hcoord] at hsurf
      simpa only [fiber, setCubeCoord] using hsurf.trans hsource
    · intro z hz
      have hsurf := physicalSlope_surface_liftShift M v (c.1, c.2.1, z)
      have hcoord :
          (c.1, c.2.1, z) + (v.1 + n, v.2 + n, n) =
            (c.1 + v.1 + n, c.2.1 + v.2 + n, z + n) := by
        ext <;> simp [n] <;> ring
      have hsource := hR (z + n) (by omega)
      rw [hcoord] at hsurf
      simpa only [fiber, setCubeCoord] using hsurf.trans hsource
  exact (matchingSurface_graph_iff_vertical_ends
    (TiltedIsing.Impl.Transfer.liftShift v M)).mpr hshift

/-- The graph height changes by the vertical component of the normalized diagonal shift. -/
private theorem physicalSlope_columnHeight_liftShift
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (matchingSurface M)) (v z : HexCoord) :
    TiltedIsing.columnHeight
        (matchingSurface (TiltedIsing.Impl.Transfer.liftShift v M)) z =
      TiltedIsing.columnHeight (matchingSurface M)
          (z + (v.1 + matchingHeight M v, v.2 + matchingHeight M v)) -
        matchingHeight M v := by
  let n := matchingHeight M v
  let d : HexCoord := (v.1 + n, v.2 + n)
  let H := TiltedIsing.columnHeight (matchingSurface M) (z + d)
  have hgraph' := physicalSlope_graph_liftShift M hgraph v
  have hcoordBelow : (z.1, z.2, H - n - 1) + (d.1, d.2, n) =
      (z.1 + d.1, z.2 + d.2, H - 1) := by
    ext <;> simp [d, H, n] <;> omega
  have hbelow := physicalSlope_surface_liftShift M v (z.1, z.2, H - n - 1)
  rw [hcoordBelow] at hbelow
  have hsourceBelow :
      matchingSurface M (z.1 + d.1, z.2 + d.2, H - 1) = true := by
    have h := hgraph (z + d) (H - 1)
    simpa [H, d, Prod.mk_add_mk] using h
  rw [hsourceBelow] at hbelow
  have hbelow' :
      matchingSurface (TiltedIsing.Impl.Transfer.liftShift v M)
          (z.1, z.2, H - n - 1) = true := by
    simpa [H] using hbelow
  have hcoordAbove : (z.1, z.2, H - n) + (d.1, d.2, n) =
      (z.1 + d.1, z.2 + d.2, H) := by
    ext <;> simp [d, H, n] <;> omega
  have habove := physicalSlope_surface_liftShift M v (z.1, z.2, H - n)
  rw [hcoordAbove] at habove
  have hsourceAbove :
      matchingSurface M (z.1 + d.1, z.2 + d.2, H) = false := by
    have h := hgraph (z + d) H
    simpa [H, d, Prod.mk_add_mk] using h
  rw [hsourceAbove] at habove
  have habove' :
      matchingSurface (TiltedIsing.Impl.Transfer.liftShift v M)
          (z.1, z.2, H - n) = false := by
    simpa [H] using habove
  have hlo : H - n - 1 <
      TiltedIsing.columnHeight (matchingSurface (TiltedIsing.Impl.Transfer.liftShift v M)) z := by
    rw [hgraph' z (H - n - 1)] at hbelow'
    exact decide_eq_true_eq.mp hbelow'
  have hhi : ¬ H - n <
      TiltedIsing.columnHeight (matchingSurface (TiltedIsing.Impl.Transfer.liftShift v M)) z := by
    rw [hgraph' z (H - n)] at habove'
    exact decide_eq_false_iff_not.mp habove'
  have hvalue :
      TiltedIsing.columnHeight (matchingSurface (TiltedIsing.Impl.Transfer.liftShift v M)) z =
        H - n := by omega
  rw [hvalue]

/-- The horizontal-face anchor transforms by the physical diagonal displacement under a
normalized diagonal shift. -/
theorem physicalSlope_horizontalAnchor_liftShift
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (matchingSurface M)) (v z : HexCoord) :
    physicalHorizontalAnchor (TiltedIsing.Impl.Transfer.liftShift v M) z =
      physicalHorizontalAnchor M
          (z + (v.1 + matchingHeight M v, v.2 + matchingHeight M v)) - v := by
  have hheight := physicalSlope_columnHeight_liftShift M hgraph v z
  simp only [physicalHorizontalAnchor, hheight]
  ext <;> simp [Prod.mk_add_mk, Prod.sub_def] <;> ring

private theorem physicalSlope_matchingFaceCube_liftShift
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) (v p : HexCoord) :
    matchingFaceCube (TiltedIsing.Impl.Transfer.liftShift v M) p =
      matchingFaceCube M (p + v) -
        (v.1 + matchingHeight M v, v.2 + matchingHeight M v, matchingHeight M v) := by
  have hheight := physicalSlope_matchingHeight_liftShift M v p
  have horient :
      (TiltedIsing.Impl.Transfer.liftShift v M).val (blackVertex p) =
        M.val (blackVertex (p + v)) := by
    simp [TiltedIsing.Impl.Transfer.liftShift, translatePlaneMatching,
      translateHex, blackVertex]
  have hcases : M.val (blackVertex (p + v)) = 0 ∨
      M.val (blackVertex (p + v)) = 1 ∨ M.val (blackVertex (p + v)) = 2 := by omega
  rw [matchingFaceCube, matchingFaceCube, hheight, horient]
  rcases hcases with h0 | h1 | h2
  · simp [h0, matchingCube, unitVec, Prod.sub_def] <;> omega
  · simp [h1, matchingCube, unitVec, Prod.sub_def] <;> omega
  · simp [h2, matchingCube, unitVec, Prod.sub_def] <;> omega

/-- The physical base square of a lifted lozenge face. -/
def physicalSlopeFaceBase (c : ℤ × ℤ × ℤ) : HexCoord := (c.1, c.2.1)

/-- The destination horizontal-face anchor for the lozenge at a black-triangle anchor. -/
noncomputable def physicalSlopePlaquetteDestination
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) (p : HexCoord) : HexCoord :=
  physicalHorizontalAnchor M (physicalSlopeFaceBase (matchingFaceCube M p))

/-- The source plaquette to horizontal-face destination map is translation covariant on graph
lifts, including the vertical normalization in `liftShift`. -/
theorem physicalSlopePlaquetteDestination_liftShift
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (matchingSurface M)) (v p : HexCoord) :
    physicalSlopePlaquetteDestination (TiltedIsing.Impl.Transfer.liftShift v M) p =
      physicalSlopePlaquetteDestination M (p + v) - v := by
  let n := matchingHeight M v
  have hface := physicalSlope_matchingFaceCube_liftShift M v p
  have hbase :
      physicalSlopeFaceBase (matchingFaceCube (TiltedIsing.Impl.Transfer.liftShift v M) p) +
          (v.1 + n, v.2 + n) =
        physicalSlopeFaceBase (matchingFaceCube M (p + v)) := by
    rw [hface]
    simp [physicalSlopeFaceBase, Prod.sub_def, Prod.add_def, n]
  rw [physicalSlopePlaquetteDestination, physicalSlopePlaquetteDestination]
  rw [physicalSlope_horizontalAnchor_liftShift M hgraph v
    (physicalSlopeFaceBase (matchingFaceCube (TiltedIsing.Impl.Transfer.liftShift v M) p))]
  rw [hbase]

/-- Every destination of the plaquette transport is an orientation-2 horizontal-face anchor. -/
theorem physicalSlopePlaquetteDestination_orientation
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (matchingSurface M)) (p : HexCoord) :
    M.val (blackVertex (physicalSlopePlaquetteDestination M p)) = 2 := by
  exact physicalHorizontalAnchor_orientation M hgraph
    (physicalSlopeFaceBase (matchingFaceCube M p))

/-- For an orientation-2-rooted matching, destination zero is precisely the horizontal face
over the root square `(1,1)`. -/
theorem physicalSlopePlaquetteDestination_eq_zero_iff_rootBase
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (matchingSurface M))
    (hroot : M.val (blackVertex 0) = 2) (p : HexCoord) :
    physicalSlopePlaquetteDestination M p = 0 ↔
      physicalSlopeFaceBase (matchingFaceCube M p) = (1, 1) := by
  unfold physicalSlopePlaquetteDestination
  constructor
  · intro h
    have hrootAnchor := physicalHorizontalAnchor_root M hgraph hroot
    apply physicalHorizontalAnchor_injective M hgraph
    exact h.trans hrootAnchor.symm
  · intro h
    rw [h, physicalHorizontalAnchor_root M hgraph hroot]

/-- Source black-triangle anchors whose selected lozenge is normal to direction `i` and whose
destination is the rooted horizontal face. -/
def physicalSlopeRootIncomingAnchors
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) (i : Fin 2) : Set HexCoord :=
  {p | M.val (blackVertex p) = physicalSlopeNormal i ∧
    physicalSlopePlaquetteDestination M p = (0, 0)}

/-- The source mass transport: a normal-i plaquette sends one unit from its black-triangle
anchor to the horizontal face over the higher adjacent square. It is extended by zero off the
almost-sure graph-lift carrier. -/
noncomputable def physicalSlopeTransport
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) (i : Fin 2)
    (x y : HexCoord) : ℝ≥0∞ := by
  classical
  exact if IsGraphConfiguration (matchingSurface M) then
    if M.val (blackVertex x) = physicalSlopeNormal i ∧
        physicalSlopePlaquetteDestination M x = y then 1 else 0
  else 0

private theorem physicalSlope_measurableMatchingEastStep (p : HexCoord) :
    Measurable (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
      matchingEastStep M p) := by
  unfold matchingEastStep
  exact (measurable_of_countable
      (fun j : Fin 3 => if j = 0 then (-1 : ℤ) else 0)).comp
    ((measurable_pi_apply (blackVertex p)).comp measurable_subtype_coe)

private theorem physicalSlope_measurableMatchingNorthStep (p : HexCoord) :
    Measurable (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
      matchingNorthStep M p) := by
  unfold matchingNorthStep
  exact (measurable_of_countable
      (fun j : Fin 3 => if j = 1 then (-1 : ℤ) else 0)).comp
    ((measurable_pi_apply (whiteVertex p)).comp measurable_subtype_coe)

private theorem physicalSlope_measurableIntegerIntegral
    (f : ℤ → TiltedIsing.Impl.Dimers.PlaneHoneycombMatching → ℤ)
    (hf : ∀ z, Measurable (f z)) (z : ℤ) :
    Measurable (fun M => integerIntegral (fun q => f q M) z) := by
  induction z using Int.induction_on with
  | zero => simpa using
      (measurable_const : Measurable
        (fun _ : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching => (0 : ℤ)))
  | succ z ih =>
      have hrec : (fun M => integerIntegral (fun q => f q M) (z + 1)) =
          fun M => integerIntegral (fun q => f q M) z + f z M := by
        funext M
        exact integerIntegral_step (fun q => f q M) z
      rw [hrec]
      exact ih.add (hf z)
  | pred z ih =>
      have hrec :
          (fun M => integerIntegral (fun q => f q M) (-(z : ℤ) - 1)) =
            fun M => integerIntegral (fun q => f q M) (-(z : ℤ)) -
              f (-(z : ℤ) - 1) M := by
        funext M
        have hh := integerIntegral_step (fun q => f q M) (-(z : ℤ) - 1)
        have hidx : -(z : ℤ) - 1 + 1 = -(z : ℤ) := by omega
        rw [hidx] at hh
        omega
      rw [hrec]
      exact ih.sub (hf (-(z : ℤ) - 1))

private theorem physicalSlope_measurableMatchingHeight (p : HexCoord) :
    Measurable (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
      matchingHeight M p) := by
  unfold matchingHeight
  exact (physicalSlope_measurableIntegerIntegral
      (fun y M => matchingNorthStep M (0, y))
      (fun y => physicalSlope_measurableMatchingNorthStep (0, y)) p.2).add
    (physicalSlope_measurableIntegerIntegral
      (fun x M => matchingEastStep M (x, p.2))
      (fun x => physicalSlope_measurableMatchingEastStep (x, p.2)) p.1)

private theorem physicalSlope_measurableMatchingFaceCube (p : HexCoord) :
    Measurable (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
      matchingFaceCube M p) := by
  have hchoice : Measurable (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
      M.val (blackVertex p)) :=
    (measurable_pi_apply (blackVertex p)).comp measurable_subtype_coe
  have hformula : Measurable (fun q : ℤ × Fin 3 =>
      matchingCube p q.1 +
        (if q.2 = 0 then 0 else if q.2 = 1 then unitVec 0
          else unitVec 0 + unitVec 1)) := measurable_of_countable _
  change Measurable (fun M =>
    (fun q : ℤ × Fin 3 => matchingCube p q.1 +
      (if q.2 = 0 then 0 else if q.2 = 1 then unitVec 0
        else unitVec 0 + unitVec 1))
      (matchingHeight M p, M.val (blackVertex p)))
  exact hformula.comp
    ((physicalSlope_measurableMatchingHeight p).prodMk hchoice)

private theorem physicalSlope_measurableSurfaceAt (c : ℤ × ℤ × ℤ) :
    Measurable (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
      matchingSurface M c) := by
  unfold matchingSurface
  exact (measurable_of_countable (fun h : ℤ => decide (c.2.2 ≤ h))).comp
    (physicalSlope_measurableMatchingHeight (diagProj c))

private theorem physicalSlope_measurableHasEnds (c : ℤ × ℤ × ℤ) :
    MeasurableSet {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching |
      HasEnds (fiber 2 (matchingSurface M) c)} := by
  let left : Set TiltedIsing.Impl.Dimers.PlaneHoneycombMatching :=
    {M | ∃ L : ℤ, ∀ z < L, fiber 2 (matchingSurface M) c z = true}
  let right : Set TiltedIsing.Impl.Dimers.PlaneHoneycombMatching :=
    {M | ∃ R : ℤ, ∀ z ≥ R, fiber 2 (matchingSurface M) c z = false}
  have hleftEq : left = ⋃ L : ℤ,
      ⋂ z : {z : ℤ // z < L},
        {M | fiber 2 (matchingSurface M) c z.val = true} := by
    ext M
    simp [left]
  have hrightEq : right = ⋃ R : ℤ,
      ⋂ z : {z : ℤ // z ≥ R},
        {M | fiber 2 (matchingSurface M) c z.val = false} := by
    ext M
    simp [right]
  have hleft : MeasurableSet left := by
    rw [hleftEq]
    apply MeasurableSet.iUnion
    intro L
    apply MeasurableSet.iInter
    intro z
    change MeasurableSet {M | matchingSurface M (setCubeCoord c 2 z.val) = true}
    exact (measurableSet_singleton true).preimage
      (physicalSlope_measurableSurfaceAt (setCubeCoord c 2 z.val))
  have hright : MeasurableSet right := by
    rw [hrightEq]
    apply MeasurableSet.iUnion
    intro R
    apply MeasurableSet.iInter
    intro z
    change MeasurableSet {M | matchingSurface M (setCubeCoord c 2 z.val) = false}
    exact (measurableSet_singleton false).preimage
      (physicalSlope_measurableSurfaceAt (setCubeCoord c 2 z.val))
  have hends : {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching |
      HasEnds (fiber 2 (matchingSurface M) c)} = left ∩ right := by
    ext M
    simp [HasEnds, left, right]
  rw [hends]
  exact hleft.inter hright

private theorem physicalSlope_measurableGraphSet :
    MeasurableSet {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching |
      IsGraphConfiguration (matchingSurface M)} := by
  have hgraph : {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching |
      IsGraphConfiguration (matchingSurface M)} =
        {M | HasFiberEnds 2 (matchingSurface M)} := by
    ext M
    exact matchingSurface_graph_iff_vertical_ends M
  have hends : {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching |
      HasFiberEnds 2 (matchingSurface M)} =
        ⋂ c : ℤ × ℤ × ℤ, {M | HasEnds (fiber 2 (matchingSurface M) c)} := by
    ext M
    simp [HasFiberEnds]
  rw [hgraph, hends]
  exact MeasurableSet.iInter fun c => physicalSlope_measurableHasEnds c

noncomputable def physicalSlopeGraphExtendedColumnHeight
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) (z : ℤ × ℤ) : ℤ :=
  by
    classical
    exact if IsGraphConfiguration (matchingSurface M) then
      TiltedIsing.columnHeight (matchingSurface M) z else 0

private theorem physicalSlope_measurableGraphExtendedColumnHeight (z : ℤ × ℤ) :
    Measurable (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
      physicalSlopeGraphExtendedColumnHeight M z) := by
  classical
  let S : Set TiltedIsing.Impl.Dimers.PlaneHoneycombMatching :=
    {M | IsGraphConfiguration (matchingSurface M)}
  have hS : MeasurableSet S := physicalSlope_measurableGraphSet
  have hgraph : Measurable (fun M : {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching //
      M ∈ S} => physicalSlopeGraphExtendedColumnHeight M.val z) := by
    have hsame : (fun M : {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching //
        M ∈ S} => physicalSlopeGraphExtendedColumnHeight M.val z) =
      fun M => TiltedIsing.columnHeight (matchingSurface M.val) z := by
      funext M
      have hM : IsGraphConfiguration (matchingSurface M.val) := M.property
      change (if IsGraphConfiguration (matchingSurface M.val) then
        TiltedIsing.columnHeight (matchingSurface M.val) z else 0) = _
      rw [if_pos hM]
    rw [hsame]
    exact measurable_columnHeight_on_graph_section S (fun _ hM => hM) z
  have hnotgraph : Measurable (fun M :
      {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching // M ∈ Sᶜ} =>
        physicalSlopeGraphExtendedColumnHeight M.val z) := by
    have hzero : (fun M :
        {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching // M ∈ Sᶜ} =>
          physicalSlopeGraphExtendedColumnHeight M.val z) = fun _ => 0 := by
      funext M
      have hM : ¬ IsGraphConfiguration (matchingSurface M.val) := M.property
      change (if IsGraphConfiguration (matchingSurface M.val) then
        TiltedIsing.columnHeight (matchingSurface M.val) z else 0) = _
      rw [if_neg hM]
    rw [hzero]
    exact measurable_const
  apply Measurable.of_union_range_cover
    (MeasurableEmbedding.subtype_coe hS) (MeasurableEmbedding.subtype_coe hS.compl)
  · intro M hM
    by_cases h : M ∈ S
    · exact Or.inl ⟨⟨M, h⟩, rfl⟩
    · exact Or.inr ⟨⟨M, h⟩, rfl⟩
  · exact hgraph
  · exact hnotgraph

/-- The reference-height increment on the common physical Palm carrier. It is extended by zero
off proper graph lifts so that it is a measurable function on the whole matching space. -/
noncomputable def physicalPalmSlopeIncrement
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) (i : Fin 2) : ℝ :=
  ((physicalSlopeGraphExtendedColumnHeight M
      ((1, 1) + physicalSlopeBaseStep i) -
    physicalSlopeGraphExtendedColumnHeight M (1, 1) : ℤ) : ℝ)

theorem physicalPalmSlopeIncrement_measurable (i : Fin 2) :
    Measurable (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
      physicalPalmSlopeIncrement M i) := by
  exact (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
    ((physicalSlope_measurableGraphExtendedColumnHeight
      ((1, 1) + physicalSlopeBaseStep i)).sub
      (physicalSlope_measurableGraphExtendedColumnHeight (1, 1)))

private theorem physicalSlope_measurableDestination_onGraphSection
    (S : Set TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : ∀ M, M ∈ S → IsGraphConfiguration (matchingSurface M)) (p : HexCoord) :
    Measurable (fun x : {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching // M ∈ S} =>
      physicalSlopePlaquetteDestination x.val p) := by
  have hcoe : Measurable (fun x :
      {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching // M ∈ S} => x.val) :=
    measurable_subtype_coe
  have hface : Measurable (fun x :
      {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching // M ∈ S} =>
        matchingFaceCube x.val p) := (physicalSlope_measurableMatchingFaceCube p).comp hcoe
  have hbase : Measurable (fun x : {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching //
      M ∈ S} => physicalSlopeFaceBase (matchingFaceCube x.val p)) :=
    (measurable_of_countable physicalSlopeFaceBase).comp hface
  have hjoint : Measurable (fun x : HexCoord ×
      {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching // M ∈ S} =>
        physicalHorizontalAnchor x.2.val x.1) := by
    apply measurable_from_prod_countable_right
    intro z
    exact measurable_physicalHorizontalAnchor_on_graph_section S hgraph z
  exact hjoint.comp (hbase.prodMk measurable_id)

/-- The source-specific plaquette transport is measurable on the whole stationary matching
carrier, using its measurable proper-graph section and a zero extension on the null exceptional
set. -/
theorem physicalSlopeTransport_measurable (i : Fin 2) (x y : HexCoord) :
    Measurable (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
      physicalSlopeTransport M i x y) := by
  let S : Set TiltedIsing.Impl.Dimers.PlaneHoneycombMatching :=
    {M | IsGraphConfiguration (matchingSurface M)}
  have hS : MeasurableSet S := physicalSlope_measurableGraphSet
  have hSc : MeasurableSet Sᶜ := hS.compl
  have horientation : Measurable (fun M :
      {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching // M ∈ S} =>
        M.val.val (blackVertex x)) :=
    ((measurable_pi_apply (blackVertex x)).comp measurable_subtype_coe).comp
      measurable_subtype_coe
  have hdestination := physicalSlope_measurableDestination_onGraphSection S
    (fun M hM => hM) x
  have hpair : Measurable (fun M :
      {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching // M ∈ S} =>
        (M.val.val (blackVertex x), physicalSlopePlaquetteDestination M.val x)) :=
    horientation.prodMk hdestination
  have hvalue : Measurable (fun q : Fin 3 × HexCoord =>
      if q.1 = physicalSlopeNormal i ∧ q.2 = y then (1 : ℝ≥0∞) else 0) :=
    measurable_of_countable _
  have hgraphPart : Measurable (fun M :
      {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching // M ∈ S} =>
        physicalSlopeTransport M.val i x y) := by
    have hsame : (fun M :
        {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching // M ∈ S} =>
          physicalSlopeTransport M.val i x y) =
        (fun q : Fin 3 × HexCoord =>
          if q.1 = physicalSlopeNormal i ∧ q.2 = y then (1 : ℝ≥0∞) else 0) ∘
          fun M => (M.val.val (blackVertex x), physicalSlopePlaquetteDestination M.val x) := by
      funext M
      have hgraphM : IsGraphConfiguration (matchingSurface M.val) := M.property
      simp [physicalSlopeTransport, hgraphM]
    rw [hsame]
    exact hvalue.comp hpair
  have hcomplementPart : Measurable (fun M :
      {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching // M ∈ Sᶜ} =>
        physicalSlopeTransport M.val i x y) := by
    have hzero : (fun M :
        {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching // M ∈ Sᶜ} =>
          physicalSlopeTransport M.val i x y) = fun _ => 0 := by
      funext M
      have hnotgraph : ¬ IsGraphConfiguration (matchingSurface M.val) := M.property
      simp [physicalSlopeTransport, hnotgraph]
    rw [hzero]
    exact measurable_const
  apply Measurable.of_union_range_cover
    (MeasurableEmbedding.subtype_coe hS) (MeasurableEmbedding.subtype_coe hSc)
  · intro M hM
    by_cases h : M ∈ S
    · left
      exact ⟨⟨M, h⟩, rfl⟩
    · right
      exact ⟨⟨M, h⟩, rfl⟩
  · exact hgraphPart
  · exact hcomplementPart

/-- On a proper graph lift, each normal-i source anchor sends exactly one unit. -/
theorem physicalSlopeTransport_outflow
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (matchingSurface M)) (i : Fin 2) (x : HexCoord) :
    (∑' y : HexCoord, physicalSlopeTransport M i x y) =
      if M.val (blackVertex x) = physicalSlopeNormal i then 1 else 0 := by
  classical
  by_cases hsource : M.val (blackVertex x) = physicalSlopeNormal i
  · rw [tsum_eq_single (physicalSlopePlaquetteDestination M x)]
    · simp [physicalSlopeTransport, hgraph, hsource]
    · intro y hy
      simp [physicalSlopeTransport, hgraph, hsource, hy, eq_comm]
  · simp [physicalSlopeTransport, hgraph, hsource]

/-- At the Palm root, incoming normal-i mass is exactly the cardinality of the plaquette-anchor
fiber over the root horizontal face. -/
theorem physicalSlopeTransport_inflow_eq_encard
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (matchingSurface M)) (i : Fin 2) :
    (∑' x : HexCoord, physicalSlopeTransport M i x (0, 0)) =
      (physicalSlopeRootIncomingAnchors M i).encard := by
  classical
  have hterm (x : HexCoord) : physicalSlopeTransport M i x (0, 0) =
      if x ∈ physicalSlopeRootIncomingAnchors M i then 1 else 0 := by
    by_cases h : M.val (blackVertex x) = physicalSlopeNormal i ∧
        physicalSlopePlaquetteDestination M x = (0, 0) <;>
      simp [physicalSlopeTransport, hgraph, physicalSlopeRootIncomingAnchors, h]
  simp_rw [hterm]
  have hfun : (fun x : HexCoord =>
      if x ∈ physicalSlopeRootIncomingAnchors M i then (1 : ℝ≥0∞) else 0) =
        (physicalSlopeRootIncomingAnchors M i).indicator (fun _ => 1) := by
    funext x
    by_cases hx : x ∈ physicalSlopeRootIncomingAnchors M i <;> simp [hx]
  rw [hfun, ← tsum_subtype, ENNReal.tsum_set_one]

/-- The nonnegative integer height drop across a rooted horizontal edge. -/
noncomputable def physicalSlopeRootDropNat
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) (i : Fin 2) : ℕ :=
  (physicalPalmReferenceHeight M (0, 0) -
    physicalPalmReferenceHeight M (physicalSlopeBaseStep i)).toNat

theorem physicalSlope_matchingFaceCube_injective_oriented
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) (p q : HexCoord) (i : Fin 3)
    (hp : M.val (blackVertex p) = i) (hq : M.val (blackVertex q) = i)
    (hface : matchingFaceCube M p = matchingFaceCube M q) : p = q := by
  have ep := matchingFaceCube_edge M p
  have eq := matchingFaceCube_edge M q
  rw [hp, hface] at ep
  rw [hq] at eq
  have hblack := congrArg Prod.fst (ep.symm.trans eq)
  simpa [blackVertex] using hblack

theorem physicalSlopeRootIncoming_level_mem
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (matchingSurface M))
    (hroot : M.val (blackVertex 0) = 2) (i : Fin 2)
    (p : physicalSlopeRootIncomingAnchors M i) :
    IsSurfacePlaquette (matchingSurface M)
      (physicalSlopeCube (1, 1) (matchingFaceCube M p.1).2.2)
      (physicalSlopeNormal i) := by
  have hbase := (physicalSlopePlaquetteDestination_eq_zero_iff_rootBase
      M hgraph hroot p.1).mp p.2.2
  have hcube : matchingFaceCube M p.1 =
      physicalSlopeCube (1, 1) (matchingFaceCube M p.1).2.2 := by
    rcases hfacecube : matchingFaceCube M p.1 with ⟨x, y, z⟩
    rw [hfacecube] at hbase
    have hxy : x = 1 ∧ y = 1 := by simpa [physicalSlopeFaceBase] using hbase
    rcases hxy with ⟨rfl, rfl⟩
    rfl
  have hface := matchingFaceCube_surface M p.1
  rw [p.2.1] at hface
  rw [hcube] at hface
  exact hface

/-- The source anchors arriving at a rooted horizontal face are in bijection with its normal-i
wall plaquettes. -/
noncomputable def physicalSlopeRootIncomingEquiv
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (matchingSurface M))
    (hroot : M.val (blackVertex 0) = 2) (i : Fin 2) :
    physicalSlopeRootIncomingAnchors M i ≃
      {k : ℤ | IsSurfacePlaquette (matchingSurface M) (physicalSlopeCube (1, 1) k)
        (physicalSlopeNormal i)} := by
  let hsource (k : ℤ) :=
    matchingSurface_face M (physicalSlopeCube (1, 1) k) (physicalSlopeNormal i)
  refine
    { toFun := fun p => ⟨(matchingFaceCube M p.1).2.2,
        physicalSlopeRootIncoming_level_mem M hgraph hroot i p⟩
      invFun := fun k =>
        ⟨Classical.choose (hsource k.1 k.2), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have hspec := Classical.choose_spec (hsource k.1 k.2)
    have hbase : physicalSlopeFaceBase (matchingFaceCube M
        (Classical.choose (hsource k.1 k.2))) = (1, 1) := by
      have h := congrArg physicalSlopeFaceBase hspec.2.symm
      simpa [physicalSlopeCube, physicalSlopeFaceBase] using h
    exact ⟨hspec.1, (physicalSlopePlaquetteDestination_eq_zero_iff_rootBase
      M hgraph hroot _).2 hbase⟩
  · intro p
    apply Subtype.ext
    have hpbase := (physicalSlopePlaquetteDestination_eq_zero_iff_rootBase
      M hgraph hroot p.1).mp p.2.2
    have hpcube : matchingFaceCube M p.1 =
        physicalSlopeCube (1, 1) (matchingFaceCube M p.1).2.2 := by
      rcases hfacecube : matchingFaceCube M p.1 with ⟨x, y, z⟩
      rw [hfacecube] at hpbase
      have hxy : x = 1 ∧ y = 1 := by
        simpa [physicalSlopeFaceBase] using hpbase
      rcases hxy with ⟨rfl, rfl⟩
      rfl
    have hqmem := physicalSlopeRootIncoming_level_mem M hgraph hroot i p
    have hqspec := Classical.choose_spec (hsource ((matchingFaceCube M p.1).2.2) hqmem)
    have hqface : matchingFaceCube M (Classical.choose
        (hsource ((matchingFaceCube M p.1).2.2) hqmem)) =
          matchingFaceCube M p.1 := by
      exact hqspec.2.symm.trans hpcube.symm
    exact physicalSlope_matchingFaceCube_injective_oriented M _ _
      (physicalSlopeNormal i) hqspec.1 p.2.1 hqface
  · intro k
    apply Subtype.ext
    have hspec := Classical.choose_spec (hsource k.1 k.2)
    have hk := congrArg (fun c : ℤ × ℤ × ℤ => c.2.2) hspec.2
    simpa [physicalSlopeCube] using hk.symm

/-- The number of normal-i source anchors arriving at the rooted horizontal face equals the
number of its normal-i wall plaquettes. -/
theorem physicalSlopeRootIncoming_ncard
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (matchingSurface M))
    (hroot : M.val (blackVertex 0) = 2) (i : Fin 2) :
    (physicalSlopeRootIncomingAnchors M i).ncard =
      Set.ncard {k : ℤ | IsSurfacePlaquette (matchingSurface M)
        (physicalSlopeCube (1, 1) k) (physicalSlopeNormal i)} := by
  exact Set.ncard_congr' (physicalSlopeRootIncomingEquiv M hgraph hroot i)

/-- The number of normal-i plaquettes assigned to the rooted horizontal face is the reference
height drop. -/
theorem physicalSlopeRootIncoming_ncard_eq_referenceDrop
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (matchingSurface M))
    (hroot : M.val (blackVertex 0) = 2) (i : Fin 2) :
    ((physicalSlopeRootIncomingAnchors M i).ncard : ℤ) =
      physicalPalmReferenceHeight M (0, 0) -
        physicalPalmReferenceHeight M (physicalSlopeBaseStep i) := by
  rw [physicalSlopeRootIncoming_ncard M hgraph hroot i,
    physicalSlopePlaquette_count_eq_referenceDrop M hgraph hroot i]

/-- On the common Palm section, the reference increment is the negative of the incoming wall count. -/
theorem physicalPalmSlopeIncrement_eq_negRootDrop
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hM : M ∈ physicalPalmSection) (i : Fin 2) :
    physicalPalmSlopeIncrement M i = -(physicalSlopeRootDropNat M i : ℝ) := by
  have hdrop := physicalSlopeRootIncoming_ncard_eq_referenceDrop M hM.1 hM.2 i
  have hnonneg : 0 ≤ physicalPalmReferenceHeight M (0, 0) -
      physicalPalmReferenceHeight M (physicalSlopeBaseStep i) := by
    rw [← hdrop]
    exact Int.natCast_nonneg _
  have hcast : (physicalSlopeRootDropNat M i : ℤ) =
      physicalPalmReferenceHeight M (0, 0) -
        physicalPalmReferenceHeight M (physicalSlopeBaseStep i) := by
    simp [physicalSlopeRootDropNat, Int.toNat_of_nonneg hnonneg]
  have hheight :
      physicalSlopeGraphExtendedColumnHeight M ((1, 1) + physicalSlopeBaseStep i) -
          physicalSlopeGraphExtendedColumnHeight M (1, 1) =
        physicalPalmReferenceHeight M (physicalSlopeBaseStep i) -
          physicalPalmReferenceHeight M (0, 0) := by
    have hbase : (1, 1) + physicalSlopeBaseStep i =
        physicalSlopeBaseStep i + (1, 1) := by
      ext <;> simp [add_comm]
    have hrootHeight : TiltedIsing.columnHeight (matchingSurface M) (1, 1) = 1 := by
      have hanchor := physicalHorizontalAnchor_root M hM.1 hM.2
      dsimp [physicalHorizontalAnchor] at hanchor
      have hfirst := congrArg Prod.fst hanchor
      change 1 - TiltedIsing.columnHeight (matchingSurface M) (1, 1) = 0 at hfirst
      omega
    simp [physicalSlopeGraphExtendedColumnHeight, hM.1,
      physicalPalmReferenceHeight, hbase, hrootHeight]
  have hreal : (physicalSlopeRootDropNat M i : ℝ) =
      ((physicalPalmReferenceHeight M (0, 0) -
        physicalPalmReferenceHeight M (physicalSlopeBaseStep i) : ℤ) : ℝ) := by
    exact_mod_cast hcast
  unfold physicalPalmSlopeIncrement
  rw [hheight, hreal]
  push_cast
  ring

/-- Under the graph condition, the incoming transport at the origin is the Palm-rooted height
drop, and is zero unless the origin is a horizontal-face anchor. -/
theorem physicalSlopeTransport_inflow_eq_rootDrop
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (matchingSurface M)) (i : Fin 2) :
    (∑' x : HexCoord, physicalSlopeTransport M i x (0, 0)) =
      if M.val (blackVertex 0) = 2 then
        (physicalSlopeRootDropNat M i : ℝ≥0∞) else 0 := by
  classical
  rw [physicalSlopeTransport_inflow_eq_encard M hgraph i]
  by_cases hroot : M.val (blackVertex 0) = 2
  · rw [if_pos hroot]
    have hlevelFinite : ({k : ℤ | IsSurfacePlaquette (matchingSurface M)
        (physicalSlopeCube (1, 1) k) (physicalSlopeNormal i)}).Finite := by
      rw [physicalSlopePlaquette_level_set M hgraph i (1, 1)]
      exact Set.finite_Ico _ _
    let e := physicalSlopeRootIncomingEquiv M hgraph hroot i
    letI : Fintype {k : ℤ // IsSurfacePlaquette (matchingSurface M)
        (physicalSlopeCube (1, 1) k) (physicalSlopeNormal i)} := hlevelFinite.fintype
    letI : Fintype {p : HexCoord // p ∈ physicalSlopeRootIncomingAnchors M i} :=
      Fintype.ofEquiv {k : ℤ // IsSurfacePlaquette (matchingSurface M)
        (physicalSlopeCube (1, 1) k) (physicalSlopeNormal i)} e.symm
    have hfinite : (physicalSlopeRootIncomingAnchors M i).Finite := Set.toFinite _
    have hencard : (physicalSlopeRootIncomingAnchors M i).encard =
        (physicalSlopeRootIncomingAnchors M i).ncard := by
      rw [hfinite.encard_eq_coe_toFinset_card,
        Set.ncard_eq_toFinset_card _ hfinite]
    rw [hencard]
    have hdrop := physicalSlopeRootIncoming_ncard_eq_referenceDrop M hgraph hroot i
    have hnonneg : 0 ≤ physicalPalmReferenceHeight M (0, 0) -
        physicalPalmReferenceHeight M (physicalSlopeBaseStep i) := by
      rw [← hdrop]
      exact Int.natCast_nonneg _
    have hnat : (physicalSlopeRootIncomingAnchors M i).ncard =
        physicalSlopeRootDropNat M i := by
      simpa [physicalSlopeRootDropNat, Int.toNat_of_nonneg hnonneg] using
        congrArg Int.toNat hdrop
    exact_mod_cast hnat
  · rw [if_neg hroot]
    have hempty : physicalSlopeRootIncomingAnchors M i = ∅ := by
      ext p
      constructor
      · intro hp
        have hdest := physicalSlopePlaquetteDestination_orientation M hgraph p
        rw [hp.2] at hdest
        exact False.elim (hroot hdest)
      · intro hp
        simp at hp
    simp [hempty]

/-! ### HELPER Statement — incoming plaquette count is the reference-height drop

Lean statement, verbatim:

```lean
theorem physicalSlopePlaquette_count_eq_referenceDrop
    (M : PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (matchingSurface M))
    (hroot : M.val (blackVertex 0) = 2) (i : Fin 2) :
    (Set.ncard {k : ℤ | IsSurfacePlaquette (matchingSurface M)
      (physicalSlopeCube (1, 1) k) (physicalSlopeNormal i)} : ℤ) =
      physicalPalmReferenceHeight M (0, 0) -
        physicalPalmReferenceHeight M (physicalSlopeBaseStep i)
```

- Proper graph configuration: `hgraph`.
- Common Palm root at the horizontal face: `hroot`.
- Direction: `i`.
- Number of plaquettes received by the rooted horizontal face equals its reference-height drop:
  the conclusion.

Source: the proof of Lemma 6.15 [`lem:physical-reconstruction`]. This is the count identity; the source node still
requires identifying the count with the incoming sum of the measurable covariant transport.
-/

private theorem measurable_lozengeLawShift (k : HexCoord) :
    Measurable (TiltedIsing.Impl.Transfer.liftShift k) := by
  have hpi : Measurable (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
      fun v : TiltedIsing.Impl.Lozenge.HexVertex =>
        M.val (TiltedIsing.Impl.Lozenge.translateHex (-(-k)) v)) :=
    measurable_pi_iff.mpr fun v =>
      (measurable_pi_apply (TiltedIsing.Impl.Lozenge.translateHex (-(-k)) v)).comp
        measurable_subtype_coe
  unfold TiltedIsing.Impl.Transfer.liftShift TiltedIsing.Impl.Dimers.translatePlaneMatching
  exact hpi.subtype_mk

private theorem lozengeLawShift_measurePreserving (L : StationaryErgodicLozengeLaw)
    (k : HexCoord) :
    MeasurePreserving (TiltedIsing.Impl.Transfer.liftShift k) L.measure L.measure := by
  refine ⟨measurable_lozengeLawShift k, ?_⟩
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply (measurable_lozengeLawShift k) hA]
  exact L.stationary_set k A hA

/-- Tonelli mass transport for the stationary diagonal matching law. The transport is indexed by
black-triangle anchors and is covariant under the source diagonal shift (the proof of Lemma 6.15 [`lem:physical-reconstruction`]). -/
theorem physical_reconstruction_lozengeLaw_massTransport
    (L : StationaryErgodicLozengeLaw)
    (m : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching → HexCoord → HexCoord → ℝ≥0∞)
    (hm : ∀ x y, Measurable (fun M => m M x y))
    (hcov : ∀ v M x y,
      m (TiltedIsing.Impl.Transfer.liftShift v M) x y = m M (x + v) (y + v)) :
    (∫⁻ M, ∑' y, m M 0 y ∂L.measure) =
      ∫⁻ M, ∑' x, m M x 0 ∂L.measure := by
  have hout := lintegral_tsum (μ := L.measure) (fun y => (hm 0 y).aemeasurable)
  have hin := lintegral_tsum (μ := L.measure) (fun x => (hm x 0).aemeasurable)
  rw [hout, hin]
  calc
    ∑' y : HexCoord, ∫⁻ M, m M 0 y ∂L.measure =
        ∑' y : HexCoord, ∫⁻ M, m (TiltedIsing.Impl.Transfer.liftShift y M) (-y) 0
          ∂L.measure := by
          apply tsum_congr
          intro y
          have hcovariance (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) :
            m (TiltedIsing.Impl.Transfer.liftShift y M) (-y) (0, 0) =
              m M (0, 0) y := by
            have h := hcov y M (-y) (0, 0)
            have hleft : -y + y = (0, 0) := by ext <;> simp
            have hright : (0, 0) + y = y := by ext <;> simp
            simpa only [hleft, hright] using h
          exact lintegral_congr_ae (Filter.Eventually.of_forall fun M =>
            (hcovariance M).symm)
    _ = ∑' y : HexCoord, ∫⁻ M, m M (-y) 0 ∂L.measure := by
          apply tsum_congr
          intro y
          exact (lozengeLawShift_measurePreserving L y).lintegral_comp (hm (-y) 0)
    _ = ∑' x : HexCoord, ∫⁻ M, m M x 0 ∂L.measure := by
          simpa only [Equiv.neg_apply] using
            (Equiv.tsum_eq (Equiv.neg HexCoord)
              (fun x : HexCoord => ∫⁻ M, m M x 0 ∂L.measure))

/-- The same Tonelli identity when covariance holds almost surely. This form accommodates the
proper graph-lift event supplied by `positive_density_proper_lift`. -/
theorem physical_reconstruction_lozengeLaw_massTransport_ae
    (L : StationaryErgodicLozengeLaw)
    (m : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching → HexCoord → HexCoord → ℝ≥0∞)
    (hm : ∀ x y, Measurable (fun M => m M x y))
    (hcov : ∀ v x y, ∀ᵐ M ∂L.measure,
      m (TiltedIsing.Impl.Transfer.liftShift v M) x y = m M (x + v) (y + v)) :
    (∫⁻ M, ∑' y, m M (0, 0) y ∂L.measure) =
      ∫⁻ M, ∑' x, m M x (0, 0) ∂L.measure := by
  have hout := lintegral_tsum (μ := L.measure) (fun y => (hm (0, 0) y).aemeasurable)
  have hin := lintegral_tsum (μ := L.measure) (fun x => (hm x (0, 0)).aemeasurable)
  rw [hout, hin]
  calc
    ∑' y : HexCoord, ∫⁻ M, m M (0, 0) y ∂L.measure =
        ∑' y : HexCoord, ∫⁻ M, m (TiltedIsing.Impl.Transfer.liftShift y M)
          (-y) (0, 0) ∂L.measure := by
          apply tsum_congr
          intro y
          have hcovariance : ∀ᵐ M ∂L.measure,
              m (TiltedIsing.Impl.Transfer.liftShift y M) (-y) (0, 0) =
                m M (0, 0) y := by
            filter_upwards [hcov y (-y) (0, 0)] with M h
            have hleft : -y + y = (0, 0) := by ext <;> simp
            have hright : (0, 0) + y = y := by ext <;> simp
            simpa only [hleft, hright] using h
          exact lintegral_congr_ae (hcovariance.mono fun M h => h.symm)
    _ = ∑' y : HexCoord, ∫⁻ M, m M (-y) (0, 0) ∂L.measure := by
          apply tsum_congr
          intro y
          exact (lozengeLawShift_measurePreserving L y).lintegral_comp (hm (-y) (0, 0))
    _ = ∑' x : HexCoord, ∫⁻ M, m M x (0, 0) ∂L.measure := by
          simpa only [Equiv.neg_apply] using
            (Equiv.tsum_eq (Equiv.neg HexCoord)
              (fun x : HexCoord => ∫⁻ M, m M x (0, 0) ∂L.measure))

/-- The concrete plaquette transport is covariant almost surely under the normalized diagonal
translation action. -/
theorem physicalSlopeTransport_covariant_ae
    (L : StationaryErgodicLozengeLaw) (hB : BoundedBirkhoffInput)
    (v : HexCoord) (i : Fin 2) (x y : HexCoord) :
    ∀ᵐ M ∂L.measure,
      physicalSlopeTransport (liftShift v M) i x y =
        physicalSlopeTransport M i (x + v) (y + v) := by
  filter_upwards [positive_density_proper_lift_fibers_height L hB] with M hproper
  have hgraph : IsGraphConfiguration (matchingSurface M) := hproper.2.2.1
  have hshift := physicalSlope_graph_liftShift M hgraph v
  have horient : (liftShift v M).val (blackVertex x) =
      M.val (blackVertex (x + v)) := by
    simp [liftShift, translatePlaneMatching, translateHex, blackVertex]
  have hdest := physicalSlopePlaquetteDestination_liftShift M hgraph v x
  have hdestEq : physicalSlopePlaquetteDestination M (x + v) - v = y ↔
      physicalSlopePlaquetteDestination M (x + v) = y + v := by
    exact sub_eq_iff_eq_add
  simp [physicalSlopeTransport, hgraph, hshift, horient, hdest, hdestEq]

private theorem physicalSlope_outflow_lintegral_eq_density
    (L : StationaryErgodicLozengeLaw) (hB : BoundedBirkhoffInput) (i : Fin 2) :
    (∫⁻ M, ∑' y : HexCoord, physicalSlopeTransport M i (0, 0) y ∂L.measure) =
      ENNReal.ofReal (lozengeOrientationDensity L (physicalSlopeNormal i)) := by
  letI : IsProbabilityMeasure L.measure := L.probability
  let source : Set TiltedIsing.Impl.Dimers.PlaneHoneycombMatching :=
    {M | M.val (blackVertex (0, 0)) = physicalSlopeNormal i}
  have hsource : MeasurableSet source := by
    exact (measurableSet_singleton _).preimage
      ((measurable_pi_apply (blackVertex (0, 0))).comp measurable_subtype_coe)
  have hrow : ∀ᵐ M ∂L.measure,
      (∑' y : HexCoord, physicalSlopeTransport M i (0, 0) y) =
        source.indicator (fun _ => (1 : ℝ≥0∞)) M := by
    filter_upwards [positive_density_proper_lift_fibers_height L hB] with M hproper
    exact (physicalSlopeTransport_outflow M hproper.2.2.1 i (0, 0)).trans (by
      by_cases h : M.val (blackVertex (0, 0)) = physicalSlopeNormal i <;>
        simp [source, h])
  rw [lintegral_congr_ae hrow, lintegral_indicator hsource]
  rw [setLIntegral_const]
  simp [lozengeOrientationDensity, Measure.real]
  rfl

private theorem physicalSlope_inflow_lintegral_eq_palmDrop
    (L : StationaryErgodicLozengeLaw) (hB : BoundedBirkhoffInput) (i : Fin 2) :
    (∫⁻ M, ∑' x : HexCoord, physicalSlopeTransport M i x (0, 0) ∂L.measure) =
      ∫⁻ M in physicalPalmSection,
        (physicalSlopeRootDropNat M i : ℝ≥0∞) ∂L.measure := by
  letI : IsProbabilityMeasure L.measure := L.probability
  let root : Set TiltedIsing.Impl.Dimers.PlaneHoneycombMatching :=
    {M | M.val (blackVertex 0) = 2}
  have hroot : MeasurableSet root := orientation_event_measurable (blackVertex 0) 2
  have hin : ∀ᵐ M ∂L.measure,
      (∑' x : HexCoord, physicalSlopeTransport M i x (0, 0)) =
        root.indicator (fun M => (physicalSlopeRootDropNat M i : ℝ≥0∞)) M := by
    filter_upwards [positive_density_proper_lift_fibers_height L hB] with M hproper
    exact (physicalSlopeTransport_inflow_eq_rootDrop M hproper.2.2.1 i).trans (by
      by_cases h : M.val (blackVertex 0) = 2
      · simp [root, Set.indicator, h]
      · simp [root, Set.indicator, h])
  rw [lintegral_congr_ae hin, lintegral_indicator hroot]
  have hpalm : {M | M ∈ physicalPalmSection} =ᵐ[L.measure] root :=
    physicalPalmSection_eq_rootEvent_ae L hB
  have hindicator : ∀ᵐ M ∂L.measure,
      root.indicator (fun M => (physicalSlopeRootDropNat M i : ℝ≥0∞)) M =
        physicalPalmSection.indicator
          (fun M => (physicalSlopeRootDropNat M i : ℝ≥0∞)) M := by
    filter_upwards [hpalm] with M hM
    simp [Set.indicator, hM]
  calc
    (∫⁻ M in root, (physicalSlopeRootDropNat M i : ℝ≥0∞) ∂L.measure) =
        ∫⁻ M, root.indicator
          (fun M => (physicalSlopeRootDropNat M i : ℝ≥0∞)) M ∂L.measure :=
      (lintegral_indicator hroot _).symm
    _ = ∫⁻ M, physicalPalmSection.indicator
          (fun M => (physicalSlopeRootDropNat M i : ℝ≥0∞)) M ∂L.measure :=
      lintegral_congr_ae hindicator
    _ = ∫⁻ M in physicalPalmSection,
          (physicalSlopeRootDropNat M i : ℝ≥0∞) ∂L.measure :=
      lintegral_indicator physicalPalmSection_measurable _

/-- Tonelli's source-specific transport identity: the Palm integral of the reference-height drop
equals the density of the incoming plaquettes. -/
private theorem physicalSlopePalmDrop_lintegral_eq_density
    (L : StationaryErgodicLozengeLaw) (hB : BoundedBirkhoffInput) (i : Fin 2) :
    (∫⁻ M in physicalPalmSection,
      (physicalSlopeRootDropNat M i : ℝ≥0∞) ∂L.measure) =
        ENNReal.ofReal (lozengeOrientationDensity L (physicalSlopeNormal i)) := by
  have hmtp := physical_reconstruction_lozengeLaw_massTransport_ae L
    (fun M x y => physicalSlopeTransport M i x y)
    (fun x y => physicalSlopeTransport_measurable i x y)
    (fun v x y => physicalSlopeTransport_covariant_ae L hB v i x y)
  calc
    (∫⁻ M in physicalPalmSection,
      (physicalSlopeRootDropNat M i : ℝ≥0∞) ∂L.measure) =
        ∫⁻ M, ∑' x : HexCoord, physicalSlopeTransport M i x (0, 0) ∂L.measure :=
      (physicalSlope_inflow_lintegral_eq_palmDrop L hB i).symm
    _ = ∫⁻ M, ∑' y : HexCoord, physicalSlopeTransport M i (0, 0) y ∂L.measure :=
      hmtp.symm
    _ = ENNReal.ofReal (lozengeOrientationDensity L (physicalSlopeNormal i)) :=
      physicalSlope_outflow_lintegral_eq_density L hB i

/-- The physical Palm drop has finite first moment. -/
theorem physicalSlopePalmDrop_lintegral_lt_top
    (L : StationaryErgodicLozengeLaw) (hB : BoundedBirkhoffInput) (i : Fin 2) :
    (∫⁻ M in physicalPalmSection,
      (physicalSlopeRootDropNat M i : ℝ≥0∞) ∂L.measure) < ⊤ := by
  rw [physicalSlopePalmDrop_lintegral_eq_density L hB i]
  exact ENNReal.ofReal_lt_top

/-- Conditional Palm mean of the nonnegative height drop, expressed as the normalized integral
over the physical root section. -/
noncomputable def physicalPalmExpectedSlopeDrop
    (L : StationaryErgodicLozengeLaw) (i : Fin 2) : ℝ :=
  ((∫⁻ M in physicalPalmSection,
      (physicalSlopeRootDropNat M i : ℝ≥0∞) ∂L.measure).toReal) /
    L.measure.real physicalPalmSection

/-- Mean reference slope in the `i`th physical direction. -/
noncomputable def physicalPalmExpectedSlope
    (L : StationaryErgodicLozengeLaw) (i : Fin 2) : ℝ :=
  (∫ M in physicalPalmSection, physicalPalmSlopeIncrement M i ∂L.measure) /
    L.measure.real physicalPalmSection

private theorem physicalPalmSlopeIncrement_integrable
    (L : StationaryErgodicLozengeLaw) (hB : BoundedBirkhoffInput) (i : Fin 2) :
    Integrable (fun M => physicalPalmSlopeIncrement M i)
      (L.measure.restrict physicalPalmSection) := by
  let μ := L.measure.restrict physicalPalmSection
  have hfinite :
      (∫⁻ M in physicalPalmSection,
        (physicalSlopeRootDropNat M i : ℝ≥0∞) ∂L.measure) < ⊤ :=
    physicalSlopePalmDrop_lintegral_lt_top L hB i
  have heq : ∀ᵐ M ∂μ,
      physicalPalmSlopeIncrement M i = -(physicalSlopeRootDropNat M i : ℝ) := by
    apply (ae_restrict_iff' physicalPalmSection_measurable).2
    exact Filter.Eventually.of_forall fun M hM =>
      physicalPalmSlopeIncrement_eq_negRootDrop M hM i
  have hnorm :
      (∫⁻ M, ‖physicalPalmSlopeIncrement M i‖ₑ ∂μ) =
        ∫⁻ M in physicalPalmSection,
          (physicalSlopeRootDropNat M i : ℝ≥0∞) ∂L.measure := by
    apply lintegral_congr_ae
    filter_upwards [heq] with M hM
    rw [hM]
    simp
  refine ⟨(physicalPalmSlopeIncrement_measurable i).aestronglyMeasurable.restrict, ?_⟩
  apply (hasFiniteIntegral_iff_enorm).2
  rw [hnorm]
  exact hfinite

private theorem physicalPalmSlopeIncrement_integral_eq_negDrop
    (L : StationaryErgodicLozengeLaw) (hB : BoundedBirkhoffInput) (i : Fin 2) :
    (∫ M in physicalPalmSection, physicalPalmSlopeIncrement M i ∂L.measure) =
      -((∫⁻ M in physicalPalmSection,
        (physicalSlopeRootDropNat M i : ℝ≥0∞) ∂L.measure).toReal) := by
  let μ := L.measure.restrict physicalPalmSection
  have hincInt := physicalPalmSlopeIncrement_integrable L hB i
  have heq : ∀ᵐ M ∂μ,
      physicalPalmSlopeIncrement M i = -(physicalSlopeRootDropNat M i : ℝ) := by
    apply (ae_restrict_iff' physicalPalmSection_measurable).2
    exact Filter.Eventually.of_forall fun M hM =>
      physicalPalmSlopeIncrement_eq_negRootDrop M hM i
  have hdropInt : Integrable (fun M => (physicalSlopeRootDropNat M i : ℝ)) μ := by
    exact hincInt.neg.congr (heq.mono fun M hM => by simp [hM])
  have hdropNonneg : 0 ≤ᵐ[μ] fun M => (physicalSlopeRootDropNat M i : ℝ) :=
    Filter.Eventually.of_forall fun M => Nat.cast_nonneg _
  have hdropIntegral := integral_eq_lintegral_of_nonneg_ae
    hdropNonneg hdropInt.aestronglyMeasurable
  have hlintegral :
      (∫⁻ M, ENNReal.ofReal (physicalSlopeRootDropNat M i : ℝ) ∂μ) =
        ∫⁻ M in physicalPalmSection,
          (physicalSlopeRootDropNat M i : ℝ≥0∞) ∂L.measure := by
    apply lintegral_congr_ae
    filter_upwards with M
    simp
  calc
    (∫ M in physicalPalmSection, physicalPalmSlopeIncrement M i ∂L.measure) =
        ∫ M, physicalPalmSlopeIncrement M i ∂μ := rfl
    _ = ∫ M, -(physicalSlopeRootDropNat M i : ℝ) ∂μ :=
      integral_congr_ae heq
    _ = -∫ M, (physicalSlopeRootDropNat M i : ℝ) ∂μ :=
      integral_neg (fun M => (physicalSlopeRootDropNat M i : ℝ))
    _ = -((∫⁻ M, ENNReal.ofReal
          (physicalSlopeRootDropNat M i : ℝ) ∂μ).toReal) := by rw [hdropIntegral]
    _ = -((∫⁻ M in physicalPalmSection,
          (physicalSlopeRootDropNat M i : ℝ≥0∞) ∂L.measure).toReal) := by
        rw [hlintegral]

/-- The common Palm conditioning has the source's density-ratio normalization. -/
theorem physicalPalmExpectedSlope_eq_density_ratio
    (L : StationaryErgodicLozengeLaw) (hB : BoundedBirkhoffInput) (i : Fin 2) :
    physicalPalmExpectedSlope L i =
      -(lozengeOrientationDensity L (physicalSlopeNormal i) /
        lozengeOrientationDensity L 2) := by
  rw [physicalPalmExpectedSlope,
    physicalPalmSlopeIncrement_integral_eq_negDrop L hB i,
    physicalSlopePalmDrop_lintegral_eq_density L hB i,
    physicalPalmSection_measure_eq_orientationDensity L hB]
  have hρ : 0 ≤ lozengeOrientationDensity L (physicalSlopeNormal i) :=
    (L.density_positive (physicalSlopeNormal i)).le
  rw [ENNReal.toReal_ofReal hρ]
  ring

/-- The source node `lem:physical-reconstruction#transport-slopes`,
the proof of Lemma 6.15 [`lem:physical-reconstruction`]. Its conditional expectation is the normalized integral on
the common physical Palm section. The increment is integrable there, and its expectation is the
negative of the plaquette-count drop. -/
theorem physical_reconstruction_transport_slopes
    (L : StationaryErgodicLozengeLaw) (hB : BoundedBirkhoffInput) (i : Fin 2) :
    Integrable (fun M => physicalPalmSlopeIncrement M i)
      (L.measure.restrict physicalPalmSection) ∧
      physicalPalmExpectedSlope L i =
        -(lozengeOrientationDensity L (physicalSlopeNormal i) /
          lozengeOrientationDensity L 2) := by
  exact ⟨physicalPalmSlopeIncrement_integrable L hB i,
    physicalPalmExpectedSlope_eq_density_ratio L hB i⟩

/-! ### HELPER Statement — plaquette levels are the height interval

Lean statement, verbatim:

```lean
theorem physicalSlopePlaquette_iff_heightInterval
    (M : PlaneHoneycombMatching) (hgraph : IsGraphConfiguration (matchingSurface M))
    (i : Fin 2) (z : HexCoord) (k : ℤ) :
    IsSurfacePlaquette (matchingSurface M) (physicalSlopeCube z k) (physicalSlopeNormal i) ↔
      TiltedIsing.columnHeight (matchingSurface M) (z + physicalSlopeBaseStep i) ≤ k ∧
        k < TiltedIsing.columnHeight (matchingSurface M) z
```

- Graph configuration: `hgraph`.
- Horizontal orientation and base point: `i` and `z`.
- The plaquette at vertical level `k`: the left side.
- Its exact interval of levels: the right side.

Source: the proof of Lemma 6.15 [`lem:physical-reconstruction`]. -/

/-! ### Statement — `lem:physical-reconstruction#transport-slopes`

Lean statement, verbatim:

```lean
theorem physical_reconstruction_transport_slopes
    (L : StationaryErgodicLozengeLaw) (hB : BoundedBirkhoffInput) (i : Fin 2) :
    Integrable (fun M => physicalPalmSlopeIncrement M i)
      (L.measure.restrict physicalPalmSection) ∧
      physicalPalmExpectedSlope L i =
        -(lozengeOrientationDensity L (physicalSlopeNormal i) /
          lozengeOrientationDensity L 2)
```

- Stationary ergodic diagonal law and its orientation densities: `L`.
- The bounded Birkhoff input, used through `positive_density_proper_lift`: `hB` (the theorem is
  conditional on the bounded Birkhoff input).
- Source quantifier for horizontal directions `i = 1,2`: `i : Fin 2`, with
  `physicalSlopeNormal i` the corresponding normal-xᵢ orientation.
- Common physical Palm conditioning `Q(· | A₃(o))`: the normalized integral in
  `physicalPalmExpectedSlope`, using `physicalPalmSection`; its mass is proved to be `ρ₃`.
- Integrability of the reference increment: the first conjunct, `Integrable` on the restricted
  Palm measure. `physicalPalmSlopeIncrement` agrees there with `φ(eᵢ)-φ(0)`.
- Source mean-slope conclusion `E∇ᵢφ = -ρᵢ/ρ₃`: the second conjunct; `physicalPalmExpectedSlope`
  is the normalized Bochner integral of the reference increment.

Source: the proof of Lemma 6.15 [`lem:physical-reconstruction`]. -/

end TiltedIsing.Impl.Transfer

end
