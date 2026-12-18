-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.CanonicalExtension
public import TiltedIsing.Impl.Lozenge.SurfaceToPeriodicMatching
public import TiltedIsing.Impl.Lozenge.TorusFlux
public import TiltedIsing.Impl.Lozenge.TorusSectorIndex
public import TiltedIsing.Impl.Transfer.RootingClasses
public import TiltedIsing.Impl.Transfer.RootingVolume
public import TiltedIsing.Impl.Transfer.PhysicalClassIdentification
public import TiltedIsing.Impl.Tetris.SortingPeriodic

import TiltedIsing.Impl.Tetris.Sorting

/-!
# The charged lift of a physical diagonal torus tiling

This module connects the diagonal honeycomb quotient to the volume charge in
the proof of Proposition 6.10 [`prop:history-rooting`], §6.2.3 [`sec:hmsos-rooting`].  A torus matching supplies its
stepped surface through `TorusSurface`; the flux/count identities make its vertical height an
element of the physical HMSOS class.  The diagonal translation charge then selects one lift in
the half-open volume interval.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris

/-- The physical height of the stepped-surface lift of a diagonal torus tiling
(§6.2.3 [`sec:hmsos-rooting`]; `TorusSurface.matchingSurface`). -/
noncomputable def diagonalTilingHeight (n Θ₁ Θ₂ : ℕ+)
    (M : TorusTiling n Θ₁ Θ₂) : ℤ × ℤ → ℤ :=
  TiltedIsing.columnHeight
    (matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ M))

private theorem matchingSurface_antitoneIn {n Θ₁ Θ₂ : ℕ+} (M : PeriodicHoneycombMatching
    (diagonalLattice n Θ₁ Θ₂)) (i : Fin 3) :
    AntitoneIn i (matchingSurface M) := by
  intro c
  have hmono := matchingSurface_monotone M
  by_cases htop : matchingSurface M (stepCube c i) = true
  · have hdown := hmono (stepCube c i) i (by simpa using htop)
    have hcoord : stepCube c i - TiltedIsing.unitVec i = c := by
      rcases c with ⟨x, y, z⟩
      fin_cases i <;>
        simp [stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec,
          Prod.mk_sub_mk]
    rw [hcoord] at hdown
    have hbase : matchingSurface M c = true := hdown
    simp [htop, hbase]
  · by_cases hbase : matchingSurface M c = true
    · simp [htop, hbase]
    · simp [htop, hbase]

private theorem graph_of_monotoneSurface (σ : ℤ × ℤ × ℤ → Bool)
    (hends : HasFiberEnds 2 σ) (hanti : AntitoneIn 2 σ) :
    IsGraphConfiguration σ := by
  intro x z
  let ω := fiber 2 σ (x.1, x.2, 0)
  have hω : HasEnds ω := hends (x.1, x.2, 0)
  have hantiω : Antitone ω := antitone_int_of_succ_le (f := ω) (by
    intro k
    have hk := hanti (x.1, x.2, k)
    simpa [ω, AntitoneIn, stepCube, setCubeCoord, cubeCoord, fiber] using hk)
  have heq := sorted_unique ω hω ω hω hantiω rfl
  have heval := congrFun heq z
  have hcol : charge ω = TiltedIsing.columnHeight σ x := by
    simpa [ω] using charge_column_eq_columnHeight σ x
  simpa [ω, fiber, setCubeCoord, sorted, hcol] using heval

private theorem diagonalTiling_surface_periodic (n Θ₁ Θ₂ : ℕ+)
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (p : HexCoord) (c : ℤ × ℤ × ℤ) :
    matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ M)
        (c + physicalPeriods n Θ₁ Θ₂ p) =
      matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ M) c := by
  let P := physicalMatchingEquiv n Θ₁ Θ₂ M
  let t : diagonalLattice n Θ₁ Θ₂ :=
    ⟨diagonalPeriods n Θ₁ Θ₂ p, ⟨p, rfl⟩⟩
  have hperiod : matchingPeriodHom P t = physicalPeriods n Θ₁ Θ₂ p := hM p
  rw [← hperiod]
  exact matchingSurface_periodic P t c

private theorem height_eq_of_shifted_cuts {a b d : ℤ}
    (h : ∀ z : ℤ, (z - d < a) ↔ (z < b)) : a = b - d := by
  have h₀ := h b
  have h₁ := h (b - 1)
  have hle : a ≤ b - d := by omega
  have hge : b - d ≤ a := by omega
  omega

private theorem decide_iff_of_eq {p q : Prop} [Decidable p] [Decidable q]
    (h : decide p = decide q) : p ↔ q := by
  constructor
  · intro hp
    apply of_decide_eq_true
    rw [← h]
    exact decide_eq_true hp
  · intro hq
    apply of_decide_eq_true
    rw [h]
    exact decide_eq_true hq

private theorem tetris_eq_self_of_antitone (i : Fin 3) (σ : Cube → Bool)
    (hends : HasFiberEnds i σ) (hmono : AntitoneIn i σ) : tetris i σ = σ := by
  funext c
  let ω := fiber i σ c
  have hw : HasEnds ω := hends c
  have hstep (z : ℤ) : stepCube (setCubeCoord c i z) i =
      setCubeCoord c i (z + 1) := by
    fin_cases i <;> rfl
  have hanti : Antitone ω := antitone_int_of_succ_le (f := ω) (by
    intro z
    have h := hmono (setCubeCoord c i z)
    change σ (stepCube (setCubeCoord c i z) i) ≤
      σ (setCubeCoord c i z) at h
    rw [hstep z] at h
    simpa [ω, fiber] using h)
  have hsorted := sorted_unique ω hw ω hw hanti rfl
  have hval := congrFun hsorted.symm (cubeCoord c i)
  have hc : setCubeCoord c i (cubeCoord c i) = c := by
    fin_cases i <;> rfl
  change sorted (fiber i σ c) (cubeCoord c i) = σ c
  simpa [ω, fiber, hc] using hval

private theorem gammaMatching_period_height (n Θ₁ Θ₂ : ℕ+)
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (p : HexCoord) :
    matchingHeight (physicalMatchingEquiv n Θ₁ Θ₂ M)
        (diagonalPeriods n Θ₁ Θ₂ p) =
      -(p.1 * (Θ₁ : ℕ) + p.2 * (Θ₂ : ℕ)) := by
  have h := congrArg (fun v : ℤ × ℤ × ℤ => v.2.2) (hM p)
  change matchingHeight (physicalMatchingEquiv n Θ₁ Θ₂ M)
      (diagonalPeriods n Θ₁ Θ₂ p) =
        -(p.1 * (Θ₁ : ℕ)) - p.2 * (Θ₂ : ℕ) at h
  calc
    matchingHeight (physicalMatchingEquiv n Θ₁ Θ₂ M)
        (diagonalPeriods n Θ₁ Θ₂ p) =
        -(p.1 * (Θ₁ : ℕ)) - p.2 * (Θ₂ : ℕ) := h
    _ = -(p.1 * (Θ₁ : ℕ) + p.2 * (Θ₂ : ℕ)) := by ring

private theorem gammaMatching_eastFlux (n Θ₁ Θ₂ : ℕ+)
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂) :
    matchingEastFlux n Θ₁ Θ₂ (physicalMatchingEquiv n Θ₁ Θ₂ M) =
      -((n : ℕ) : ℤ) * ((Θ₁ : ℕ) : ℤ) := by
  change (((n : ℕ) + (Θ₂ : ℕ) : ℕ) : ℤ) *
      matchingHeight (physicalMatchingEquiv n Θ₁ Θ₂ M)
        (diagonalPeriods n Θ₁ Θ₂ (1, 0)) -
    ((Θ₁ : ℕ) : ℤ) * matchingHeight (physicalMatchingEquiv n Θ₁ Θ₂ M)
        (diagonalPeriods n Θ₁ Θ₂ (0, 1)) = _
  rw [gammaMatching_period_height n Θ₁ Θ₂ M hM (1, 0),
    gammaMatching_period_height n Θ₁ Θ₂ M hM (0, 1)]
  push_cast
  ring

private theorem gammaMatching_northFlux (n Θ₁ Θ₂ : ℕ+)
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂) :
    matchingNorthFlux n Θ₁ Θ₂ (physicalMatchingEquiv n Θ₁ Θ₂ M) =
      -((n : ℕ) : ℤ) * ((Θ₂ : ℕ) : ℤ) := by
  change (((n : ℕ) + (Θ₁ : ℕ) : ℕ) : ℤ) *
      matchingHeight (physicalMatchingEquiv n Θ₁ Θ₂ M)
        (diagonalPeriods n Θ₁ Θ₂ (0, 1)) -
    ((Θ₂ : ℕ) : ℤ) * matchingHeight (physicalMatchingEquiv n Θ₁ Θ₂ M)
        (diagonalPeriods n Θ₁ Θ₂ (1, 0)) = _
  rw [gammaMatching_period_height n Θ₁ Θ₂ M hM (0, 1),
    gammaMatching_period_height n Θ₁ Θ₂ M hM (1, 0)]
  push_cast
  ring

private theorem gammaMatching_count_two (n Θ₁ Θ₂ : ℕ+)
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂) :
    (lozengeCount n Θ₁ Θ₂ M 2 : ℤ) = ((n : ℕ) : ℤ) ^ 2 := by
  let P := physicalMatchingEquiv n Θ₁ Θ₂ M
  have hP : P = M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂) := rfl
  calc
    (lozengeCount n Θ₁ Θ₂ M 2 : ℤ) =
        (torusArea n Θ₁ Θ₂ : ℤ) +
          matchingEastFlux n Θ₁ Θ₂
            (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) +
          matchingNorthFlux n Θ₁ Θ₂
            (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) :=
      lozengeCount_two_eq_flux n Θ₁ Θ₂ M
    _ = ((n : ℕ) : ℤ) ^ 2 := by
      rw [← hP, gammaMatching_eastFlux n Θ₁ Θ₂ M hM,
        gammaMatching_northFlux n Θ₁ Θ₂ M hM]
      simp only [torusArea]
      push_cast
      ring

private theorem gammaMatching_count_two_pos (n Θ₁ Θ₂ : ℕ+)
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂) :
    0 < lozengeCount n Θ₁ Θ₂ M 2 := by
  have hn : (0 : ℤ) < (n : ℕ) := by exact_mod_cast n.pos
  have hpos : (0 : ℤ) < ((n : ℕ) : ℤ) ^ 2 := sq_pos_of_pos hn
  exact_mod_cast ((gammaMatching_count_two n Θ₁ Θ₂ M hM).symm ▸ hpos)

private theorem matchingSurface_isGraph (n Θ₁ Θ₂ : ℕ+)
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂) :
    IsGraphConfiguration (matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ M)) := by
  let P := physicalMatchingEquiv n Θ₁ Θ₂ M
  have hends := matchingSurface_hasFiberEnds_of_count_pos n Θ₁ Θ₂ M 2
    (gammaMatching_count_two_pos n Θ₁ Θ₂ M hM)
  exact graph_of_monotoneSurface (matchingSurface P) hends
    (matchingSurface_antitoneIn P 2)

private theorem matchingSurface_hasFiberEnds_zero (n Θ₁ Θ₂ : ℕ+)
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂) :
    HasFiberEnds 0 (matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ M)) := by
  let P := physicalMatchingEquiv n Θ₁ Θ₂ M
  have hP : P = M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂) := rfl
  have hcountInt : (lozengeCount n Θ₁ Θ₂ M 0 : ℤ) =
      ((n : ℕ) : ℤ) * ((Θ₁ : ℕ) : ℤ) := by
    rw [lozengeCount_eq_neg_eastFlux, ← hP,
      gammaMatching_eastFlux n Θ₁ Θ₂ M hM]
    ring
  have hpos : (0 : ℤ) < ((n : ℕ) : ℤ) * ((Θ₁ : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_pos n.pos Θ₁.pos)
  have hcount : 0 < lozengeCount n Θ₁ Θ₂ M 0 := by
    exact_mod_cast (hcountInt.symm ▸ hpos)
  exact matchingSurface_hasFiberEnds_of_count_pos n Θ₁ Θ₂ M 0 hcount

/-- The quotient matching's canonical stepped-surface height has the physical periods and
second-coordinate monotonicity. This is the bridge from `TorusSurface` to the height carrier in
the proof of Proposition 6.10 [`prop:history-rooting`] (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem diagonalTilingHeight_mem (n Θ₁ Θ₂ : ℕ+)
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂) :
    diagonalTilingHeight n Θ₁ Θ₂ M ∈ physicalHmsosHeights n Θ₁ Θ₂ := by
  let P := physicalMatchingEquiv n Θ₁ Θ₂ M
  let σ := matchingSurface P
  have hperiod (p : HexCoord) :
      matchingPeriodHom P ⟨diagonalPeriods n Θ₁ Θ₂ p, ⟨p, rfl⟩⟩ =
        physicalPeriods n Θ₁ Θ₂ p := hM p
  have heast : matchingHeight P (diagonalPeriods n Θ₁ Θ₂ (1, 0)) =
      -((Θ₁ : ℕ) : ℤ) := by
    have h := congrArg (fun v : ℤ × ℤ × ℤ => v.2.2) (hperiod (1, 0))
    change matchingHeight P (diagonalPeriods n Θ₁ Θ₂ (1, 0)) = _ at h
    simpa [physicalPeriods] using h
  have hnorth : matchingHeight P (diagonalPeriods n Θ₁ Θ₂ (0, 1)) =
      -((Θ₂ : ℕ) : ℤ) := by
    have h := congrArg (fun v : ℤ × ℤ × ℤ => v.2.2) (hperiod (0, 1))
    change matchingHeight P (diagonalPeriods n Θ₁ Θ₂ (0, 1)) = _ at h
    simpa [physicalPeriods] using h
  have heastFlux : matchingEastFlux n Θ₁ Θ₂ P =
      -((n : ℕ) : ℤ) * ((Θ₁ : ℕ) : ℤ) := by
    change (((n : ℕ) + (Θ₂ : ℕ) : ℕ) : ℤ) *
        matchingHeight P (diagonalPeriods n Θ₁ Θ₂ (1, 0)) -
      ((Θ₁ : ℕ) : ℤ) *
        matchingHeight P (diagonalPeriods n Θ₁ Θ₂ (0, 1)) = _
    rw [heast, hnorth]
    push_cast
    ring
  have hnorthFlux : matchingNorthFlux n Θ₁ Θ₂ P =
      -((n : ℕ) : ℤ) * ((Θ₂ : ℕ) : ℤ) := by
    change (((n : ℕ) + (Θ₁ : ℕ) : ℕ) : ℤ) *
        matchingHeight P (diagonalPeriods n Θ₁ Θ₂ (0, 1)) -
      ((Θ₂ : ℕ) : ℤ) *
        matchingHeight P (diagonalPeriods n Θ₁ Θ₂ (1, 0)) = _
    rw [heast, hnorth]
    push_cast
    ring
  have hP : P = M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂) := rfl
  have hcountInt : (lozengeCount n Θ₁ Θ₂ M 2 : ℤ) =
      ((n : ℕ) : ℤ) ^ 2 := by
    calc
      (lozengeCount n Θ₁ Θ₂ M 2 : ℤ) =
          (torusArea n Θ₁ Θ₂ : ℤ) +
            matchingEastFlux n Θ₁ Θ₂
              (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) +
            matchingNorthFlux n Θ₁ Θ₂
              (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) :=
        lozengeCount_two_eq_flux n Θ₁ Θ₂ M
      _ = ((n : ℕ) : ℤ) ^ 2 := by
        rw [← hP, heastFlux, hnorthFlux]
        simp only [torusArea]
        push_cast
        ring
  have hcount : 0 < lozengeCount n Θ₁ Θ₂ M 2 := by
    have hn : (0 : ℤ) < (n : ℕ) := by exact_mod_cast n.pos
    have hpos : (0 : ℤ) < ((n : ℕ) : ℤ) ^ 2 := sq_pos_of_pos hn
    exact_mod_cast (hcountInt ▸ hpos)
  have hends : HasFiberEnds 2 σ := by
    have hends0 := matchingSurface_hasFiberEnds_of_count_pos n Θ₁ Θ₂ M 2 hcount
    change HasFiberEnds 2
      (matchingSurface (M.lift_of_injective
        (quotientNeighbor_injective_positive n Θ₁ Θ₂))) at hends0
    change HasFiberEnds 2 σ
    exact hends0
  have hgraph : IsGraphConfiguration σ :=
    graph_of_monotoneSurface σ hends (by simpa [σ, P] using matchingSurface_antitoneIn P 2)
  have hmono : ∀ x₁ x₂,
      TiltedIsing.columnHeight σ (x₁, x₂ + 1) ≤ TiltedIsing.columnHeight σ (x₁, x₂) :=
    columnHeight_antitone_x2 σ hends (by
      simpa [AntitoneIn, stepCube, setCubeCoord, cubeCoord] using
        matchingSurface_antitoneIn P 1)
  have hshift₁ (x : ℤ × ℤ) :
      TiltedIsing.columnHeight σ (x.1 + (n : ℕ), x.2) =
        TiltedIsing.columnHeight σ x - (Θ₁ : ℕ) := by
    apply height_eq_of_shifted_cuts
    intro z
    have hp0 := diagonalTiling_surface_periodic n Θ₁ Θ₂ M hM (1, 0)
      (x.1, x.2, z)
    have hp : σ (x.1 + (n : ℕ), x.2, z - (Θ₁ : ℕ)) =
        σ (x.1, x.2, z) := by
      simpa [σ, P, physicalPeriods, sub_eq_add_neg] using hp0
    have hleft := hgraph (x.1 + (n : ℕ), x.2) (z - (Θ₁ : ℕ))
    have hright := hgraph x z
    have hbool : decide (z - (Θ₁ : ℕ) < TiltedIsing.columnHeight σ (x.1 + (n : ℕ), x.2)) =
        decide (z < TiltedIsing.columnHeight σ x) := by
      calc
        _ = σ (x.1 + (n : ℕ), x.2, z - (Θ₁ : ℕ)) := hleft.symm
        _ = σ (x.1, x.2, z) := hp
        _ = _ := hright
    exact decide_iff_of_eq hbool
  have hshift₂ (x : ℤ × ℤ) :
      TiltedIsing.columnHeight σ (x.1, x.2 + (n : ℕ)) =
        TiltedIsing.columnHeight σ x - (Θ₂ : ℕ) := by
    apply height_eq_of_shifted_cuts
    intro z
    have hp0 := diagonalTiling_surface_periodic n Θ₁ Θ₂ M hM (0, 1)
      (x.1, x.2, z)
    have hp : σ (x.1, x.2 + (n : ℕ), z - (Θ₂ : ℕ)) =
        σ (x.1, x.2, z) := by
      simpa [σ, P, physicalPeriods, sub_eq_add_neg] using hp0
    have hleft := hgraph (x.1, x.2 + (n : ℕ)) (z - (Θ₂ : ℕ))
    have hright := hgraph x z
    have hbool : decide (z - (Θ₂ : ℕ) < TiltedIsing.columnHeight σ (x.1, x.2 + (n : ℕ))) =
        decide (z < TiltedIsing.columnHeight σ x) := by
      calc
        _ = σ (x.1, x.2 + (n : ℕ), z - (Θ₂ : ℕ)) := hleft.symm
        _ = σ (x.1, x.2, z) := hp
        _ = _ := hright
    exact decide_iff_of_eq hbool
  intro x
  refine ⟨?_, ?_, hmono x.1 x.2⟩
  · simpa [diagonalTilingHeight] using hshift₁ x
  · simpa [diagonalTilingHeight] using hshift₂ x

/-- The torus matching surface is the first-sorting image of its canonical physical height
(§6.2.3 [`sec:hmsos-rooting`]). This is the direct bridge from the diagonal
quotient carrier to the rooting map `T_1`. -/
theorem diagonalTilingHeight_rootingT1 (n Θ₁ Θ₂ : ℕ+)
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂) :
    rootingT1Config (diagonalTilingHeight n Θ₁ Θ₂ M) =
      matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ M) := by
  let P := physicalMatchingEquiv n Θ₁ Θ₂ M
  let σ := matchingSurface P
  have hgraph : IsGraphConfiguration σ := by
    simpa [σ, P] using matchingSurface_isGraph n Θ₁ Θ₂ M hM
  have hocc : occupiedCubeConfiguration (diagonalTilingHeight n Θ₁ Θ₂ M) = σ := by
    funext c
    rcases c with ⟨x, y, z⟩
    change decide (z < diagonalTilingHeight n Θ₁ Θ₂ M (x, y)) = σ (x, y, z)
    rw [diagonalTilingHeight]
    exact (hgraph (x, y) z).symm
  have hends := matchingSurface_hasFiberEnds_zero n Θ₁ Θ₂ M hM
  have hanti := matchingSurface_antitoneIn P 0
  have hfix : tetris 0 σ = σ := tetris_eq_self_of_antitone 0 σ hends hanti
  rw [rootingT1Config, hocc, hfix]

/-- A diagonal translate changes the physical volume by exactly `N₀` per unit
(§6.2.3 [`sec:hmsos-rooting`]). -/
theorem physicalHmsosVolume_diagonalTranslate (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂) (k : ℤ) :
    physicalHmsosVolume n (physicalHmsosTranslate (k, k, k) H) =
      physicalHmsosVolume n H +
        (((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ) : ℤ) * k := by
  have hclass : H ∈ physicalHmsosRootingClass n Θ₁ Θ₂ := by
    rw [physicalHmsosRootingClass_eq_periods]
    exact hH
  have h := physicalHmsosVolume_translate n Θ₁ Θ₂ H hclass (k, k, k)
  have hcharge :
      physicalHmsosVolume n (physicalHmsosTranslate (k, k, k) H) -
        physicalHmsosVolume n H =
        ((n : ℕ) : ℤ) * ((Θ₁ : ℕ) : ℤ) * k +
          ((n : ℕ) : ℤ) * ((Θ₂ : ℕ) : ℤ) * k +
          ((n : ℕ) : ℤ) ^ 2 * k := by
    simpa [physicalHmsosDiagonal] using h
  have hrewrite :
      ((n : ℕ) : ℤ) * ((Θ₁ : ℕ) : ℤ) * k +
        ((n : ℕ) : ℤ) * ((Θ₂ : ℕ) : ℤ) * k +
        ((n : ℕ) : ℤ) ^ 2 * k =
        (((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ) : ℤ) * k := by
    push_cast
    ring
  calc
    physicalHmsosVolume n (physicalHmsosTranslate (k, k, k) H) =
        physicalHmsosVolume n H +
          (physicalHmsosVolume n (physicalHmsosTranslate (k, k, k) H) -
            physicalHmsosVolume n H) := by omega
    _ = physicalHmsosVolume n H +
          (((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ) : ℤ) * k := by
      rw [hcharge, hrewrite]

private theorem torusArea_pos_int (n Θ₁ Θ₂ : ℕ+) :
    0 < (((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ) : ℤ) := by
  have hn : 0 < (n : ℕ) := n.pos
  have hs : 0 < (n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ) := by omega
  exact_mod_cast Nat.mul_pos hn hs

/-- Every diagonal translation orbit of a physical HMSOS height has exactly one representative
with volume in `[0,N₀)` (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem diagonalOrbit_unique_volume_representative (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂) :
    ∃! k : ℤ,
      0 ≤ physicalHmsosVolume n (physicalHmsosTranslate (k, k, k) H) ∧
      physicalHmsosVolume n (physicalHmsosTranslate (k, k, k) H) <
        (((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ) : ℤ) := by
  let N : ℤ :=
    (((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ) : ℤ)
  let V := physicalHmsosVolume n H
  let k := -(V / N)
  have hN : 0 < N := by dsimp [N]; exact torusArea_pos_int n Θ₁ Θ₂
  have hrem : 0 ≤ V % N ∧ V % N < N :=
    ⟨Int.emod_nonneg _ hN.ne', Int.emod_lt_of_pos _ hN⟩
  have hvalue :
      physicalHmsosVolume n (physicalHmsosTranslate (k, k, k) H) = V % N := by
    rw [physicalHmsosVolume_diagonalTranslate n Θ₁ Θ₂ H hH k]
    have hdiv := Int.emod_add_mul_ediv V N
    change V + N * k = V % N
    rw [show k = -(V / N) by rfl]
    calc
      V + N * (-(V / N)) = V - N * (V / N) := by ring
      _ = V % N := by omega
  refine ⟨k, ?_, ?_⟩
  · change 0 ≤ physicalHmsosVolume n (physicalHmsosTranslate (k, k, k) H) ∧
      physicalHmsosVolume n (physicalHmsosTranslate (k, k, k) H) < N
    rw [hvalue]
    exact hrem
  · intro j hj
    have hjrange : 0 ≤ V + N * j ∧ V + N * j < N := by
      rw [← physicalHmsosVolume_diagonalTranslate n Θ₁ Θ₂ H hH j]
      simpa [N, V] using hj
    have hkrange : 0 ≤ V + N * k ∧ V + N * k < N := by
      rw [← physicalHmsosVolume_diagonalTranslate n Θ₁ Θ₂ H hH k]
      rw [hvalue]
      exact hrem
    have hne : j = k := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul := mul_le_mul_of_nonneg_right (show j + 1 ≤ k by omega) hN.le
        have hvalues : V + N * (j + 1) ≤ V + N * k := by nlinarith [hmul]
        have hstep : V + N * (j + 1) = (V + N * j) + N := by ring
        rw [hstep] at hvalues
        have hj0 := hjrange.1
        have hkup := hkrange.2
        omega
      · have hmul := mul_le_mul_of_nonneg_right (show k + 1 ≤ j by omega) hN.le
        have hvalues : V + N * (k + 1) ≤ V + N * j := by nlinarith [hmul]
        have hstep : V + N * (k + 1) = (V + N * k) + N := by ring
        rw [hstep] at hvalues
        have hk0 := hkrange.1
        have hjup := hjrange.2
        omega
    exact hne

/-- The diagonal shift selected by the half-open source volume window for a torus tiling. -/
noncomputable def diagonalTilingRootShift (n Θ₁ Θ₂ : ℕ+)
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂) : ℤ :=
  Classical.choose (diagonalOrbit_unique_volume_representative n Θ₁ Θ₂
    (diagonalTilingHeight n Θ₁ Θ₂ M) (diagonalTilingHeight_mem n Θ₁ Θ₂ M hM)).exists

/-- The canonical volume-window lift of a Γ-compatible diagonal torus tiling. -/
noncomputable def diagonalTilingVolumeLift (n Θ₁ Θ₂ : ℕ+)
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂) : ℤ × ℤ → ℤ :=
  physicalHmsosTranslate
    (diagonalTilingRootShift n Θ₁ Θ₂ M hM,
      diagonalTilingRootShift n Θ₁ Θ₂ M hM,
      diagonalTilingRootShift n Θ₁ Θ₂ M hM)
    (diagonalTilingHeight n Θ₁ Θ₂ M)

/-- The source volume interval characterizes the selected translate. -/
theorem diagonalTilingVolumeLift_volume_window (n Θ₁ Θ₂ : ℕ+)
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂) :
    0 ≤ physicalHmsosVolume n (diagonalTilingVolumeLift n Θ₁ Θ₂ M hM) ∧
      physicalHmsosVolume n (diagonalTilingVolumeLift n Θ₁ Θ₂ M hM) <
        (((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ) : ℤ) := by
  exact Classical.choose_spec (diagonalOrbit_unique_volume_representative n Θ₁ Θ₂
    (diagonalTilingHeight n Θ₁ Θ₂ M) (diagonalTilingHeight_mem n Θ₁ Θ₂ M hM)).exists

/-- The selected lift lies in the physical class and its T₁ image is exactly the torus surface
translated by the selected diagonal shift (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem diagonalTilingVolumeLift_rootingT1 (n Θ₁ Θ₂ : ℕ+)
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂) :
    diagonalTilingVolumeLift n Θ₁ Θ₂ M hM ∈ physicalHmsosHeights n Θ₁ Θ₂ ∧
      rootingT1Config (diagonalTilingVolumeLift n Θ₁ Θ₂ M hM) =
        physicalHmsosCubeTranslate
          (diagonalTilingRootShift n Θ₁ Θ₂ M hM,
            diagonalTilingRootShift n Θ₁ Θ₂ M hM,
            diagonalTilingRootShift n Θ₁ Θ₂ M hM)
          (matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ M)) := by
  let H := diagonalTilingHeight n Θ₁ Θ₂ M
  let k := diagonalTilingRootShift n Θ₁ Θ₂ M hM
  have hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂ := by
    simpa [H] using diagonalTilingHeight_mem n Θ₁ Θ₂ M hM
  have htranslate := (physicalHmsos_class_identification n Θ₁ Θ₂ H).2 (k, k, k) hH
  constructor
  · have hclass : H ∈ physicalHmsosRootingClass n Θ₁ Θ₂ := by
      rw [physicalHmsosRootingClass_eq_periods]
      exact hH
    have htranslated := physicalHmsosTranslate_mem n Θ₁ Θ₂ H hclass (k, k, k)
    rwa [physicalHmsosRootingClass_eq_periods] at htranslated
  · calc
      rootingT1Config (physicalHmsosTranslate (k, k, k) H) =
          tetris 0 (occupiedCubeConfiguration (physicalHmsosTranslate (k, k, k) H)) := rfl
      _ = physicalHmsosCubeTranslate (k, k, k)
          (tetris 0 (occupiedCubeConfiguration H)) := htranslate.2
      _ = physicalHmsosCubeTranslate (k, k, k)
          (matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ M)) := by
        rw [← diagonalTilingHeight_rootingT1 n Θ₁ Θ₂ M hM]
        rfl

/-- Translation along `d` preserves the excess energy of the canonical torus lift, as required
for the source weight in the proof of Proposition 6.10 [`prop:history-rooting`] (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem diagonalTilingVolumeLift_energy (n Θ₁ Θ₂ : ℕ+)
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂) :
    physicalHmsosExcessEnergy n Θ₁ Θ₂ (diagonalTilingVolumeLift n Θ₁ Θ₂ M hM) =
      physicalHmsosExcessEnergy n Θ₁ Θ₂ (diagonalTilingHeight n Θ₁ Θ₂ M) := by
  have hclass : diagonalTilingHeight n Θ₁ Θ₂ M ∈
      physicalHmsosRootingClass n Θ₁ Θ₂ := by
    rw [physicalHmsosRootingClass_eq_periods]
    exact diagonalTilingHeight_mem n Θ₁ Θ₂ M hM
  exact physicalHmsosExcessEnergy_translate n Θ₁ Θ₂
    (diagonalTilingHeight n Θ₁ Θ₂ M) hclass
    (diagonalTilingRootShift n Θ₁ Θ₂ M hM,
      diagonalTilingRootShift n Θ₁ Θ₂ M hM,
      diagonalTilingRootShift n Θ₁ Θ₂ M hM)

/-- A nonzero power of the diagonal source translation cannot fix a physical height, since its
volume changes by the positive constant `N₀` (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem physicalHmsosDiagonal_no_nontrivial_stabilizer (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂)
    (k : ℤ) (hk : k ≠ 0) :
    physicalHmsosTranslate (k, k, k) H ≠ H := by
  intro hfix
  have hvolume := congrArg (physicalHmsosVolume n) hfix
  rw [physicalHmsosVolume_diagonalTranslate n Θ₁ Θ₂ H hH k] at hvolume
  have hmul :
      (((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ) : ℤ) * k = 0 := by
    omega
  have hN := torusArea_pos_int n Θ₁ Θ₂
  exact hk ((mul_eq_zero.mp hmul).resolve_left hN.ne')

private theorem periodic_add_vector (σ : ℤ × ℤ × ℤ → Bool)
    {v w : ℤ × ℤ × ℤ} (hv : Function.Periodic σ v)
    (hw : Function.Periodic σ w) : Function.Periodic σ (v + w) := by
  intro c
  calc
    σ (c + (v + w)) = σ ((c + w) + v) := by congr 1 <;> abel
    _ = σ (c + w) := hv (c + w)
    _ = σ c := hw c

private theorem periodic_neg_vector (σ : ℤ × ℤ × ℤ → Bool)
    {v : ℤ × ℤ × ℤ} (hv : Function.Periodic σ v) :
    Function.Periodic σ (-v) := by
  intro c
  have h := hv (c - v)
  have heq : c - v + v = c := by abel
  rw [heq] at h
  exact h.symm

private theorem periodic_zsmul_vector (σ : ℤ × ℤ × ℤ → Bool)
    (v : ℤ × ℤ × ℤ) (k : ℤ) (hv : Function.Periodic σ v) :
    Function.Periodic σ (k • v) := by
  exact hv.zsmul k

/-- Every vector in the physical period lattice is a period of a configuration in a tilted slab;
the proof reduces to the two period generators (eq. (6.10) [`eq:physical-hmsos-periods`]). -/
theorem tiltedConfig_period_of_mem (n Θ₁ Θ₂ : ℕ+)
    (M : ℕ) (σ : ℤ × ℤ × ℤ → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (p : HexCoord) :
    Function.Periodic σ (physicalPeriods n Θ₁ Θ₂ p) := by
  have h₁ : Function.Periodic σ (physicalPeriods n Θ₁ Θ₂ (1, 0)) := by
    intro c
    rcases c with ⟨x, y, z⟩
    simpa [physicalPeriods, Prod.mk_add_mk, sub_eq_add_neg] using
      (hσ.1 (x, y, z)).1
  have h₂ : Function.Periodic σ (physicalPeriods n Θ₁ Θ₂ (0, 1)) := by
    intro c
    rcases c with ⟨x, y, z⟩
    simpa [physicalPeriods, Prod.mk_add_mk, sub_eq_add_neg] using
      (hσ.1 (x, y, z)).2
  have hrepr : physicalPeriods n Θ₁ Θ₂ p =
      p.1 • physicalPeriods n Θ₁ Θ₂ (1, 0) +
        p.2 • physicalPeriods n Θ₁ Θ₂ (0, 1) := by
    ext <;> simp [physicalPeriods, zsmul_eq_mul] <;> ring
  rw [hrepr]
  exact periodic_add_vector σ (periodic_zsmul_vector σ _ p.1 h₁)
    (periodic_zsmul_vector σ _ p.2 h₂)

private theorem physicalHeight_shift₁ (n Θ₁ Θ₂ : ℕ+) (H : ℤ × ℤ → ℤ)
    (hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂) (x y k : ℤ) :
    H (x + k * (n : ℕ), y) = H (x, y) - k * (Θ₁ : ℕ) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
      have hp := (hH (x + k * (n : ℕ), y)).1
      have heq : x + (k + 1) * (n : ℕ) = x + k * (n : ℕ) + (n : ℕ) := by ring
      rw [heq, hp, ih]
      ring
  | pred k ih =>
      have hp := (hH (x - (k + 1) * (n : ℕ), y)).1
      have heq : x - (k + 1) * (n : ℕ) + (n : ℕ) =
          x - k * (n : ℕ) := by ring
      rw [heq] at hp
      have ih' : H (x - k * (n : ℕ), y) = H (x, y) + k * (Θ₁ : ℕ) := by
        convert ih using 1 <;> push_cast <;> ring
      rw [ih'] at hp
      have hv : H (x - (k + 1) * (n : ℕ), y) =
          H (x, y) + (k + 1) * (Θ₁ : ℕ) := by nlinarith [hp]
      have harg : x + (-↑k - 1) * (n : ℕ) =
          x - (k + 1) * (n : ℕ) := by push_cast; ring_nf
      rw [harg]
      convert hv using 1 <;> push_cast <;> ring_nf

private theorem physicalHeight_shift₂ (n Θ₁ Θ₂ : ℕ+) (H : ℤ × ℤ → ℤ)
    (hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂) (x y k : ℤ) :
    H (x, y + k * (n : ℕ)) = H (x, y) - k * (Θ₂ : ℕ) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
      have hp := (hH (x, y + k * (n : ℕ))).2.1
      have heq : y + (k + 1) * (n : ℕ) = y + k * (n : ℕ) + (n : ℕ) := by ring
      rw [heq, hp, ih]
      ring
  | pred k ih =>
      have hp := (hH (x, y - (k + 1) * (n : ℕ))).2.1
      have heq : y - (k + 1) * (n : ℕ) + (n : ℕ) =
          y - k * (n : ℕ) := by ring
      rw [heq] at hp
      have ih' : H (x, y - k * (n : ℕ)) = H (x, y) + k * (Θ₂ : ℕ) := by
        convert ih using 1 <;> push_cast <;> ring
      rw [ih'] at hp
      have hv : H (x, y - (k + 1) * (n : ℕ)) =
          H (x, y) + (k + 1) * (Θ₂ : ℕ) := by nlinarith [hp]
      have harg : y + (-↑k - 1) * (n : ℕ) =
          y - (k + 1) * (n : ℕ) := by push_cast; ring_nf
      rw [harg]
      convert hv using 1 <;> push_cast <;> ring_nf

/-- Every physical periodic height is contained in some finite tilted slab. The cutoff is chosen
from the finite set of values on one fundamental square; it is not a source hypothesis. -/
private theorem physicalHeight_mem_tiltedConfigs_exists (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂) :
    ∃ M : ℕ,
      occupiedCubeConfiguration H ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
  classical
  let N : ℤ := (n : ℕ)
  let B : ℤ := ∑ x : Fin (n : ℕ), ∑ y : Fin (n : ℕ),
    |H (((x.val : ℕ) : ℤ), ((y.val : ℕ) : ℤ))|
  have hN : 0 < N := by dsimp [N]; exact_mod_cast n.pos
  have hNreal : (N : ℝ) = (n : ℕ) := by
    norm_cast
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let S : ℤ := (Θ₁ : ℕ) + (Θ₂ : ℕ)
  let R : ℤ := B + 2 * S + 2
  have hR : 0 ≤ R := by dsimp [R, S]; positivity
  let M : ℕ := R.toNat
  have hM : (M : ℤ) = R := by
    dsimp [M]
    exact Int.toNat_of_nonneg hR
  have hMreal : (M : ℝ) = (B : ℝ) + 2 * (S : ℝ) + 2 := by
    rw [show (M : ℝ) = ((M : ℤ) : ℝ) by norm_cast, hM]
    change ((R : ℤ) : ℝ) = _
    norm_cast
  have hSnon : (0 : ℝ) ≤ (S : ℝ) := by dsimp [S]; positivity
  have hSreal : (S : ℝ) = (Θ₁ : ℕ) + (Θ₂ : ℕ) := by
    dsimp [S]
    norm_cast
  have hnreal : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have hperiod₁ (x y k : ℤ) :
      H (x + k * N, y) = H (x, y) - k * (Θ₁ : ℕ) := by
    simpa [N] using physicalHeight_shift₁ n Θ₁ Θ₂ H hH x y k
  have hperiod₂ (x y k : ℤ) :
      H (x, y + k * N) = H (x, y) - k * (Θ₂ : ℕ) := by
    simpa [N] using physicalHeight_shift₂ n Θ₁ Θ₂ H hH x y k
  have hdev (x y : ℤ) :
      -(B : ℝ) ≤ (H (x,y) : ℝ) +
          ((Θ₁ : ℕ) : ℝ) * (x : ℝ) / (n : ℕ) +
          ((Θ₂ : ℕ) : ℝ) * (y : ℝ) / (n : ℕ) ∧
        (H (x,y) : ℝ) +
          ((Θ₁ : ℕ) : ℝ) * (x : ℝ) / (n : ℕ) +
          ((Θ₂ : ℕ) : ℝ) * (y : ℝ) / (n : ℕ) ≤ (B : ℝ) + (S : ℝ) := by
    let rx := x % N
    let qx := x / N
    let ry := y % N
    let qy := y / N
    have hrx0 : 0 ≤ rx := by dsimp [rx]; exact Int.emod_nonneg _ hN.ne'
    have hrxN : rx < N := by dsimp [rx]; exact Int.emod_lt_of_pos _ hN
    have hry0 : 0 ≤ ry := by dsimp [ry]; exact Int.emod_nonneg _ hN.ne'
    have hryN : ry < N := by dsimp [ry]; exact Int.emod_lt_of_pos _ hN
    have hxrep : x = rx + qx * N := by
      dsimp [rx, qx]
      simpa [Int.mul_comm] using (Int.emod_add_mul_ediv x N).symm
    have hyrep : y = ry + qy * N := by
      dsimp [ry, qy]
      simpa [Int.mul_comm] using (Int.emod_add_mul_ediv y N).symm
    let fx : Fin (n : ℕ) := ⟨rx.toNat, by
      have : (rx.toNat : ℤ) = rx := Int.toNat_of_nonneg hrx0
      have hlt : (rx.toNat : ℤ) < (n : ℕ) := by simpa [N, this] using hrxN
      exact_mod_cast hlt⟩
    let fy : Fin (n : ℕ) := ⟨ry.toNat, by
      have : (ry.toNat : ℤ) = ry := Int.toNat_of_nonneg hry0
      have hlt : (ry.toNat : ℤ) < (n : ℕ) := by simpa [N, this] using hryN
      exact_mod_cast hlt⟩
    have hfx : ((fx.val : ℕ) : ℤ) = rx := by
      dsimp [fx]
      exact Int.toNat_of_nonneg hrx0
    have hfy : ((fy.val : ℕ) : ℤ) = ry := by
      dsimp [fy]
      exact Int.toNat_of_nonneg hry0
    have hinner : |H (rx, ry)| ≤
        ∑ y' : Fin (n : ℕ), |H (((fx.val : ℕ) : ℤ), ((y'.val : ℕ) : ℤ))| := by
      rw [← hfx, ← hfy]
      exact Finset.single_le_sum (s := Finset.univ)
        (f := fun y' : Fin (n : ℕ) =>
          |H (((fx.val : ℕ) : ℤ), ((y'.val : ℕ) : ℤ))|)
        (fun y' hy' => abs_nonneg _) (Finset.mem_univ fy)
    have houter :
        (∑ y' : Fin (n : ℕ), |H (((fx.val : ℕ) : ℤ), ((y'.val : ℕ) : ℤ))|) ≤ B := by
      dsimp [B]
      exact Finset.single_le_sum (s := Finset.univ)
        (f := fun x' : Fin (n : ℕ) =>
          ∑ y' : Fin (n : ℕ), |H (((x'.val : ℕ) : ℤ), ((y'.val : ℕ) : ℤ))|)
        (fun x' hx' => Finset.sum_nonneg fun y' hy' => abs_nonneg _)
        (Finset.mem_univ fx)
    have hres : |H (rx, ry)| ≤ B := hinner.trans houter
    have hval : H (x,y) = H (rx,ry) - qx * (Θ₁ : ℕ) - qy * (Θ₂ : ℕ) := by
      rw [show y = ry + qy * N by exact hyrep]
      rw [show x = rx + qx * N by exact hxrep]
      rw [hperiod₂ (rx + qx * N) ry qy, hperiod₁ rx ry qx]
    have hdevEq :
        (H (x,y) : ℝ) + ((Θ₁ : ℕ) : ℝ) * (x : ℝ) / (n : ℕ) +
          ((Θ₂ : ℕ) : ℝ) * (y : ℝ) / (n : ℕ) =
        (H (rx,ry) : ℝ) + ((Θ₁ : ℕ) : ℝ) * (rx : ℝ) / (n : ℕ) +
          ((Θ₂ : ℕ) : ℝ) * (ry : ℝ) / (n : ℕ) := by
      rw [hval, hxrep, hyrep]
      push_cast
      rw [hNreal]
      field_simp [hnreal.ne']
      ring_nf
    have hrx0R : (0 : ℝ) ≤ (rx : ℝ) := by exact_mod_cast hrx0
    have hry0R : (0 : ℝ) ≤ (ry : ℝ) := by exact_mod_cast hry0
    have hrxNR : (rx : ℝ) < (n : ℕ) := by
      exact_mod_cast (show rx < N by simpa [N] using hrxN)
    have hryNR : (ry : ℝ) < (n : ℕ) := by
      exact_mod_cast (show ry < N by simpa [N] using hryN)
    have ht₁non : 0 ≤ ((Θ₁ : ℕ) : ℝ) * (rx : ℝ) / (n : ℕ) := by positivity
    have ht₂non : 0 ≤ ((Θ₂ : ℕ) : ℝ) * (ry : ℝ) / (n : ℕ) := by positivity
    have ht₁le : ((Θ₁ : ℕ) : ℝ) * (rx : ℝ) / (n : ℕ) ≤ (Θ₁ : ℕ) := by
      rw [div_le_iff₀ hnreal]
      change ((Θ₁ : ℕ) : ℝ) * (rx : ℝ) ≤
        ((Θ₁ : ℕ) : ℝ) * ((n : ℕ) : ℝ)
      exact mul_le_mul_of_nonneg_left (le_of_lt hrxNR)
        (show (0 : ℝ) ≤ ((Θ₁ : ℕ) : ℝ) by positivity)
    have ht₂le : ((Θ₂ : ℕ) : ℝ) * (ry : ℝ) / (n : ℕ) ≤ (Θ₂ : ℕ) := by
      rw [div_le_iff₀ hnreal]
      change ((Θ₂ : ℕ) : ℝ) * (ry : ℝ) ≤
        ((Θ₂ : ℕ) : ℝ) * ((n : ℕ) : ℝ)
      exact mul_le_mul_of_nonneg_left (le_of_lt hryNR)
        (show (0 : ℝ) ≤ ((Θ₂ : ℕ) : ℝ) by positivity)
    have hresR : -(B : ℝ) ≤ (H (rx,ry) : ℝ) ∧
        (H (rx,ry) : ℝ) ≤ (B : ℝ) := by
      have hres' : |(H (rx,ry) : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hres
      rw [abs_le] at hres'
      exact hres'
    rw [hdevEq]
    constructor
    · linarith [hresR.1, ht₁non, ht₂non]
    · rw [hSreal]
      linarith [hresR.2, ht₁le, ht₂le]
  have hperiodcfg (c : ℤ × ℤ × ℤ) :
      occupiedCubeConfiguration H
        (c.1 + (n : ℕ), c.2.1, c.2.2 - (Θ₁ : ℕ)) =
          occupiedCubeConfiguration H c ∧
      occupiedCubeConfiguration H
        (c.1, c.2.1 + (n : ℕ), c.2.2 - (Θ₂ : ℕ)) =
          occupiedCubeConfiguration H c := by
    rcases c with ⟨x,y,z⟩
    constructor
    · change decide (z - (Θ₁ : ℕ) < H (x + (n : ℕ), y)) =
        decide (z < H (x,y))
      rw [(hH (x,y)).1]
      exact Bool.decide_congr (by omega)
    · change decide (z - (Θ₂ : ℕ) < H (x, y + (n : ℕ))) =
        decide (z < H (x,y))
      rw [(hH (x,y)).2.1]
      exact Bool.decide_congr (by omega)
  refine ⟨M, ?_⟩
  refine ⟨hperiodcfg, ?_, ?_⟩
  · intro c hc
    rcases c with ⟨x,y,z⟩
    change decide (z < H (x,y)) = true
    apply decide_eq_true
    let X : ℝ := ((Θ₁ : ℕ) : ℝ) * (x : ℝ) / (n : ℕ) +
      ((Θ₂ : ℕ) : ℝ) * (y : ℝ) / (n : ℕ)
    let E : ℝ := (H (x,y) : ℝ) + X
    have hE := hdev x y
    have hElo : -(B : ℝ) ≤ E := by simpa [E, X, add_assoc, add_comm, add_left_comm] using hE.1
    have hSplane :
        ((((Θ₁ : ℕ) : ℝ) * ((x : ℝ) + 1/2) +
          ((Θ₂ : ℕ) : ℝ) * ((y : ℝ) + 1/2)) / (n : ℕ)) =
        X + (S : ℝ) / (2 * (n : ℕ)) := by
      rw [hSreal]
      dsimp [X]
      field_simp [hnreal.ne']
      ring_nf
    have hSn : 0 ≤ (S : ℝ) / (2 * (n : ℕ)) :=
      div_nonneg hSnon (by positivity)
    have hMge : (B : ℝ) ≤ (M : ℝ) := by rw [hMreal]; linarith [hSnon]
    unfold TiltedIsing.InBottomSlab at hc
    rw [hSplane] at hc
    dsimp [X, E] at hElo
    have hzh : (z : ℝ) < (H (x,y) : ℝ) := by
      linarith [hc, hElo, hMge, hSn]
    exact_mod_cast hzh
  · intro c hc
    rcases c with ⟨x,y,z⟩
    change decide (z < H (x,y)) = false
    apply decide_eq_false_iff_not.mpr
    let X : ℝ := ((Θ₁ : ℕ) : ℝ) * (x : ℝ) / (n : ℕ) +
      ((Θ₂ : ℕ) : ℝ) * (y : ℝ) / (n : ℕ)
    let E : ℝ := (H (x,y) : ℝ) + X
    have hE := hdev x y
    have hEhi : E ≤ (B : ℝ) + (S : ℝ) := by
      simpa [E, X, add_assoc, add_comm, add_left_comm] using hE.2
    have hSplane :
        ((((Θ₁ : ℕ) : ℝ) * ((x : ℝ) + 1/2) +
          ((Θ₂ : ℕ) : ℝ) * ((y : ℝ) + 1/2)) / (n : ℕ)) =
        X + (S : ℝ) / (2 * (n : ℕ)) := by
      rw [hSreal]
      dsimp [X]
      field_simp [hnreal.ne']
      ring_nf
    have hSupper : (S : ℝ) / (2 * (n : ℕ)) ≤ (S : ℝ) / 2 := by
      have hn1 : (1 : ℝ) ≤ (n : ℕ) := by exact_mod_cast n.pos
      have hden : (2 : ℝ) ≤ 2 * (n : ℕ) := by nlinarith
      exact div_le_div_of_nonneg_left hSnon (by positivity) hden
    have hMlarge : (B : ℝ) + (S : ℝ) ≤ (M : ℝ) -
        (S : ℝ) / (2 * (n : ℕ)) - 1/2 := by
      rw [hMreal]
      have hθ₁ : (1 : ℝ) ≤ (Θ₁ : ℕ) := by exact_mod_cast Θ₁.pos
      have hθ₂ : (1 : ℝ) ≤ (Θ₂ : ℕ) := by exact_mod_cast Θ₂.pos
      have hSge : (2 : ℝ) ≤ (S : ℝ) := by rw [hSreal]; linarith
      rw [hSreal] at hSupper ⊢
      linarith [hSupper]
    unfold TiltedIsing.InTopSlab at hc
    rw [hSplane] at hc
    dsimp [X, E] at hEhi
    intro hocc
    have hnot : ¬ z < H (x,y) := by
      have hzlower : (B : ℝ) + (S : ℝ) - X < (z : ℝ) := by linarith [hMlarge]
      have hheight : (H (x,y) : ℝ) ≤ (B : ℝ) + (S : ℝ) - X := by linarith
      have hzh : (H (x,y) : ℝ) < (z : ℝ) := lt_of_le_of_lt hheight hzlower
      exact not_lt.mpr (by exact_mod_cast le_of_lt hzh)
    exact hnot hocc

private theorem plaquetteEdge_translateCube (c v : ℤ × ℤ × ℤ) (i : Fin 3) :
    plaquetteEdge (c + v) i =
      translateSurfaceEdge (diagProj v) (plaquetteEdge c i) := by
  have hp : diagProj (c + v) = diagProj c + diagProj v := by
    rcases c with ⟨x, y, z⟩
    rcases v with ⟨a, b, d⟩
    change (x + a - (z + d), y + b - (z + d)) =
      (x - z, y - z) + (a - d, b - d)
    ext <;> dsimp <;> omega
  have hb (p t : HexCoord) :
      translateHex t (blackVertex p) = blackVertex (p + t) := by
    rcases p with ⟨x, y⟩
    rcases t with ⟨a, b⟩
    rfl
  have hw (p t : HexCoord) :
      translateHex t (whiteVertex p) = whiteVertex (p + t) := by
    rcases p with ⟨x, y⟩
    rcases t with ⟨a, b⟩
    rfl
  fin_cases i <;>
    simp only [plaquetteEdge, translateSurfaceEdge, hp, hb, hw] <;>
    congr 1 <;> ext <;> simp [Prod.add_def] <;> abel

/-- A periodic stepped surface has a periodic projected-plaquette set. -/
private theorem surfacePlaquetteImage_periodic_of_cube_period
    (σ : ℤ × ℤ × ℤ → Bool) (v : ℤ × ℤ × ℤ)
    (hσ : Function.Periodic σ v) :
    ∀ e, e ∈ surfacePlaquetteImage σ ↔
      translateSurfaceEdge (diagProj v) e ∈ surfacePlaquetteImage σ := by
  have hforward (w : ℤ × ℤ × ℤ) (hw : Function.Periodic σ w) (e : HexVertex × HexVertex) :
      e ∈ surfacePlaquetteImage σ →
        translateSurfaceEdge (diagProj w) e ∈ surfacePlaquetteImage σ := by
    rintro ⟨⟨⟨c, i⟩, hc⟩, rfl⟩
    have hc' : IsSurfacePlaquette σ (c + w) i := by
      refine ⟨?_, ?_⟩
      · rw [hw c]
        exact hc.1
      · have h := hw (c + TiltedIsing.unitVec i)
        have hcoord : c + TiltedIsing.unitVec i + w =
            (c + w) + TiltedIsing.unitVec i := by abel
        rw [hcoord] at h
        rw [h]
        exact hc.2
    refine ⟨⟨⟨c + w, i⟩, hc'⟩, ?_⟩
    change plaquetteEdge (c + w) i =
      translateSurfaceEdge (diagProj w) (plaquetteEdge c i)
    exact plaquetteEdge_translateCube c w i
  intro e
  constructor
  · exact hforward v hσ e
  · intro he
    have hneg := periodic_neg_vector σ hσ
    have hback := hforward (-v) hneg (translateSurfaceEdge (diagProj v) e) he
    have hcancel : translateSurfaceEdge (diagProj (-v))
        (translateSurfaceEdge (diagProj v) e) = e := by
      rcases e with ⟨u, w⟩
      rcases v with ⟨a, b, d⟩
      change (translateHex (diagProj (-((a, b, d) : ℤ × ℤ × ℤ)))
          (translateHex (diagProj (a, b, d)) u),
        translateHex (diagProj (-((a, b, d) : ℤ × ℤ × ℤ)))
          (translateHex (diagProj (a, b, d)) w)) = (u, w)
      rcases u with ⟨p, bp⟩
      rcases w with ⟨q, bq⟩
      simp [translateHex, diagProj]
      constructor <;> ext <;> simp [Prod.add_def] <;> abel
    rw [hcancel] at hback
    exact hback

/-- The physical first-sorting image satisfies the three hypotheses needed by the surface-to-matching construction: monotonicity, ends in every coordinate, and periodic projected
plaquettes. The cutoff membership is obtained from the bounded fundamental-domain height class;
it is used only to invoke the periodic sorting theorem. -/
private theorem rootingT1_surface_conditions_of_tiltedConfigs
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (H : ℤ × ℤ → ℤ)
    (hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂)
    (hcfg : occupiedCubeConfiguration H ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    Monotone3 (rootingT1Config H) ∧
      (∀ i : Fin 3, HasFiberEnds i (rootingT1Config H)) ∧
      (∀ p e, e ∈ surfacePlaquetteImage (rootingT1Config H) ↔
        translateSurfaceEdge (diagonalPeriods n Θ₁ Θ₂ p) e ∈
          surfacePlaquetteImage (rootingT1Config H)) := by
  let σ := occupiedCubeConfiguration H
  let τ := rootingT1Config H
  have hends0 : HasFiberEnds 0 σ := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M σ hcfg 0
  have hmono1 : AntitoneIn 1 σ := by
    intro c
    rcases c with ⟨x, y, z⟩
    change occupiedCubeConfiguration H (x, y + 1, z) ≤
      occupiedCubeConfiguration H (x, y, z)
    have hm := (hH (x, y)).2.2
    by_cases hz : z < H (x, y + 1)
    · have hz' : z < H (x, y) := lt_of_lt_of_le hz hm
      simp [occupiedCubeConfiguration, hz, hz']
    · simp [occupiedCubeConfiguration, hz]
  have hmono2 : AntitoneIn 2 σ := by
    intro c
    rcases c with ⟨x, y, z⟩
    change occupiedCubeConfiguration H (x, y, z + 1) ≤
      occupiedCubeConfiguration H (x, y, z)
    by_cases hz1 : z + 1 < H (x, y) <;>
      by_cases hz0 : z < H (x, y) <;>
      simp [occupiedCubeConfiguration, hz1, hz0] <;> omega
  have hmono0τ : AntitoneIn 0 τ := by
    exact tetris_antitone_in 0 σ hends0
  have hmono1τ : AntitoneIn 1 τ := by
    exact tetris_preserves_monotone 0 1 (by decide) σ hends0 hmono1
  have hmono2τ : AntitoneIn 2 τ := by
    exact tetris_preserves_monotone 0 2 (by decide) σ hends0 hmono2
  have hsp := sorting_periodic n Θ₁ Θ₂ M σ hcfg 0
  have hcfgτ : τ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
    exact hsp.2.1
  have hendsτ : ∀ i : Fin 3, HasFiberEnds i τ := by
    intro i
    exact hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M τ hcfgτ i
  have hmonoτ : Monotone3 τ := by
    intro c i hc
    have hi : AntitoneIn i τ := by
      fin_cases i
      · exact hmono0τ
      · exact hmono1τ
      · exact hmono2τ
    have h := hi (c - TiltedIsing.unitVec i)
    have hstep : stepCube (c - TiltedIsing.unitVec i) i = c := by
      fin_cases i <;> ext <;> simp [stepCube, setCubeCoord, cubeCoord,
        TiltedIsing.unitVec]
    rw [hstep, hc] at h
    exact Bool.eq_true_of_true_le h
  refine ⟨hmonoτ, hendsτ, ?_⟩
  intro p e
  have hp := tiltedConfig_period_of_mem n Θ₁ Θ₂ M τ hcfgτ p
  have hplaquette := surfacePlaquetteImage_periodic_of_cube_period τ
    (physicalPeriods n Θ₁ Θ₂ p) hp
  change e ∈ surfacePlaquetteImage τ ↔
    translateSurfaceEdge (diagProj (physicalPeriods n Θ₁ Θ₂ p)) e ∈
      surfacePlaquetteImage τ
  exact hplaquette e

/-- The first sorting output of an arbitrary physical periodic height is a monotone stepped
surface with occupied and vacant ends in every coordinate, and its projected plaquettes are
periodic under the diagonal image of the physical periods (§6.2.3 [`sec:hmsos-rooting`]).
The finite slab needed for the end statements is derived from the height on a fundamental square. -/
theorem rootingT1_surface_conditions (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂) :
    Monotone3 (rootingT1Config H) ∧
      (∀ i : Fin 3, HasFiberEnds i (rootingT1Config H)) ∧
      (∀ p e, e ∈ surfacePlaquetteImage (rootingT1Config H) ↔
        translateSurfaceEdge (diagonalPeriods n Θ₁ Θ₂ p) e ∈
          surfacePlaquetteImage (rootingT1Config H)) := by
  obtain ⟨M, hcfg⟩ := physicalHeight_mem_tiltedConfigs_exists n Θ₁ Θ₂ H hH
  exact rootingT1_surface_conditions_of_tiltedConfigs n Θ₁ Θ₂ M H hH hcfg

theorem rootingT1_mem_tiltedConfigs_exists (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂) :
    ∃ M : ℕ, rootingT1Config H ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
  obtain ⟨M, hcfg⟩ := physicalHeight_mem_tiltedConfigs_exists n Θ₁ Θ₂ H hH
  exact ⟨M, (sorting_periodic n Θ₁ Θ₂ M (occupiedCubeConfiguration H) hcfg 0).2.1⟩

private theorem monotone3_drop_nat (σ : Cube → Bool) (hσ : Monotone3 σ)
    (c : Cube) (i : Fin 3) (m : ℕ) (hc : σ c = true) :
    σ (c - (m : ℤ) • TiltedIsing.unitVec i) = true := by
  induction m with
  | zero => simpa using hc
  | succ m ih =>
      have hm := hσ (c - (m : ℤ) • TiltedIsing.unitVec i) i ih
      have heq : c - ((m + 1 : ℕ) : ℤ) • TiltedIsing.unitVec i =
          (c - (m : ℤ) • TiltedIsing.unitVec i) - TiltedIsing.unitVec i := by
        fin_cases i <;> ext <;> simp [TiltedIsing.unitVec] <;> ring
      rw [heq]
      exact hm

private theorem monotone3_false_step (σ : Cube → Bool) (hσ : Monotone3 σ)
    (c : Cube) (i : Fin 3) (hc : σ c = false) :
    σ (c + TiltedIsing.unitVec i) = false := by
  cases hn : σ (c + TiltedIsing.unitVec i) with
  | false => rfl
  | true =>
      have h := hσ (c + TiltedIsing.unitVec i) i hn
      have heq : c + TiltedIsing.unitVec i - TiltedIsing.unitVec i = c := by
        fin_cases i <;> ext <;> simp [TiltedIsing.unitVec]
      rw [heq, hc] at h
      cases h

private theorem monotone3_raise_false_nat (σ : Cube → Bool) (hσ : Monotone3 σ)
    (c : Cube) (i : Fin 3) (m : ℕ) (hc : σ c = false) :
    σ (c + (m : ℤ) • TiltedIsing.unitVec i) = false := by
  induction m with
  | zero => simpa using hc
  | succ m ih =>
      have hm := monotone3_false_step σ hσ
        (c + (m : ℤ) • TiltedIsing.unitVec i) i ih
      have heq : c + ((m + 1 : ℕ) : ℤ) • TiltedIsing.unitVec i =
          (c + (m : ℤ) • TiltedIsing.unitVec i) + TiltedIsing.unitVec i := by
        fin_cases i <;> ext <;> simp [TiltedIsing.unitVec] <;> ring
      rw [heq]
      exact hm

/-- The one-dimensional diagonal section of a cube surface at honeycomb coordinate `p`
(§6.2.3 [`sec:hmsos-rooting`]). -/
def diagonalSurfaceFiber (σ : Cube → Bool) (p : HexCoord) : ℤ → Bool :=
  fun k => σ (matchingCube p k)

/-- The charge of a diagonal surface section, giving its strict occupied cutoff
(§6.2.3 [`sec:hmsos-rooting`]). -/
noncomputable def diagonalSurfaceHeight (σ : Cube → Bool) (p : HexCoord) : ℤ :=
  charge (diagonalSurfaceFiber σ p)

theorem diagonalSurfaceFiber_hasEnds (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hmono : Monotone3 σ) (p : HexCoord) :
    HasEnds (diagonalSurfaceFiber σ p) := by
  obtain ⟨⟨L, hL⟩, ⟨R, hR⟩⟩ := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M σ hσ 2 (p.1,p.2,0)
  refine ⟨⟨min L 0, ?_⟩, ⟨max R 0, ?_⟩⟩
  · intro k hk
    have hk0 : k ≤ 0 := le_of_lt (lt_of_lt_of_le hk (min_le_right L 0))
    have hkL : k < L := lt_of_lt_of_le hk (min_le_left L 0)
    have hbase : σ (p.1,p.2,k) = true := by
      simpa [fiber, setCubeCoord] using hL k hkL
    let m : ℕ := (-k).toNat
    have hm : (m : ℤ) = -k := by
      dsimp [m]
      exact Int.toNat_of_nonneg (by omega)
    have hx := monotone3_drop_nat σ hmono (p.1,p.2,k) 0 m hbase
    have hy := monotone3_drop_nat σ
      (by
        intro c i hc
        exact hmono c i hc)
      ((p.1,p.2,k) - (m : ℤ) • TiltedIsing.unitVec 0) 1 m hx
    change σ (matchingCube p k) = true
    simpa [matchingCube, TiltedIsing.unitVec, hm] using hy
  · intro k hk
    have hkR : R ≤ k := le_trans (le_max_left R 0) hk
    have hk0 : 0 ≤ k := le_trans (le_max_right R 0) hk
    have hbase : σ (p.1,p.2,k) = false := by
      simpa [fiber, setCubeCoord] using hR k hkR
    let m : ℕ := k.toNat
    have hm : (m : ℤ) = k := by
      dsimp [m]
      exact Int.toNat_of_nonneg hk0
    have hx := monotone3_raise_false_nat σ hmono (p.1,p.2,k) 0 m hbase
    have hy := monotone3_raise_false_nat σ hmono
      ((p.1,p.2,k) + (m : ℤ) • TiltedIsing.unitVec 0) 1 m hx
    change σ (matchingCube p k) = false
    simpa [matchingCube, TiltedIsing.unitVec, hm] using hy

theorem diagonalSurfaceFiber_antitone (σ : Cube → Bool)
    (hmono : Monotone3 σ) (p : HexCoord) : Antitone (diagonalSurfaceFiber σ p) := by
  apply antitone_int_of_succ_le
  intro k
  change diagonalSurfaceFiber σ p (k+1) ≤ diagonalSurfaceFiber σ p k
  have hstep (i : Fin 3) (c : Cube) (hc : σ c = true) :
      σ (c - TiltedIsing.unitVec i) = true := hmono c i hc
  have hbool : diagonalSurfaceFiber σ p (k+1) = true →
      diagonalSurfaceFiber σ p k = true := by
    intro hk
    have hc : σ (matchingCube p (k+1)) = true := by
      simpa [diagonalSurfaceFiber] using hk
    have hc' := hstep 1
      (matchingCube p (k+1) - TiltedIsing.unitVec 0)
      (hstep 0 (matchingCube p (k+1)) hc)
    have hc'' := hstep 2
      ((matchingCube p (k+1) - TiltedIsing.unitVec 0) - TiltedIsing.unitVec 1) hc'
    have heq : (matchingCube p (k+1) - TiltedIsing.unitVec 0 - TiltedIsing.unitVec 1 -
        TiltedIsing.unitVec 2) = matchingCube p k := by
      ext <;> simp [matchingCube, TiltedIsing.unitVec] <;> omega
    change σ (matchingCube p k) = true
    rw [← heq]
    exact hc''
  cases h₁ : diagonalSurfaceFiber σ p (k+1) <;>
    cases h₀ : diagonalSurfaceFiber σ p k <;>
    simp_all

theorem diagonalSurfaceFiber_height_iff (σ : Cube → Bool)
    (hmono : Monotone3 σ) (hends : ∀ p, HasEnds (diagonalSurfaceFiber σ p))
    (p : HexCoord) (k : ℤ) :
    diagonalSurfaceFiber σ p k = true ↔ k < diagonalSurfaceHeight σ p := by
  have hgraph := sorted_unique (diagonalSurfaceFiber σ p) (hends p)
    (diagonalSurfaceFiber σ p) (hends p)
    (diagonalSurfaceFiber_antitone σ hmono p) rfl
  have hk := congrFun hgraph k
  change diagonalSurfaceFiber σ p k = decide (k < charge (diagonalSurfaceFiber σ p)) at hk
  change diagonalSurfaceFiber σ p k = true ↔ k < charge (diagonalSurfaceFiber σ p)
  rw [hk]
  simp

/-- The periodic plane matching reconstructed from the first sorting surface of a physical height
(§6.2.3 [`sec:hmsos-rooting`]). -/
noncomputable def rootingT1PeriodicMatching (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂) :
    PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂) := by
  let hs := rootingT1_surface_conditions n Θ₁ Θ₂ H hH
  exact periodicMatchingOfMonotoneSurface (diagonalLattice n Θ₁ Θ₂)
    (rootingT1Config H) hs.1 hs.2.1 (by
      intro t ht e
      obtain ⟨p, hp⟩ := ht
      rw [← hp]
      exact hs.2.2 p e)

/-- The torus matching reconstructed from the first sorting surface of a physical height
(§6.2.3 [`sec:hmsos-rooting`]). -/
noncomputable def rootingT1TorusTiling (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂) :
    TorusTiling n Θ₁ Θ₂ :=
  (physicalMatchingEquiv n Θ₁ Θ₂).symm (rootingT1PeriodicMatching n Θ₁ Θ₂ H hH)

theorem physicalMatchingEquiv_rootingT1TorusTiling (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂) :
    physicalMatchingEquiv n Θ₁ Θ₂ (rootingT1TorusTiling n Θ₁ Θ₂ H hH) =
      rootingT1PeriodicMatching n Θ₁ Θ₂ H hH := by
  exact Equiv.apply_symm_apply _ _

private theorem surfacePlaquetteImage_eq_blackMates (σ : ℤ × ℤ × ℤ → Bool)
    (hS : IsPerfectHoneycombMatching (surfacePlaquetteImage σ)) :
    surfacePlaquetteImage σ =
      Set.range (fun p : HexCoord =>
        (blackVertex p, surfaceMate (surfacePlaquetteImage σ) hS (blackVertex p))) := by
  have hcolors (e : HexVertex × HexVertex) (he : e ∈ surfacePlaquetteImage σ) :
      e.1.2 = true ∧ e.2.2 = false := by
    rcases he with ⟨q, rfl⟩
    rcases q with ⟨⟨c, i⟩, hq⟩
    fin_cases i <;>
      simp [surfacePlaquetteEdge, plaquetteEdge, blackVertex, whiteVertex]
  ext e
  constructor
  · intro he
    have hcolor := hcolors e he
    let v := blackVertex e.1.1
    have hv : v = e.1 := by
      change (e.1.1, true) = e.1
      exact Prod.ext rfl hcolor.1.symm
    have heq : surfaceEdgeAt (surfacePlaquetteImage σ) hS v = e :=
      ((Classical.choose_spec (hS.2 v)).2 e ⟨he, Or.inl hv⟩).symm
    have hmate : surfaceMate (surfacePlaquetteImage σ) hS v = e.2 := by
      unfold surfaceMate
      rw [heq]
      rw [hv]
      simp [surfaceOtherEndpoint]
    refine ⟨e.1.1, ?_⟩
    exact Prod.ext hv hmate
  · rintro ⟨p, rfl⟩
    let v := blackVertex p
    let e := surfaceEdgeAt (surfacePlaquetteImage σ) hS v
    have he := surfaceEdgeAt_spec (surfacePlaquetteImage σ) hS v
    have hc := hcolors e he.1
    have hv : v = e.1 := by
      rcases he.2 with hleft | hright
      · exact hleft
      · have hbad := congrArg (fun w : HexVertex => w.2) hright
        rw [hc.2] at hbad
        cases hbad
    have hm : surfaceMate (surfacePlaquetteImage σ) hS v = e.2 := by
      unfold surfaceMate
      change surfaceOtherEndpoint v e = e.2
      rw [hv]
      simp [surfaceOtherEndpoint]
    have hp : (v, surfaceMate (surfacePlaquetteImage σ) hS v) = e :=
      Prod.ext hv hm
    change (v, surfaceMate (surfacePlaquetteImage σ) hS v) ∈
      surfacePlaquetteImage σ
    rw [hp]
    exact he.1

/-- The periodic matching reconstructed from a physical first-sorting surface projects back to
the same lozenge tiling (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem rootingT1PeriodicMatching_surfaceImage (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂) :
    surfacePlaquetteImage
        (matchingSurface (rootingT1PeriodicMatching n Θ₁ Θ₂ H hH)) =
      surfacePlaquetteImage (rootingT1Config H) := by
  let σ := rootingT1Config H
  let hσ := rootingT1_surface_conditions n Θ₁ Θ₂ H hH
  let hS : IsPerfectHoneycombMatching (surfacePlaquetteImage σ) :=
    (monotoneSurface_isPerfectMatching σ hσ.1 hσ.2.1).2
  let P := rootingT1PeriodicMatching n Θ₁ Θ₂ H hH
  have hmate (v : HexVertex) : P.mate v =
      surfaceMate (surfacePlaquetteImage σ) hS v := by
    change lozengeNeighbor v
      (edgeOrientation v (surfaceMate (surfacePlaquetteImage σ) hS v)) = _
    exact lozengeNeighbor_eq_of_adj v _ (surfaceMate_adj _ hS v)
  rw [matchingSurface_image]
  rw [surfacePlaquetteImage_eq_blackMates σ hS]
  congr 1
  funext p
  exact congrArg (fun w : HexVertex => (blackVertex p, w)) (hmate (blackVertex p))

end TiltedIsing.Impl.Transfer

end
