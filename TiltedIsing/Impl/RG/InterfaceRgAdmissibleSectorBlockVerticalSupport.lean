-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockColumns
import TiltedIsing.Impl.Interface.HistoryFootprintWellDefined

/-! # Transverse relations of copied vertical defects -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

private theorem sqStarAdj_add_right (x y t : Square) :
    SqStarAdj (x + t) (y + t) ↔ SqStarAdj x y := by
  simp [SqStarAdj, Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub]

/-- Two shifted cubes have the same transverse orbit exactly when a period aligns their columns. -/
theorem axisQuotient_eq_iff {L : Type} [AddCommGroup L] (G : L →+ Cube)
    (i : Fin 3) (x y a : Cube) :
    (QuotientAddGroup.mk (axisProjection i (x - a)) : CylAxisSquareTorus G i) =
      QuotientAddGroup.mk (axisProjection i (y - a)) ↔
      ∃ d : L, axisProjection i (y + G d) = axisProjection i x := by
  rw [QuotientAddGroup.eq_iff_sub_mem]
  change (∃ d : L, axisProjection i (G d) = axisProjection i (x - a) - axisProjection i (y - a)) ↔ _
  simp only [map_add, map_sub]
  apply exists_congr
  intro d
  constructor
  · intro h
    rw [h]
    abel
  · intro h
    rw [← h]
    abel

/-- Star adjacency on the transverse quotient is witnessed by a period on either lift. -/
theorem axisQuotient_adj_iff {L : Type} [AddCommGroup L] (G : L →+ Cube)
    (i : Fin 3) (x y a : Cube) :
    CylAxisQuotientSqStarAdj G i (QuotientAddGroup.mk (axisProjection i (x - a)))
      (QuotientAddGroup.mk (axisProjection i (y - a))) ↔
      ∃ d : L, SqStarAdj (axisProjection i x) (axisProjection i (y + G d)) := by
  constructor
  · rintro ⟨u, v, hu, hv, huv⟩
    obtain ⟨d, hd⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hu
    obtain ⟨e, he⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hv
    change axisProjection i (G d) = u - axisProjection i (x - a) at hd
    change axisProjection i (G e) = v - axisProjection i (y - a) at he
    refine ⟨e - d, (sqStarAdj_add_right _ _ (axisProjection i (G d) - axisProjection i a)).mp ?_⟩
    convert huv using 1
    · rw [hd, map_sub]; abel
    · rw [map_sub, map_add, map_sub, hd, he, map_sub]
      abel
  · rintro ⟨d, hd⟩
    refine ⟨axisProjection i (x - a), axisProjection i (y + G d - a), rfl, ?_, ?_⟩
    · apply QuotientAddGroup.eq_iff_sub_mem.mpr
      refine ⟨d, ?_⟩
      change axisProjection i (G d) = axisProjection i (y + G d - a) - axisProjection i (y - a)
      simp only [map_add, map_sub]
      abel
    · rw [map_sub, map_sub]
      simpa only [sub_eq_add_neg] using
        (sqStarAdj_add_right _ _ (-axisProjection i a)).mpr hd

private theorem verticalQuotient_eq_iff {L : Type} [AddCommGroup L] (G : L →+ Cube)
    (x y a : Cube) :
    (QuotientAddGroup.mk (squareOfCube (x - a)) : CylAxisSquareTorus G 2) =
      QuotientAddGroup.mk (squareOfCube (y - a)) ↔
      ∃ d : L, squareOfCube (y + G d) = squareOfCube x :=
  axisQuotient_eq_iff G 2 x y a

private theorem verticalQuotient_adj_iff {L : Type} [AddCommGroup L] (G : L →+ Cube)
    (x y a : Cube) :
    CylAxisQuotientSqStarAdj G 2 (QuotientAddGroup.mk (squareOfCube (x - a)))
      (QuotientAddGroup.mk (squareOfCube (y - a))) ↔
      ∃ d : L, SqStarAdj (squareOfCube x) (squareOfCube (y + G d)) :=
  axisQuotient_adj_iff G 2 x y a

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- The two quotient maps induce the same equalities and star adjacencies
on the anchored changed columns of an actual third-stage block
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). The two diagonal origins can be chosen independently. -/
theorem auxiliaryNormalizedBlock_thirdSupport_quotientRelations
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    (N : PeriodicHoneycombMatching Λ) (hN : P.ContainedIn N)
    {x y : Cube} (hx : IsWCube (P.liftComponent root) x) (hy : IsWCube (P.liftComponent root) y)
    (hxChange : B.val.history.interface x ≠ B.val.history.lower.finalSurface x)
    (hyChange : B.val.history.interface y ≠ B.val.history.lower.finalSurface y)
    (a b : Cube) :
    let G := matchingPeriodHom (S₀).planeMatching
    let G' := matchingPeriodHom N
    let q (z : Cube) : CylAxisSquareTorus G 2 := QuotientAddGroup.mk (squareOfCube (z - a))
    let q' (z : Cube) : CylAxisSquareTorus G' 2 := QuotientAddGroup.mk (squareOfCube (z - b))
    (q x = q y ↔ q' x = q' y) ∧
    (CylAxisQuotientSqStarAdj G 2 (q x) (q y) ↔
      CylAxisQuotientSqStarAdj G' 2 (q' x) (q' y)) := by
  dsimp only
  rw [verticalQuotient_eq_iff, verticalQuotient_eq_iff,
    verticalQuotient_adj_iff, verticalQuotient_adj_iff]
  let G := matchingPeriodHom (S₀).planeMatching
  let G' := matchingPeriodHom N
  have hperiod (d : Λ) (v : Square) (hv : v ∈ nbhd2 {squareOfCube x}) :
      squareOfCube (y + G d) = v ↔ squareOfCube (y + G' d) = v := by
    constructor
    · intro hd
      obtain ⟨hstab, _⟩ := auxiliaryNormalizedBlock_thirdColumnCollar_period_eq U s B P hP root
        hM hW (S₀).planeMatching hM hx hy hxChange hyChange v hv d hd
      rw [← periodMapStabilizer P hP (S₀).planeMatching N hM hN root ⟨d, hstab⟩]
      exact hd
    · intro hd
      obtain ⟨_, he⟩ := auxiliaryNormalizedBlock_thirdColumnCollar_period_eq U s B P hP root
        hM hW N hN hx hy hxChange hyChange v hv d hd
      rw [he]
      exact hd
  have hself : squareOfCube x ∈ nbhd2 {squareOfCube x} :=
    mem_nbhd2_of_sqStarDist_le (a := squareOfCube x) (by simp) (by simp [sqStarDist_eq_supDist])
  have hnear (v : Square) (h : SqStarAdj (squareOfCube x) v) : v ∈ nbhd2 {squareOfCube x} := by
    apply mem_nbhd2_of_sqStarDist_le (a := squareOfCube x) (by simp)
    rw [sqStarDist_eq_supDist]
    have he₁ : v.1 - (squareOfCube x).1 = -((squareOfCube x).1 - v.1) := by abel
    have he₂ : v.2 - (squareOfCube x).2 = -((squareOfCube x).2 - v.2) := by abel
    rw [he₁, he₂, Int.natAbs_neg, Int.natAbs_neg, h.2]
    decide
  refine ⟨exists_congr (fun d => hperiod d _ hself), ?_⟩
  apply exists_congr
  intro d
  constructor
  · intro hd
    have he : squareOfCube (y + G' d) = squareOfCube (y + G d) :=
      (hperiod d (squareOfCube (y + G d)) (hnear _ hd)).mp rfl
    rwa [he]
  · intro hd
    have he : squareOfCube (y + G d) = squareOfCube (y + G' d) :=
      (hperiod d (squareOfCube (y + G' d)) (hnear _ hd)).mpr rfl
    rwa [he]

end TiltedIsing.Impl.RG
