-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.StackCoverIncidence

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open Classical

noncomputable section

/-- The quotient projection of the common-face row of one inner wall stack. -/
def sosStackCoverProjectedStackTiles {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) {M : ℕ}
    (s : InnerWallStack n Θ₁ Θ₂ M h.intermediate) :
    Set (SosStackCoverTile n Θ₁ Θ₂ φ) :=
  {t | ∃ y ∈ innerStackCommonFaces φ.1 s,
    t.1 = Interface.quotientOrientedFace
      (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
      ((innerStackFaceBase s y, s.axis), true)}

private theorem sosStackCover_rowBase_eq_of_planeEq
    {n Θ₁ Θ₂ : ℕ+} {M : ℕ} {H : Cube → Bool}
    (s : InnerWallStack n Θ₁ Θ₂ M H) (c : Cube) (y : ℤ)
    (hplane : axisPlanePoint 1 c = axisPlanePoint 1 (innerStackFaceBase s y)) :
    innerStackFaceBase s c.2.1 = c := by
  rcases s.axis_cases with haxis | haxis
  · rcases c with ⟨x₁, x₂, x₃⟩
    have h₁ := congrArg Prod.fst hplane
    have h₂ := congrArg Prod.snd hplane
    simp [axisPlanePoint, innerStackFaceBase, innerStackFaceBaseCoords, haxis] at h₁ h₂ ⊢
    simp_all
  · rcases c with ⟨x₁, x₂, x₃⟩
    have h₁ := congrArg Prod.fst hplane
    have h₂ := congrArg Prod.snd hplane
    simp [axisPlanePoint, innerStackFaceBase, innerStackFaceBaseCoords, haxis] at h₁ h₂ ⊢
    simp_all

private theorem sosStackCover_alignInnerPlane {n Θ₁ Θ₂ : ℕ+}
    {c d : Cube}
    (hslot : (QuotientAddGroup.mk (axisPlanePoint 1 c) : AxisSquareTorus n Θ₁ Θ₂ 1) =
      QuotientAddGroup.mk (axisPlanePoint 1 d)) :
    ∃ p : Square,
      axisPlanePoint 1 (c - physicalPeriods n Θ₁ Θ₂ p) = axisPlanePoint 1 d := by
  have hmem : axisPlanePoint 1 c - axisPlanePoint 1 d ∈
      (axisPeriodMap n Θ₁ Θ₂ 1).range := QuotientAddGroup.eq_iff_sub_mem.mp hslot
  rcases hmem with ⟨p, hp⟩
  refine ⟨p, ?_⟩
  have hperiod : axisPlanePoint 1 (physicalPeriods n Θ₁ Θ₂ p) =
      axisPlanePoint 1 c - axisPlanePoint 1 d := by
    change axisPeriodMap n Θ₁ Θ₂ 1 p = _ at hp
    simpa [axisPeriodMap, axisProjection] using hp
  calc
    axisPlanePoint 1 (c - physicalPeriods n Θ₁ Θ₂ p) =
        axisPlanePoint 1 c - axisPlanePoint 1 (physicalPeriods n Θ₁ Θ₂ p) := by
          simp [axisPlanePoint]
    _ = axisPlanePoint 1 c -
        (axisPlanePoint 1 c - axisPlanePoint 1 d) := by rw [hperiod]
    _ = axisPlanePoint 1 d := by abel

private theorem sosStackCover_orbit_eq_of_period
    {n Θ₁ Θ₂ : ℕ+} (c : Cube) (axis : Fin 3) (side : Bool) (p : Square) :
    Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        ((c - physicalPeriods n Θ₁ Θ₂ p, axis), side) =
      Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        ((c, axis), side) := by
  apply congrArg (fun x : PhysicalQuotientCarrier
      (tiltedTorusQuotientCarrier n Θ₁ Θ₂) => ((x, axis), side))
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  rw [Interface.interface_quotientPhysicalPeriods]
  refine ⟨-p, ?_⟩
  simp [physicalPeriods]
  <;> ring

private theorem sosStackCover_boolRight_eq_not {b x y : Bool}
    (hleft : x = b) (hcross : x ≠ y) : y = !b := by
  cases b <;> cases x <;> cases y <;> simp_all

private theorem sosStackCover_innerNormal_wall_of_kind_ne_zero (k : Fin 3)
    (hk : k ≠ 0) : sosInnerPieceNormal k = 0 ∨ sosInnerPieceNormal k = 2 := by
  fin_cases k <;> simp [sosInnerPieceNormal] at hk ⊢

/-- A nonempty inner wall normal-and-slot slice is exactly the quotient projection of one
actual `InnerWallStack` row. The chosen stack is shared by every face in the slice; its common
faces form one interval and project to the stated `StraightRow` (the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
theorem sosStackCoverInnerOccurrence_is_oneStraightRow {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (i : SosStackCoverActualInnerPieceIndex h C)
    (hkind : i.1.1.2.2 ≠ 0) :
    ∃ M : ℕ, ∃ s : InnerWallStack n Θ₁ Θ₂ M h.intermediate,
      ∃ lo hi : ℤ, ∃ J : StraightRow,
        innerStackCommonFaces φ.1 s = Finset.Icc lo hi ∧
        J.tiles = innerStackDiagonalProjection s (innerStackCommonFaces φ.1 s) ∧
        (sosStackCoverOccurrenceTiles (Sum.inr i.1) : Set
          (SosStackCoverTile n Θ₁ Θ₂ φ)) = sosStackCoverProjectedStackTiles h s := by
  classical
  let g : Interface.HistoryInnerDefect h := i.1.1.1
  let slot : AxisSquareTorus n Θ₁ Θ₂ 1 := i.1.1.2.1
  let kind : Fin 3 := i.1.1.2.2
  have hwall : sosInnerPieceNormal kind = 0 ∨ sosInnerPieceNormal kind = 2 :=
    sosStackCover_innerNormal_wall_of_kind_ne_zero kind hkind
  obtain ⟨t₀, ht₀⟩ := i.2
  rcases Finset.mem_filter.mp ht₀ with ⟨_, ⟨q₀, hq₀, hq₀t⟩⟩
  have hq₀' : q₀ ∈ Interface.historyInnerFootprint h g ∩
      Interface.orientedReferenceFaces φ.1 ∧
      q₀.1.2 = sosInnerPieceNormal kind ∧
      (QuotientAddGroup.mk (axisPlanePoint 1 q₀.1.1) :
        AxisSquareTorus n Θ₁ Θ₂ 1) = slot := by
    change (q₀ ∈ Interface.historyInnerFootprint h g ∩
      Interface.orientedReferenceFaces φ.1) ∧
      q₀.1.2 = sosInnerPieceNormal kind ∧
      (QuotientAddGroup.mk (axisPlanePoint 1 q₀.1.1) :
        AxisSquareTorus n Θ₁ Θ₂ 1) = slot at hq₀
    exact hq₀
  rcases hq₀' with ⟨hq₀faces, hq₀axis, hq₀slot⟩
  have hq₀wall : q₀.1.2 = 0 ∨ q₀.1.2 = 2 := by
    rw [hq₀axis]
    exact hwall
  obtain ⟨M, s, hcommon₀, hbase₀, hsaxis₀, hrowMax, lo, hi, J,
      hinterval, htiles⟩ :=
    sosStackCoverInnerFace_hasHmsosStraightRow h g q₀ hq₀faces hq₀wall
  have hq₀positive := Interface.orientedReferenceFace_positive_of_monotone
    φ.1 hφ q₀ hq₀faces.2
  have hq₀side : q₀.2 = true := hq₀positive.1
  have hq₀Hleft : h.intermediate q₀.1.1 = q₀.2 := hq₀faces.1.1.2
  have hx₀ : q₀.1.1.2.1 ∈ Finset.Icc s.firstX₂ s.lastX₂ :=
    (Finset.mem_filter.mp hcommon₀).1
  have hwall₀ := s.wallFaces q₀.1.1.2.1 hx₀
  have hspositive : s.orientationPositive = true := by
    have hleft : h.intermediate (innerStackFaceBase s q₀.1.1.2.1) =
        s.orientationPositive := by
      simpa [innerStackFaceBase] using hwall₀.1
    rw [hbase₀] at hleft
    exact (hleft.symm.trans hq₀Hleft).trans hq₀side
  have haxisCases : s.axis = 0 ∨ s.axis = 2 := by
    simpa [hsaxis₀] using hq₀wall
  have hplaneRow (y : ℤ) :
      axisPlanePoint 1 (innerStackFaceBase s y) = axisPlanePoint 1 q₀.1.1 := by
    calc
      axisPlanePoint 1 (innerStackFaceBase s y) =
          axisPlanePoint 1 (innerStackFaceBase s q₀.1.1.2.1) := by
            rcases haxisCases with h0 | h2
            · simp [axisPlanePoint, innerStackFaceBase, innerStackFaceBaseCoords, h0]
            · simp [axisPlanePoint, innerStackFaceBase, innerStackFaceBaseCoords, h2]
      _ = axisPlanePoint 1 q₀.1.1 := congrArg (axisPlanePoint 1) hbase₀
  have hplaneEnd (y : ℤ) :
      axisPlanePoint 1 (innerStackFaceBase s y + TiltedIsing.unitVec s.axis) =
        axisPlanePoint 1 (q₀.1.1 + TiltedIsing.unitVec q₀.1.2) := by
    calc
      axisPlanePoint 1 (innerStackFaceBase s y + TiltedIsing.unitVec s.axis) =
          axisPlanePoint 1 (innerStackFaceBase s y) +
            axisPlanePoint 1 (TiltedIsing.unitVec s.axis) :=
              (axisProjection 1).map_add _ _
      _ = axisPlanePoint 1 q₀.1.1 +
            axisPlanePoint 1 (TiltedIsing.unitVec q₀.1.2) := by rw [hplaneRow y, hsaxis₀]
      _ = axisPlanePoint 1 (q₀.1.1 + TiltedIsing.unitVec q₀.1.2) :=
        (axisProjection 1).map_add _ _ |>.symm
  have hfoot₀ := hq₀faces.1
  change q₀ ∈ Interface.axisReferenceFootprint 1 h.intermediate
      (nbhd2 (axisSupportLift 1 g.1.support)) at hfoot₀
  have hNbase : ∀ y, axisPlanePoint 1 (innerStackFaceBase s y) ∈
      nbhd2 (axisSupportLift 1 g.1.support) := by
    intro y
    rw [hplaneRow y]
    exact hfoot₀.2.1
  have hNend : ∀ y, axisPlanePoint 1
      (innerStackFaceBase s y + TiltedIsing.unitVec s.axis) ∈
      nbhd2 (axisSupportLift 1 g.1.support) := by
    intro y
    rw [hplaneEnd y]
    exact hfoot₀.2.2

  have hrowFace (y : ℤ) (hy : y ∈ innerStackCommonFaces φ.1 s) :
      ((innerStackFaceBase s y, s.axis), true) ∈
        sosStackCoverOccurrenceFaces (Sum.inr i.1) := by
    have hy' := Finset.mem_filter.mp hy
    have hwall := s.wallFaces y hy'.1
    have hHleft : h.intermediate (innerStackFaceBase s y) = true := by
      simpa [innerStackFaceBase, hspositive] using hwall.1
    have hHright : h.intermediate
        (innerStackFaceBase s y + TiltedIsing.unitVec s.axis) = false := by
      simpa [innerStackFaceBase, hspositive] using hwall.2
    have hEqLeft : h.intermediate (innerStackFaceBase s y) =
        φ.1 (innerStackFaceBase s y) := by
      simpa [innerStackFaceBase] using hy'.2.1
    have hEqRight : h.intermediate
        (innerStackFaceBase s y + TiltedIsing.unitVec s.axis) =
        φ.1 (innerStackFaceBase s y + TiltedIsing.unitVec s.axis) := by
      simpa [innerStackFaceBase] using hy'.2.2
    have hφleft : φ.1 (innerStackFaceBase s y) = true := by
      rw [hHleft] at hEqLeft
      exact hEqLeft.symm
    have hφright : φ.1
        (innerStackFaceBase s y + TiltedIsing.unitVec s.axis) = false := by
      rw [hHright] at hEqRight
      exact hEqRight.symm
    have hHface : ((innerStackFaceBase s y, s.axis), true) ∈
        Interface.orientedReferenceFaces h.intermediate := by
      refine ⟨?_, hHleft⟩
      change h.intermediate (innerStackFaceBase s y) ≠
        h.intermediate (innerStackFaceBase s y + TiltedIsing.unitVec s.axis)
      rw [hHleft, hHright]
      decide
    have hφface : ((innerStackFaceBase s y, s.axis), true) ∈
        Interface.orientedReferenceFaces φ.1 := by
      refine ⟨?_, hφleft⟩
      change φ.1 (innerStackFaceBase s y) ≠
        φ.1 (innerStackFaceBase s y + TiltedIsing.unitVec s.axis)
      rw [hφleft, hφright]
      decide
    have hfoot : ((innerStackFaceBase s y, s.axis), true) ∈
        Interface.historyInnerFootprint h g := by
      change ((innerStackFaceBase s y, s.axis), true) ∈
        Interface.axisReferenceFootprint 1 h.intermediate
          (nbhd2 (axisSupportLift 1 g.1.support))
      exact ⟨hHface, hNbase y, hNend y⟩
    have hnormal : s.axis = sosInnerPieceNormal kind :=
      hsaxis₀.trans hq₀axis
    have hslotRow :
        (QuotientAddGroup.mk (axisPlanePoint 1 (innerStackFaceBase s y)) :
          AxisSquareTorus n Θ₁ Θ₂ 1) = slot := by
      rw [hplaneRow y]
      exact hq₀slot
    change (((innerStackFaceBase s y, s.axis), true) ∈
        Interface.historyInnerFootprint h g ∩
          Interface.orientedReferenceFaces φ.1) ∧
      s.axis = sosInnerPieceNormal kind ∧
      (QuotientAddGroup.mk (axisPlanePoint 1 (innerStackFaceBase s y)) :
        AxisSquareTorus n Θ₁ Θ₂ 1) = slot
    exact ⟨⟨hfoot, hφface⟩, hnormal, hslotRow⟩

  refine ⟨M, s, lo, hi, J, hinterval, htiles, ?_⟩
  apply Set.ext
  intro t
  change t ∈ (sosStackCoverOccurrenceTiles (Sum.inr i.1) :
      Set (SosStackCoverTile n Θ₁ Θ₂ φ)) ↔
    t ∈ sosStackCoverProjectedStackTiles h s
  constructor
  · intro ht
    rcases Finset.mem_filter.mp ht with ⟨_, ⟨q, hq, hqt⟩⟩
    have hq' : q ∈ Interface.historyInnerFootprint h g ∩
        Interface.orientedReferenceFaces φ.1 ∧
        q.1.2 = sosInnerPieceNormal kind ∧
        (QuotientAddGroup.mk (axisPlanePoint 1 q.1.1) :
          AxisSquareTorus n Θ₁ Θ₂ 1) = slot := by
      change (q ∈ Interface.historyInnerFootprint h g ∩
          Interface.orientedReferenceFaces φ.1) ∧
        q.1.2 = sosInnerPieceNormal kind ∧
        (QuotientAddGroup.mk (axisPlanePoint 1 q.1.1) :
          AxisSquareTorus n Θ₁ Θ₂ 1) = slot at hq
      exact hq
    rcases hq' with ⟨hqfaces, hqaxis, hqslot⟩
    have hslots :
        (QuotientAddGroup.mk (axisPlanePoint 1 q.1.1) : AxisSquareTorus n Θ₁ Θ₂ 1) =
          QuotientAddGroup.mk (axisPlanePoint 1 q₀.1.1) := hqslot.trans hq₀slot.symm
    obtain ⟨p, hplane⟩ := sosStackCover_alignInnerPlane hslots
    let c' := q.1.1 - physicalPeriods n Θ₁ Θ₂ p
    have hplane' : axisPlanePoint 1 c' =
        axisPlanePoint 1 (innerStackFaceBase s q₀.1.1.2.1) := by
      calc
        axisPlanePoint 1 c' = axisPlanePoint 1 q₀.1.1 := hplane
        _ = axisPlanePoint 1 (innerStackFaceBase s q₀.1.1.2.1) := by
          rw [hbase₀]
    have hbaseRow : innerStackFaceBase s c'.2.1 = c' :=
      sosStackCover_rowBase_eq_of_planeEq s c' q₀.1.1.2.1
        (hplane'.trans (by rw [hbase₀]))
    have hsqAxis : s.axis = q.1.2 :=
      hsaxis₀.trans (hq₀axis.trans hqaxis.symm)
    obtain ⟨Mφ, hMφ⟩ := φ.property
    have hperiodH := tiltedConfigs_periodic_physicalPeriod h.intermediatePeriodic.choose_spec p
    have hperiodφ := tiltedConfigs_periodic_physicalPeriod hMφ p
    have hplus : c' + physicalPeriods n Θ₁ Θ₂ p = q.1.1 := by
      dsimp [c']
      abel
    have hHbase : h.intermediate c' = h.intermediate q.1.1 := by
      have h := hperiodH c'
      rw [hplus] at h
      exact h.symm
    have hφbase : φ.1 c' = φ.1 q.1.1 := by
      have h := hperiodφ c'
      rw [hplus] at h
      exact h.symm
    have hHright : h.intermediate (c' + TiltedIsing.unitVec q.1.2) =
        h.intermediate (q.1.1 + TiltedIsing.unitVec q.1.2) := by
      have h := hperiodH (c' + TiltedIsing.unitVec q.1.2)
      have hplus' : c' + TiltedIsing.unitVec q.1.2 +
          physicalPeriods n Θ₁ Θ₂ p = q.1.1 + TiltedIsing.unitVec q.1.2 := by
        calc
          c' + TiltedIsing.unitVec q.1.2 + physicalPeriods n Θ₁ Θ₂ p =
              c' + physicalPeriods n Θ₁ Θ₂ p + TiltedIsing.unitVec q.1.2 := by abel
          _ = q.1.1 + TiltedIsing.unitVec q.1.2 := by rw [hplus]
      rw [hplus'] at h
      exact h.symm
    have hφright : φ.1 (c' + TiltedIsing.unitVec q.1.2) =
        φ.1 (q.1.1 + TiltedIsing.unitVec q.1.2) := by
      have h := hperiodφ (c' + TiltedIsing.unitVec q.1.2)
      have hplus' : c' + TiltedIsing.unitVec q.1.2 +
          physicalPeriods n Θ₁ Θ₂ p = q.1.1 + TiltedIsing.unitVec q.1.2 := by
        calc
          c' + TiltedIsing.unitVec q.1.2 + physicalPeriods n Θ₁ Θ₂ p =
              c' + physicalPeriods n Θ₁ Θ₂ p + TiltedIsing.unitVec q.1.2 := by abel
          _ = q.1.1 + TiltedIsing.unitVec q.1.2 := by rw [hplus]
      rw [hplus'] at h
      exact h.symm
    have hHfoot := hqfaces.1
    have hHface := hHfoot.1
    have hφface := hqfaces.2
    change h.intermediate q.1.1 ≠
        h.intermediate (q.1.1 + TiltedIsing.unitVec q.1.2) ∧
      h.intermediate q.1.1 = q.2 at hHface
    change φ.1 q.1.1 ≠ φ.1 (q.1.1 + TiltedIsing.unitVec q.1.2) ∧
      φ.1 q.1.1 = q.2 at hφface
    have hHleft' : h.intermediate c' = q.2 := hHbase.trans hHface.2
    have hφleft' : φ.1 c' = q.2 := hφbase.trans hφface.2
    have hHedge' : h.intermediate c' ≠
        h.intermediate (c' + TiltedIsing.unitVec s.axis) := by
      rw [hsqAxis, hHbase, hHright]
      exact hHface.1
    have hyRange : c'.2.1 ∈ Finset.Icc s.firstX₂ s.lastX₂ :=
      hrowMax c'.2.1 (by simpa [hbaseRow] using hHedge')
    have hyCommon : c'.2.1 ∈ innerStackCommonFaces φ.1 s := by
      rw [innerStackCommonFaces, Finset.mem_filter]
      refine ⟨hyRange, ?_⟩
      change h.intermediate (innerStackFaceBase s c'.2.1) =
          φ.1 (innerStackFaceBase s c'.2.1) ∧
        h.intermediate (innerStackFaceBase s c'.2.1 + TiltedIsing.unitVec s.axis) =
          φ.1 (innerStackFaceBase s c'.2.1 + TiltedIsing.unitVec s.axis)
      rw [hbaseRow, hsqAxis]
      have hRightAtQ : h.intermediate
          (q.1.1 + TiltedIsing.unitVec q.1.2) = φ.1
          (q.1.1 + TiltedIsing.unitVec q.1.2) := by
        have hHr : h.intermediate
            (q.1.1 + TiltedIsing.unitVec q.1.2) = !q.2 :=
          sosStackCover_boolRight_eq_not hHface.2 hHface.1
        have hφr : φ.1 (q.1.1 + TiltedIsing.unitVec q.1.2) = !q.2 :=
          sosStackCover_boolRight_eq_not hφface.2 hφface.1
        rw [hHr, hφr]
      exact ⟨hHleft'.trans hφleft'.symm,
        (hHright.trans hRightAtQ).trans hφright.symm⟩
    have horbit :
        Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
          ((c', q.1.2), q.2) =
        Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q := by
      simpa [c'] using sosStackCover_orbit_eq_of_period
        (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) q.1.1 q.1.2 q.2 p
    have hqpositive := Interface.orientedReferenceFace_positive_of_monotone
      φ.1 hφ q hqfaces.2
    have hqside : q.2 = true := hqpositive.1
    have hrowOrbit :
        Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
          ((innerStackFaceBase s c'.2.1, s.axis), true) =
        Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q := by
      rw [hbaseRow, hsqAxis]
      simpa [hqside] using horbit
    exact ⟨c'.2.1, hyCommon, hqt.symm.trans hrowOrbit.symm⟩
  · rintro ⟨y, hy, htile⟩
    have hqmem := hrowFace y hy
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    refine ⟨((innerStackFaceBase s y, s.axis), true), hqmem, ?_⟩
    change Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
      ((innerStackFaceBase s y, s.axis), true) = t.1
    exact htile.symm

/-!
## `sosStackCoverInnerOccurrence_is_oneStraightRow`

```lean
theorem sosStackCoverInnerOccurrence_is_oneStraightRow {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (i : SosStackCoverActualInnerPieceIndex h C)
    (hkind : i.1.1.2.2 ≠ 0) :
    ∃ M : ℕ, ∃ s : InnerWallStack n Θ₁ Θ₂ M h.intermediate,
      ∃ lo hi : ℤ, ∃ J : StraightRow,
        innerStackCommonFaces φ.1 s = Finset.Icc lo hi ∧
        J.tiles = innerStackDiagonalProjection s (innerStackCommonFaces φ.1 s) ∧
        (sosStackCoverOccurrenceTiles (Sum.inr i.1) : Set
          (SosStackCoverTile n Θ₁ Θ₂ φ)) = sosStackCoverProjectedStackTiles h s
```

* `h` is the carried two-step history; it appears as the first explicit argument.
* `C` is the connected component of `historyOverlapGraph h`; it appears second.
* `i` is a nonempty actual inner normal-and-slot occurrence; it appears third.
* `hkind` excludes kind zero, the inner singleton case; it is the sole wall-slice restriction.
* The existential `M` and `s` return one actual `InnerWallStack` on `h.intermediate`.
* `lo`, `hi`, and `J` witness the interval of common faces and its `StraightRow` projection.
* The three conclusion clauses state interval equality, the diagonal projection equality, and
  equality of the occurrence's quotient tiles with the row's quotient projection, respectively.

-/

end

end TiltedIsing.Impl.Sos
