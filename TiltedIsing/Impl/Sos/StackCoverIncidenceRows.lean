-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.StackCoverQuotientEnergy

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open Classical

noncomputable section

private theorem sosStackCover_innerReferenceHeight_antitone
    {n Θ₁ Θ₂ : ℕ+} {Mφ Ms : ℕ} {H : Cube → Bool}
    (φ : PeriodicMonotoneReference n Θ₁ Θ₂ Mφ)
    (hends : ∀ i : Fin 3, HasFiberEnds i φ.1) (s : InnerWallStack n Θ₁ Θ₂ Ms H) :
    Antitone (innerStackReferenceHeight φ.1 s) := by
  intro x y hxy
  rcases s.axis_cases with haxis | haxis
  · have hstep (k : ℤ) :
        charge (fiber 0 φ.1 (0, k + 1, s.fixedTransverse)) ≤
          charge (fiber 0 φ.1 (0, k, s.fixedTransverse)) := by
      apply charge_mono
      · exact hends 0 (0, k + 1, s.fixedTransverse)
      · exact hends 0 (0, k, s.fixedTransverse)
      · intro z
        have hm := φ.2.2.2.1 (z, k, s.fixedTransverse)
        simpa [AntitoneIn, stepCube, setCubeCoord, cubeCoord, fiber] using hm
    have hmono : Antitone (fun k : ℤ => charge (fiber 0 φ.1 (0, k, s.fixedTransverse))) :=
      antitone_int_of_succ_le (f := fun k : ℤ =>
        charge (fiber 0 φ.1 (0, k, s.fixedTransverse))) hstep
    simpa [innerStackReferenceHeight, haxis] using hmono hxy
  · have hstep (k : ℤ) :
        TiltedIsing.columnHeight φ.1 (s.fixedTransverse, k + 1) ≤
          TiltedIsing.columnHeight φ.1 (s.fixedTransverse, k) :=
        columnHeight_antitone_x2 φ.1 (hends 2) φ.2.2.2.1 s.fixedTransverse k
    have haxis0 : s.axis ≠ 0 := by
      intro heq
      have hbad : (2 : Fin 3) = 0 := haxis.symm.trans heq
      exact (by decide : (2 : Fin 3) ≠ 0) hbad
    have hmono : Antitone (fun k : ℤ =>
        TiltedIsing.columnHeight φ.1 (s.fixedTransverse, k)) :=
      antitone_int_of_succ_le (f := fun k : ℤ =>
        TiltedIsing.columnHeight φ.1 (s.fixedTransverse, k)) hstep
    simpa [innerStackReferenceHeight, haxis0] using hmono hxy
private theorem sosStackCover_finiteLevelSetInterval (f : ℤ → ℤ)
    (hanti : Antitone f) (a b c : ℤ) (hab : a ≤ b) :
    let F := (Finset.Icc a b).filter (fun x => f x = c)
    F = ∅ ∨ ∃ lo hi, lo ≤ hi ∧ F = Finset.Icc lo hi := by
  classical
  dsimp
  by_cases hne : ((Finset.Icc a b).filter (fun x => f x = c)).Nonempty
  · let F := (Finset.Icc a b).filter (fun x => f x = c)
    let lo := F.min' hne
    let hi := F.max' hne
    have hlo : lo ∈ F := Finset.min'_mem F hne
    have hhi : hi ∈ F := Finset.max'_mem F hne
    right
    refine ⟨lo, hi, Finset.min'_le F hi hhi, ?_⟩
    ext x
    constructor
    · intro hx
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le F x hx, Finset.le_max' F x hx⟩
    · intro hx
      have hxlo := (Finset.mem_Icc.mp hx).1
      have hxhi := (Finset.mem_Icc.mp hx).2
      have hleft : f x ≤ c := by simpa [(Finset.mem_filter.mp hlo).2] using hanti hxlo
      have hright : c ≤ f x := by simpa [(Finset.mem_filter.mp hhi).2] using hanti hxhi
      have hxab : x ∈ Finset.Icc a b := by
        have hloa := (Finset.mem_Icc.mp (Finset.mem_filter.mp hlo).1).1
        have hhib := (Finset.mem_Icc.mp (Finset.mem_filter.mp hhi).1).2
        exact Finset.mem_Icc.mpr ⟨le_trans hloa hxlo, le_trans hxhi hhib⟩
      exact Finset.mem_filter.mpr ⟨hxab, le_antisymm hleft hright⟩
  · left
    exact Finset.not_nonempty_iff_eq_empty.mp hne
private theorem sosStackCover_commonInnerFace_hasStraightRow
    {n Θ₁ Θ₂ : ℕ+} {Mφ Ms : ℕ} {H : Cube → Bool}
    (φ : PeriodicMonotoneReference n Θ₁ Θ₂ Mφ)
    (s : InnerWallStack n Θ₁ Θ₂ Ms H) (x₂ : ℤ)
    (hx : x₂ ∈ innerStackCommonFaces φ.1 s) :
    ∃ lo hi : ℤ, ∃ J : StraightRow,
      innerStackCommonFaces φ.1 s = Finset.Icc lo hi ∧
        J.tiles = innerStackDiagonalProjection s (innerStackCommonFaces φ.1 s) := by
  have hφ : IsMonotoneSurface φ.1 := φ.2.2
  by_cases hpositive : s.orientationPositive
  · have hends : ∀ i : Fin 3, HasFiberEnds i φ.1 :=
      fun i => hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ Mφ φ.1 φ.2.1 i
    have hcommon := innerStackCommonFaces_eq_heightLevel φ.1 s hpositive hφ hends
    have hanti := sosStackCover_innerReferenceHeight_antitone φ hends s
    have hset := sosStackCover_finiteLevelSetInterval (innerStackReferenceHeight φ.1 s) hanti
      s.firstX₂ s.lastX₂ s.normalLevel s.ordered
    rcases hset with hempty | ⟨lo, hi, hlohi, hinterval⟩
    · have hcempty : innerStackCommonFaces φ.1 s = ∅ := by
        rw [hcommon]
        exact hempty
      rw [hcempty] at hx
      simp at hx
    · have hc : innerStackCommonFaces φ.1 s = Finset.Icc lo hi := by
        rw [hcommon]
        exact hinterval
      refine ⟨lo, hi, innerStackStraightRow s lo hi, hc, ?_⟩
      rw [hc]
      exact (innerStackStraightProjectedRow_eq_tiles s lo hi hlohi).symm
  · rw [innerStackCommonFaces_eq_empty_of_negative φ.1 s hpositive hφ] at hx
    simp at hx

private theorem sosStackCover_distinctThresholds_between {x m₀ m₁ : ℤ}
    (hne : decide (x < m₀) ≠ decide (x < m₁)) :
    (m₀ < m₁ ∧ m₀ ≤ x ∧ x < m₁) ∨
      (m₁ < m₀ ∧ m₁ ≤ x ∧ x < m₀) := by
  rcases lt_trichotomy m₀ m₁ with hlt | heq | hgt
  · left
    refine ⟨hlt, ?_⟩
    constructor
    · by_contra hx
      have hx₀ : x < m₀ := by omega
      have hx₁ : x < m₁ := lt_trans hx₀ hlt
      exact hne (by simp [hx₀, hx₁])
    · by_contra hx
      have hx₀ : ¬ x < m₀ := by omega
      have hx₁ : ¬ x < m₁ := by omega
      exact hne (by simp [hx₀, hx₁])
  · subst m₁
    exact False.elim (hne rfl)
  · right
    refine ⟨hgt, ?_⟩
    constructor
    · by_contra hx
      have hx₁ : x < m₁ := by omega
      have hx₀ : x < m₀ := lt_trans hx₁ hgt
      exact hne (by simp [hx₀, hx₁])
    · by_contra hx
      have hx₁ : ¬ x < m₁ := by omega
      have hx₀ : ¬ x < m₀ := by omega
      exact hne (by simp [hx₀, hx₁])

/-- Each lifted inner wall face in a normal-`x₁` or normal-`x₃` slice belongs to the actual
common-face interval of the `InnerWallStack` between its adjacent `x₂`-sorting columns; the
interval theorem supplies its `StraightRow` (the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
theorem sosStackCoverInnerFace_hasHmsosStraightRow {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (g : Interface.HistoryInnerDefect h) (q : Interface.OrientedReferenceFace)
    (hq : q ∈ Interface.historyInnerFootprint h g ∩
      Interface.orientedReferenceFaces φ.1)
    (haxis : q.1.2 = 0 ∨ q.1.2 = 2) :
    ∃ M : ℕ, ∃ s : InnerWallStack n Θ₁ Θ₂ M h.intermediate,
      q.1.1.2.1 ∈ innerStackCommonFaces φ.1 s ∧
      innerStackFaceBase s q.1.1.2.1 = q.1.1 ∧
      s.axis = q.1.2 ∧
      (∀ y, h.intermediate (innerStackFaceBase s y) ≠
        h.intermediate (innerStackFaceBase s y + TiltedIsing.unitVec s.axis) →
        y ∈ Finset.Icc s.firstX₂ s.lastX₂) ∧
      ∃ lo hi : ℤ, ∃ J : StraightRow,
        innerStackCommonFaces φ.1 s = Finset.Icc lo hi ∧
          J.tiles = innerStackDiagonalProjection s (innerStackCommonFaces φ.1 s) := by
  classical
  obtain ⟨M, hM⟩ := h.intermediatePeriodic
  rcases q with ⟨⟨c, axis⟩, side⟩
  have hqH := hq.1
  have hqφ := hq.2
  change (⟨(c, axis), side⟩ : Interface.OrientedReferenceFace) ∈
    Interface.axisReferenceFootprint 1 h.intermediate
      (nbhd2 (axisSupportLift 1 g.1.support)) at hqH
  have hqHface : (⟨(c, axis), side⟩ : Interface.OrientedReferenceFace) ∈
      Interface.orientedReferenceFaces h.intermediate := hqH.1
  have hqHleft : h.intermediate c = side := hqHface.2
  have hqHedge : h.intermediate c ≠
      h.intermediate (c + TiltedIsing.unitVec axis) := hqHface.1
  have hqφleft : φ.1 c = side := hqφ.2
  have hqφedge : φ.1 c ≠ φ.1 (c + TiltedIsing.unitVec axis) := hqφ.1
  obtain ⟨Mφ, hMφ⟩ := φ.property
  let φref : PeriodicMonotoneReference n Θ₁ Θ₂ Mφ :=
    ⟨φ.1, hMφ, hφ⟩
  rcases haxis with haxis0 | haxis2
  · have haxis0' : axis = 0 := by simpa using haxis0
    subst axis
    let m₀ := innerColumnMagnetization h.intermediate (c.1, c.2.2)
    let m₁ := innerColumnMagnetization h.intermediate (c.1 + 1, c.2.2)
    have hgraph₀ := innerColumnMagnetization_graph n Θ₁ Θ₂ M h.intermediate
      h.intermediateHmsos hM c.1 c.2.1 c.2.2
    have hcoord : c + TiltedIsing.unitVec 0 =
        (c.1 + 1, c.2.1, c.2.2) := by
      ext <;> simp [TiltedIsing.unitVec]
    have hgraph₁ := innerColumnMagnetization_graph n Θ₁ Θ₂ M h.intermediate
      h.intermediateHmsos hM (c.1 + 1) c.2.1 c.2.2
    have hne : innerColumnMagnetization h.intermediate
        (innerStackColumnPair h.intermediate 0 (c.1 + 1) c.2.2).1 ≠
        innerColumnMagnetization h.intermediate
          (innerStackColumnPair h.intermediate 0 (c.1 + 1) c.2.2).2 := by
      intro heq
      have heq' : m₀ = m₁ := by simpa [m₀, m₁, innerStackColumnPair] using heq
      apply hqHedge
      rw [hgraph₀, hcoord, hgraph₁]
      have hmag : innerColumnMagnetization h.intermediate
          (c.1, c.2.2) = innerColumnMagnetization h.intermediate
            (c.1 + 1, c.2.2) := by simpa [m₀, m₁] using heq'
      rw [hmag]
    let s := innerWallStackOfHmsosEdge n Θ₁ Θ₂ M h.intermediate
      h.intermediateHmsos hM 0 (Or.inl rfl) (c.1 + 1) c.2.2 hne
    have hthreshold : decide (c.2.1 < m₀) ≠ decide (c.2.1 < m₁) := by
      intro heq
      apply hqHedge
      rw [hgraph₀, hcoord, hgraph₁, heq]
    have hbetween := sosStackCover_distinctThresholds_between hthreshold
    have hsrange : c.2.1 ∈ Finset.Icc s.firstX₂ s.lastX₂ := by
      rcases hbetween with ⟨hlt, hlo, hhi⟩ | ⟨hgt, hlo, hhi⟩
      · have hsends : s.firstX₂ = m₀ ∧ s.lastX₂ = m₁ - 1 := by
          simp [s, innerWallStackOfHmsosEdge, hlt, innerStackColumnPair, m₀, m₁]
        rw [hsends.1, hsends.2]
        exact Finset.mem_Icc.mpr ⟨hlo, by omega⟩
      · have hnot : ¬ m₀ < m₁ := by omega
        have hsends : s.firstX₂ = m₁ ∧ s.lastX₂ = m₀ - 1 := by
          simp [s, innerWallStackOfHmsosEdge, hnot, innerStackColumnPair, m₀, m₁]
        rw [hsends.1, hsends.2]
        exact Finset.mem_Icc.mpr ⟨hlo, by omega⟩
    have hsfields : s.axis = 0 ∧ s.normalLevel = c.1 + 1 ∧
        s.fixedTransverse = c.2.2 := by
      dsimp [s, innerWallStackOfHmsosEdge]
      split_ifs <;> simp
    rcases hsfields with ⟨hsaxis, hslevel, hsfixed⟩
    have hbase : innerStackFaceBase s c.2.1 = c := by
      change innerStackFaceBaseCoords s.axis s.normalLevel s.fixedTransverse c.2.1 = c
      rw [hsaxis, hslevel, hsfixed]
      simp [innerStackFaceBaseCoords, TiltedIsing.unitVec]
    have hrowMax : ∀ y, h.intermediate (innerStackFaceBase s y) ≠
        h.intermediate (innerStackFaceBase s y + TiltedIsing.unitVec s.axis) →
        y ∈ Finset.Icc s.firstX₂ s.lastX₂ := by
      intro y hy
      have hgraph₀y := innerColumnMagnetization_graph n Θ₁ Θ₂ M h.intermediate
        h.intermediateHmsos hM c.1 y c.2.2
      have hgraph₁y := innerColumnMagnetization_graph n Θ₁ Θ₂ M h.intermediate
        h.intermediateHmsos hM (c.1 + 1) y c.2.2
      have hy' : h.intermediate (c.1, y, c.2.2) ≠
          h.intermediate (c.1 + 1, y, c.2.2) := by
        simpa [innerStackFaceBase, innerStackFaceBaseCoords, hsaxis, hslevel,
          hsfixed, TiltedIsing.unitVec] using hy
      rw [hgraph₀y, hgraph₁y] at hy'
      have hthreshold' : decide (y < m₀) ≠ decide (y < m₁) := by
        simpa [m₀, m₁] using hy'
      rcases sosStackCover_distinctThresholds_between hthreshold' with
        ⟨hlt, hlo, hhi⟩ | ⟨hgt, hlo, hhi⟩
      · have hsends : s.firstX₂ = m₀ ∧ s.lastX₂ = m₁ - 1 := by
          simp [s, innerWallStackOfHmsosEdge, hlt, innerStackColumnPair, m₀, m₁]
        rw [hsends.1, hsends.2]
        exact Finset.mem_Icc.mpr ⟨hlo, by omega⟩
      · have hnot : ¬ m₀ < m₁ := by omega
        have hsends : s.firstX₂ = m₁ ∧ s.lastX₂ = m₀ - 1 := by
          simp [s, innerWallStackOfHmsosEdge, hnot, innerStackColumnPair, m₀, m₁]
        rw [hsends.1, hsends.2]
        exact Finset.mem_Icc.mpr ⟨hlo, by omega⟩
    have hqHright : h.intermediate (c + TiltedIsing.unitVec 0) = !side := by
      cases side <;> simp_all [hqHleft, hqHedge]
    have hqφright : φ.1 (c + TiltedIsing.unitVec 0) = !side := by
      cases side <;> simp_all [hqφleft, hqφedge]
    have hcommon : c.2.1 ∈ innerStackCommonFaces φ.1 s := by
      rw [innerStackCommonFaces, Finset.mem_filter]
      refine ⟨hsrange, ?_⟩
      change innerStackFaceBaseCoords s.axis s.normalLevel s.fixedTransverse c.2.1 = c at hbase
      rw [hbase]
      rw [hsaxis]
      exact ⟨by rw [hqHleft, hqφleft], by rw [hqHright, hqφright]⟩
    obtain ⟨lo, hi, J, hinterval, htiles⟩ :=
      sosStackCover_commonInnerFace_hasStraightRow φref s c.2.1 hcommon
    exact ⟨M, s, hcommon, by simpa using hbase, by simpa using hsaxis,
      hrowMax, lo, hi, J, hinterval, htiles⟩
  · have haxis2' : axis = 2 := by simpa using haxis2
    subst axis
    let m₀ := innerColumnMagnetization h.intermediate (c.1, c.2.2)
    let m₁ := innerColumnMagnetization h.intermediate (c.1, c.2.2 + 1)
    have hgraph₀ := innerColumnMagnetization_graph n Θ₁ Θ₂ M h.intermediate
      h.intermediateHmsos hM c.1 c.2.1 c.2.2
    have hcoord : c + TiltedIsing.unitVec 2 =
        (c.1, c.2.1, c.2.2 + 1) := by
      ext <;> simp [TiltedIsing.unitVec]
    have hgraph₁ := innerColumnMagnetization_graph n Θ₁ Θ₂ M h.intermediate
      h.intermediateHmsos hM c.1 c.2.1 (c.2.2 + 1)
    have hne : innerColumnMagnetization h.intermediate
        (innerStackColumnPair h.intermediate 2 (c.2.2 + 1) c.1).1 ≠
        innerColumnMagnetization h.intermediate
          (innerStackColumnPair h.intermediate 2 (c.2.2 + 1) c.1).2 := by
      intro heq
      have heq' : m₀ = m₁ := by simpa [m₀, m₁, innerStackColumnPair] using heq
      apply hqHedge
      rw [hgraph₀, hcoord, hgraph₁]
      have hmag : innerColumnMagnetization h.intermediate
          (c.1, c.2.2) = innerColumnMagnetization h.intermediate
            (c.1, c.2.2 + 1) := by simpa [m₀, m₁] using heq'
      rw [hmag]
    let s := innerWallStackOfHmsosEdge n Θ₁ Θ₂ M h.intermediate
      h.intermediateHmsos hM 2 (Or.inr rfl) (c.2.2 + 1) c.1 hne
    have hthreshold : decide (c.2.1 < m₀) ≠ decide (c.2.1 < m₁) := by
      intro heq
      apply hqHedge
      rw [hgraph₀, hcoord, hgraph₁, heq]
    have hbetween := sosStackCover_distinctThresholds_between hthreshold
    have hsrange : c.2.1 ∈ Finset.Icc s.firstX₂ s.lastX₂ := by
      rcases hbetween with ⟨hlt, hlo, hhi⟩ | ⟨hgt, hlo, hhi⟩
      · have hsends : s.firstX₂ = m₀ ∧ s.lastX₂ = m₁ - 1 := by
          simp [s, innerWallStackOfHmsosEdge, hlt, innerStackColumnPair, m₀, m₁]
        rw [hsends.1, hsends.2]
        exact Finset.mem_Icc.mpr ⟨hlo, by omega⟩
      · have hnot : ¬ m₀ < m₁ := by omega
        have hsends : s.firstX₂ = m₁ ∧ s.lastX₂ = m₀ - 1 := by
          simp [s, innerWallStackOfHmsosEdge, hnot, innerStackColumnPair, m₀, m₁]
        rw [hsends.1, hsends.2]
        exact Finset.mem_Icc.mpr ⟨hlo, by omega⟩
    have hsfields : s.axis = 2 ∧ s.normalLevel = c.2.2 + 1 ∧
        s.fixedTransverse = c.1 := by
      dsimp [s, innerWallStackOfHmsosEdge]
      split_ifs <;> simp
    rcases hsfields with ⟨hsaxis, hslevel, hsfixed⟩
    have hbase : innerStackFaceBase s c.2.1 = c := by
      change innerStackFaceBaseCoords s.axis s.normalLevel s.fixedTransverse c.2.1 = c
      rw [hsaxis, hslevel, hsfixed]
      simp [innerStackFaceBaseCoords, TiltedIsing.unitVec]
    have hrowMax : ∀ y, h.intermediate (innerStackFaceBase s y) ≠
        h.intermediate (innerStackFaceBase s y + TiltedIsing.unitVec s.axis) →
        y ∈ Finset.Icc s.firstX₂ s.lastX₂ := by
      intro y hy
      have hgraph₀y := innerColumnMagnetization_graph n Θ₁ Θ₂ M h.intermediate
        h.intermediateHmsos hM c.1 y c.2.2
      have hgraph₁y := innerColumnMagnetization_graph n Θ₁ Θ₂ M h.intermediate
        h.intermediateHmsos hM c.1 y (c.2.2 + 1)
      have hy' : h.intermediate (c.1, y, c.2.2) ≠
          h.intermediate (c.1, y, c.2.2 + 1) := by
        simpa [innerStackFaceBase, innerStackFaceBaseCoords, hsaxis, hslevel,
          hsfixed, TiltedIsing.unitVec] using hy
      rw [hgraph₀y, hgraph₁y] at hy'
      have hthreshold' : decide (y < m₀) ≠ decide (y < m₁) := by
        simpa [m₀, m₁] using hy'
      rcases sosStackCover_distinctThresholds_between hthreshold' with
        ⟨hlt, hlo, hhi⟩ | ⟨hgt, hlo, hhi⟩
      · have hsends : s.firstX₂ = m₀ ∧ s.lastX₂ = m₁ - 1 := by
          simp [s, innerWallStackOfHmsosEdge, hlt, innerStackColumnPair, m₀, m₁]
        rw [hsends.1, hsends.2]
        exact Finset.mem_Icc.mpr ⟨hlo, by omega⟩
      · have hnot : ¬ m₀ < m₁ := by omega
        have hsends : s.firstX₂ = m₁ ∧ s.lastX₂ = m₀ - 1 := by
          simp [s, innerWallStackOfHmsosEdge, hnot, innerStackColumnPair, m₀, m₁]
        rw [hsends.1, hsends.2]
        exact Finset.mem_Icc.mpr ⟨hlo, by omega⟩
    have hqHright : h.intermediate (c + TiltedIsing.unitVec 2) = !side := by
      cases side <;> simp_all [hqHleft, hqHedge]
    have hqφright : φ.1 (c + TiltedIsing.unitVec 2) = !side := by
      cases side <;> simp_all [hqφleft, hqφedge]
    have hcommon : c.2.1 ∈ innerStackCommonFaces φ.1 s := by
      rw [innerStackCommonFaces, Finset.mem_filter]
      refine ⟨hsrange, ?_⟩
      change innerStackFaceBaseCoords s.axis s.normalLevel s.fixedTransverse c.2.1 = c at hbase
      rw [hbase]
      rw [hsaxis]
      exact ⟨by rw [hqHleft, hqφleft], by rw [hqHright, hqφright]⟩
    obtain ⟨lo, hi, J, hinterval, htiles⟩ :=
      sosStackCover_commonInnerFace_hasStraightRow φref s c.2.1 hcommon
    exact ⟨M, s, hcommon, by simpa using hbase, by simpa using hsaxis,
      hrowMax, lo, hi, J, hinterval, htiles⟩

/-!
## `sosStackCoverInnerFace_hasHmsosStraightRow`

```lean
theorem sosStackCoverInnerFace_hasHmsosStraightRow {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (g : Interface.HistoryInnerDefect h) (q : Interface.OrientedReferenceFace)
    (hq : q ∈ Interface.historyInnerFootprint h g ∩
      Interface.orientedReferenceFaces φ.1)
    (haxis : q.1.2 = 0 ∨ q.1.2 = 2) :
    ∃ M : ℕ, ∃ s : InnerWallStack n Θ₁ Θ₂ M h.intermediate,
      q.1.1.2.1 ∈ innerStackCommonFaces φ.1 s ∧
      innerStackFaceBase s q.1.1.2.1 = q.1.1 ∧
      s.axis = q.1.2 ∧
      (∀ y, h.intermediate (innerStackFaceBase s y) ≠
        h.intermediate (innerStackFaceBase s y + TiltedIsing.unitVec s.axis) →
        y ∈ Finset.Icc s.firstX₂ s.lastX₂) ∧
      ∃ lo hi : ℤ, ∃ J : StraightRow,
        innerStackCommonFaces φ.1 s = Finset.Icc lo hi ∧
        J.tiles = innerStackDiagonalProjection s (innerStackCommonFaces φ.1 s)
```

* The carried data are `h`, `g`, and `q`; the statement uses the dual footprint membership `hq`.
* `haxis` restricts the face normal to the two inner wall orientations, `0` and `2`.
* The conclusion returns one actual `InnerWallStack`; its first clause puts the face's x₂ level
  among the common faces, and the next two clauses recover its base cube and normal.
* The universal clause bounds every wall disagreement of the chosen stack by its maximal x₂
  interval; the final existential clauses state that the common-face set is one interval whose
  diagonal projection is a `StraightRow`.

-/

end

end TiltedIsing.Impl.Sos
