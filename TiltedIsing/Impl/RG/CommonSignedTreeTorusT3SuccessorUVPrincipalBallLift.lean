-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionMatchedPhysicalSection
public import TiltedIsing.Impl.RG.TorusFirstTreesActualChartBudgets
public import TiltedIsing.Impl.RG.TorusFirstTreesCombinedRootMass
public import TiltedIsing.Impl.RG.TorusEntropyPatchesPlanarPattern
public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusTranslation
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitGeometry
import Mathlib.Tactic

/-! # The root-ball criterion on patterns, independent of the chart

The principal patch price needs the patch stencil only through the `o`-lifts of the classes of the
selected sites: if two selected sites of a chart are planar neighbours, then their `o`-lifts are
planar neighbours. This holds whenever every vertex of the pattern has its `o`-lift in the open
ball of radius a quarter of the systole around the root and the systole exceeds `2`, whatever the
cut-open cell of the chart is. In particular no chart has to be translated into the ball.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- Triangle inequality for the Euclidean momentum norm. -/
theorem uvMomentumNorm_add_le (a b : ℝ × ℝ) :
    momentumNorm (a + b) ≤ momentumNorm a + momentumNorm b := by
  unfold momentumNorm
  have h1 := Real.sq_sqrt (add_nonneg (sq_nonneg a.1) (sq_nonneg a.2))
  have h2 := Real.sq_sqrt (add_nonneg (sq_nonneg b.1) (sq_nonneg b.2))
  have hcs : a.1 * b.1 + a.2 * b.2 ≤
      Real.sqrt (a.1 ^ 2 + a.2 ^ 2) * Real.sqrt (b.1 ^ 2 + b.2 ^ 2) := by
    rw [← Real.sqrt_mul (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith [sq_nonneg (a.1 * b.2 - a.2 * b.1)]
  rw [Real.sqrt_le_left (by positivity)]
  simp only [Prod.fst_add, Prod.snd_add]
  nlinarith [Real.sqrt_nonneg (a.1 ^ 2 + a.2 ^ 2), Real.sqrt_nonneg (b.1 ^ 2 + b.2 ^ 2)]

theorem uvMomentumNorm_neg (a : ℝ × ℝ) : momentumNorm (-a) = momentumNorm a := by
  simp [momentumNorm]

/-- The honeycomb offsets have momentum norm at most `1`. -/
theorem uvHoneycombOffset_norm_le (r : Fin 3) :
    momentumNorm (rgIntegerDisplacement (honeycombOffset r)) ≤ 1 := by
  fin_cases r <;> simp [honeycombOffset, rgIntegerDisplacement, momentumNorm]

/-- A period shorter than the systole vanishes. -/
theorem uvPeriod_eq_zero_of_norm_lt (T : RGTorusShape) {z : HexCoord}
    (hz : z ∈ rgPeriodLattice T.basis)
    (h : momentumNorm (rgIntegerDisplacement z) < vacuumTreeSystole T) : z = 0 := by
  by_contra hne
  have := (vacuumTreeSystole_spec T).2 ⟨z, hz⟩ (fun h0 => hne (congrArg Subtype.val h0))
  exact absurd h (not_lt.mpr this)

/-- Two classes joined by a honeycomb offset, both lifted by `o` into the quarter-systole ball
around `root`, have `o`-lifts joined by the same offset, as soon as the offset is shorter than
half the systole. -/
theorem uvPrincipalBallLift_adj {T : RGTorusShape} (o : X[T] → HexCoord)
    (ho : ∀ q, (o q : X[T]) = q) (root : HexCoord) (r : Fin 3)
    (hsys : momentumNorm (rgIntegerDisplacement (honeycombOffset r)) < vacuumTreeSystole T / 2)
    {u u' : X[T]} (huu : u' = u + ((honeycombOffset r : HexCoord) : X[T]))
    (hu : momentumNorm (rgIntegerDisplacement (o u - root)) < vacuumTreeSystole T / 4)
    (hu' : momentumNorm (rgIntegerDisplacement (o u' - root)) < vacuumTreeSystole T / 4) :
    o u' = o u + honeycombOffset r := by
  have hz : o u' - (o u + honeycombOffset r) ∈ rgPeriodLattice T.basis := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, ho, ho,
      huu]
    abel
  have heq : rgIntegerDisplacement (o u' - (o u + honeycombOffset r)) =
      rgIntegerDisplacement (o u' - root) + -rgIntegerDisplacement (o u - root) +
        -rgIntegerDisplacement (honeycombOffset r) := by
    simp only [rgIntegerDisplacement_sub', rgIntegerDisplacement_add']
    abel
  have hlt : momentumNorm (rgIntegerDisplacement (o u' - (o u + honeycombOffset r))) <
      vacuumTreeSystole T := by
    rw [heq]
    calc momentumNorm (rgIntegerDisplacement (o u' - root) + -rgIntegerDisplacement (o u - root) +
          -rgIntegerDisplacement (honeycombOffset r))
        ≤ momentumNorm (rgIntegerDisplacement (o u' - root) +
            -rgIntegerDisplacement (o u - root)) +
          momentumNorm (-rgIntegerDisplacement (honeycombOffset r)) := uvMomentumNorm_add_le _ _
      _ ≤ (momentumNorm (rgIntegerDisplacement (o u' - root)) +
            momentumNorm (-rgIntegerDisplacement (o u - root))) +
          momentumNorm (-rgIntegerDisplacement (honeycombOffset r)) := by
        gcongr
        exact uvMomentumNorm_add_le _ _
      _ < vacuumTreeSystole T := by
        rw [uvMomentumNorm_neg, uvMomentumNorm_neg]
        linarith
  exact sub_eq_zero.mp (uvPeriod_eq_zero_of_norm_lt T hz hlt)

/-- Every vertex of the quotient pattern has its `o`-lift in the open ball of radius a quarter of
the systole around the root. -/
@[expose] def UVPatternInBall {T : RGTorusShape} (o : X[T] → HexCoord) (root : HexCoord)
    (P : RGTorusPattern T) : Prop :=
  ∀ x ∈ rgTorusPatternSupport P,
    momentumNorm (rgIntegerDisplacement (o x.1 - root)) < vacuumTreeSystole T / 4

/-- The black selected sites of a chart project to vertices of its pattern. -/
theorem uvChart_black_mem_support {T : RGTorusShape} {P : RGTorusPattern T}
    (chart : TorusFirstTreesInputChart P) (l : Fin chart.n) :
    ((((chart.selected.black l : HexCoord) : X[T])), true) ∈ rgTorusPatternSupport P := by
  have hmem : chart.selected.black l ∈
      (torusEntropyPatches_cutOpenSelectedPattern T chart.a chart.b P).black := by
    have h : chart.selected.black l ∈ Set.range chart.selected.black := ⟨l, rfl⟩
    rw [chart.black_range] at h
    exact Finset.mem_coe.mp h
  rw [SelectedPatchPattern.black] at hmem
  obtain ⟨e, he, hecoord⟩ := Finset.mem_image.mp hmem
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
  have hs := rgTorusCutOpenEdgeLift_spec T chart.a chart.b f
  have hcol := torusEntropyPatches_cutOpenEdge_black_color T chart.a chart.b f
  have hq : ((((rgTorusCutOpenEdgeLift T chart.a chart.b f).1.1 : HexCoord) : X[T]), true) =
      (f.1.1 : QuotientHexVertex (rgPeriodLattice T.basis)) := by
    have h := hs.2.1
    rw [← h]
    simp [quotientHex, hcol]
  have hecoord' : (rgTorusCutOpenEdgeLift T chart.a chart.b f).1.1 = chart.selected.black l :=
    hecoord
  rw [← hecoord', hq]
  unfold rgTorusPatternSupport rgTorusEdgeFamilySupport
  exact Finset.mem_biUnion.mpr ⟨f, hf, by simp [rgTorusEdgeOrbitSupport]⟩

/-- The white selected sites of a chart project to vertices of its pattern. -/
theorem uvChart_white_mem_support {T : RGTorusShape} {P : RGTorusPattern T}
    (chart : TorusFirstTreesInputChart P) (l : Fin chart.n) :
    ((((chart.selected.white l : HexCoord) : X[T])), false) ∈ rgTorusPatternSupport P := by
  have hmem : chart.selected.white l ∈
      (torusEntropyPatches_cutOpenSelectedPattern T chart.a chart.b P).white := by
    have h : chart.selected.white l ∈ Set.range chart.selected.white := ⟨l, rfl⟩
    rw [chart.white_range] at h
    exact Finset.mem_coe.mp h
  rw [SelectedPatchPattern.white] at hmem
  obtain ⟨e, he, hecoord⟩ := Finset.mem_image.mp hmem
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
  have hs := rgTorusCutOpenEdgeLift_spec T chart.a chart.b f
  have hcol := torusEntropyPatches_cutOpenEdge_white_color T chart.a chart.b f
  have hq : ((((rgTorusCutOpenEdgeLift T chart.a chart.b f).2.1 : HexCoord) : X[T]), false) =
      rgTorusEdgeWhiteEndpoint f := by
    have h := hs.2.2
    rw [← h]
    simp [quotientHex, hcol]
  have hecoord' : (rgTorusCutOpenEdgeLift T chart.a chart.b f).2.1 = chart.selected.white l :=
    hecoord
  rw [← hecoord', hq]
  unfold rgTorusPatternSupport rgTorusEdgeFamilySupport
  exact Finset.mem_biUnion.mpr ⟨f, hf, by simp [rgTorusEdgeOrbitSupport]⟩

/-- For a pattern whose vertices all lift into the root ball, planar adjacency of selected sites
of any chart gives planar adjacency of their `o`-lifts, whatever the cut-open cell of the chart. -/
theorem uvChart_oLift_adj_of_inBall {T : RGTorusShape} {P : RGTorusPattern T}
    (chart : TorusFirstTreesInputChart P) (o : X[T] → HexCoord)
    (ho : ∀ q, (o q : X[T]) = q) (root : HexCoord)
    (hsys : ∀ r : Fin 3,
      momentumNorm (rgIntegerDisplacement (honeycombOffset r)) < vacuumTreeSystole T / 2)
    (hP : UVPatternInBall o root P) (l l' : Fin chart.n) (r : Fin 3)
    (h : chart.selected.white l' = chart.selected.black l + honeycombOffset r) :
    o ((chart.selected.white l' : HexCoord) : X[T]) =
      o ((chart.selected.black l : HexCoord) : X[T]) + honeycombOffset r := by
  have hb := hP _ (uvChart_black_mem_support chart l)
  have hw := hP _ (uvChart_white_mem_support chart l')
  have hq : ((chart.selected.white l' : HexCoord) : X[T]) =
      ((chart.selected.black l : HexCoord) : X[T]) + ((honeycombOffset r : HexCoord) : X[T]) := by
    rw [h, QuotientAddGroup.mk_add]
  exact uvPrincipalBallLift_adj o ho root r (hsys r) hq hb hw

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
