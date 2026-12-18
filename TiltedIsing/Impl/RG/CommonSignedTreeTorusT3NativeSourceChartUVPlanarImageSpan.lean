-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumTupleProjection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitGeometry
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusRepeatedLiftIndex
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumDistinctVacuumTailBudgets
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPath
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitLong
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer

/-- A nonzero relative period forces two labelled lifted sources apart by
at least half the torus systole. The threshold is common to the support,
before the order, the labels and the planar histories are chosen. -/
theorem physicalT3_uvPlanarImage_span_ge_of_largeScale
    (H : ℝ) (hH : 0 < H) (E : Finset CoefficientRgEdge) :
    ∃ N₀ : ℕ, ∀ {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
      {T : RGTorusShape} (hT : T ∈ D.tori), D.shapeConstant ≤ H → N₀ ≤ T.scale →
      ∀ {m : ℕ} (e : Fin (m+1) → E) (γ : Fin m → rgPeriodLattice T.basis), γ ≠ 0 →
        ∃ j : Fin (m+1),
          vacuumTreeSystole T / 2 ≤
            momentumNorm (rgIntegerDisplacement
              ((vacuumLiftedSourceEdge T (Subtype.val ∘ e) γ j).1 -
                (vacuumLiftedSourceEdge T (Subtype.val ∘ e) γ 0).1)) := by
  obtain ⟨N₀, hN₀⟩ := vacuumPlanar_twoSourceDisplacement_le_halfPeriod_eventually (6*H) (by positivity) E
  refine ⟨N₀, ?_⟩
  intro Ξ _ D T hT hShape hN m e γ hγ
  obtain ⟨i, hi⟩ : ∃ i, γ i ≠ 0 := by
    by_contra! h
    exact hγ (funext h)
  refine ⟨i.succ, ?_⟩
  let x := (e i.succ).val.1
  let y := (e 0).val.1
  let v := (γ i).val
  have hperiod := (vacuumTreeSystole_spec T).2 (γ i) hi
  have hclose := hN₀ T hN (e 0) (e i.succ)
  have hdisp : momentumNorm (rgIntegerDisplacement (anchor (e i.succ).val - anchor (e 0).val)) =
      momentumNorm (rgIntegerDisplacement (x - y)) := by
    rw [anchor_eq, anchor_eq]
    unfold momentumNorm x y
    congr 1
    simp only [rgIntegerDisplacement, Prod.fst_sub, Prod.snd_sub,
      Int.cast_sub, Int.cast_neg, pow_two]
    ring
  rw [hdisp, ← vacuumTree_distance_eq] at hclose
  have hs := vacuumTreeSystole_quarter_ge D hT hShape
  have hclose' : dist (jetShellSite x) (jetShellSite y) ≤ vacuumTreeSystole T / 2 := by
    refine hclose.trans ?_
    rw [show (6*H)⁻¹ * (T.scale : ℝ) / 2 = 2*((T.scale : ℝ)/(24*H)) by
      field_simp [hH.ne']
      ring]
    linarith only [hs]
  have hv : (x + v) - x = v := add_sub_cancel_left x v
  change vacuumTreeSystole T ≤ momentumNorm (rgIntegerDisplacement v) at hperiod
  rw [← hv, ← vacuumTree_distance_eq] at hperiod
  have htri := dist_triangle (jetShellSite (x + v)) (jetShellSite y) (jetShellSite x)
  rw [dist_comm (jetShellSite y) (jetShellSite x)] at htri
  have hl : vacuumTreeSystole T / 2 ≤ dist (jetShellSite (x+v)) (jetShellSite y) := by
    linarith only [hperiod, hclose', htri]
  rw [vacuumTree_distance_eq] at hl
  simpa only [vacuumLiftedSourceEdge, Function.comp_apply, Fin.cons_succ, Fin.cons_zero,
    AddSubgroup.coe_zero, add_zero, x, y, v] using hl

end TiltedIsing.Impl.RG.Packet3
