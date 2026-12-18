-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartWeight
public import TiltedIsing.Impl.RG.TorusFirstTreesSourceSaturation
import all TiltedIsing.Impl.RG.TorusFirstTreesInputGraph
import TiltedIsing.Impl.RG.TorusFirstStepSpatialCoordinates
import TiltedIsing.Impl.RG.DiracParityShellMoments

/-! # Diameter reserve of a connected primitive on the quotient -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

/-- The source chart pays a primitive's spatial weight from its support
cardinality. This applies to connected interactions and to free edges
on the original quotient, including supports with winding. -/
theorem physicalT3_uvPrimitiveDiameterWeight_le_card
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} (p : TorusFirstTreesInput T J)
    {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    let Γ := torusFirstStepModePeriodLattice T
    letI := finiteVolumeJetPseudoMetric Γ
    let S := torusFirstTreesInputSupport p
    let cluster := (fun q : QuotientHexVertex (rgPeriodLattice T.basis) =>
      torusFirstStepModeQuotientEquiv T q.1) '' (S : Set _)
    Real.exp (κ * Real.sqrt (s * Metric.diam cluster)) ≤
      Real.exp (2 * κ * Real.sqrt s * S.card) := by
  intro Γ S cluster
  letI := finiteVolumeJetPseudoMetric Γ
  let V := {q : QuotientHexVertex (rgPeriodLattice T.basis) // q ∈ S}
  let G := (quotientHoneycomb (rgPeriodLattice T.basis)).induce (S : Set _)
  have hconn : G.Connected := by
    change ((quotientHoneycomb (rgPeriodLattice T.basis)).induce
      (torusFirstTreesInputSupport p : Set _)).Connected
    rw [← torusFirstTrees_inputPattern_support]
    exact (torusFirstTreesInputPattern p).property.2.2
  let cost (u v : V) :=
    torusFirstTreesQuotientEdgeCost (rgPeriodLattice T.basis) u.val.1 v.val.1
  have hwalk {u v : V} (w : G.Walk u v) :
      cost u v ≤ 2 * w.length + 1 := by
    induction w with
    | nil =>
      dsimp only [cost, torusFirstTreesQuotientEdgeCost, SimpleGraph.Walk.length]
      rw [sub_self]
      have hzero : infraredTorusDistance (rgPeriodLattice T.basis) 0 = 0 := by
        apply le_antisymm _ (infraredTorusDistance_nonneg _ _)
        simpa [momentumNorm] using infraredTorusDistance_le_lift (rgPeriodLattice T.basis) 0
      rw [hzero]
      norm_num
    | @cons u v w ha path ih =>
      have h₀ : cost u v ≤ 2 := torusFirstTrees_adjacentCost_le ha
      have ht : cost u w ≤ cost u v + cost v w :=
        torusFirstTrees_quotientEdgeCost_triangle _ _ _ _
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      exact ht.trans (by linarith)
  have hd (u v : V) : cost u v ≤ 2 * S.card := by
    let w := (hconn u v).some.toPath
    have hlen : (w.val.length : ℝ) + 1 ≤ S.card := by
      exact_mod_cast (show w.val.length + 1 ≤ S.card by
        have hl := w.property.length_lt
        change w.val.length < Fintype.card ↥S at hl
        rw [Fintype.card_coe] at hl
        omega)
    linarith [hwalk w.val]
  have hdist (u v : V) : Real.sqrt
      (dist (torusFirstStepModeQuotientEquiv T u.val.1)
        (torusFirstStepModeQuotientEquiv T v.val.1)) ≤ cost u v := by
    let mode := torusFirstStepModeQuotientEquiv T
    obtain ⟨x, hx, he⟩ := infraredTorusDistance_attained Γ (mode (u.val.1 - v.val.1))
    have h := (finiteVolumeJetDistance_le_lift Γ x).trans (diracLatticeNorm_le_momentumNorm x)
    rw [hx, ← he, torusFirstStep_modeDistance_eq] at h
    change Real.sqrt (finiteVolumeJetDistance Γ (mode u.val.1 - mode v.val.1)) ≤ _
    rw [← map_sub]
    exact Real.sqrt_le_sqrt (h.trans (le_add_of_nonneg_left zero_le_one))
  have hdiam : Metric.diam cluster ≤ (2 * (S.card : ℝ))^2 := by
    apply Metric.diam_le_of_forall_dist_le (sq_nonneg _)
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    have h := (hdist ⟨u, hu⟩ ⟨v, hv⟩).trans (hd ⟨u, hu⟩ ⟨v, hv⟩)
    exact (Real.sq_sqrt dist_nonneg).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2)
  apply Real.exp_le_exp.mpr
  rw [Real.sqrt_mul hs]
  calc
    _ ≤ κ * (Real.sqrt s * Real.sqrt ((2 * (S.card : ℝ))^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt hdiam) (Real.sqrt_nonneg _)) hκ
    _ = _ := by rw [Real.sqrt_sq (by positivity)]; ring

end TiltedIsing.Impl.RG.Packet3
