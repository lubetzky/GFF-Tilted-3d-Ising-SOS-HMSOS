-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceUltravioletPointwise
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

/-! # Spatial decay from the ultraviolet source support tree -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped BigOperators

private abbrev ultravioletSite (x : FieldOccurrence) : ℂ :=
  ⟨(x.2.1 : ℝ), (x.2.2 : ℝ)⟩

private theorem norm_ultravioletSite_sub (x y : FieldOccurrence) :
    ‖ultravioletSite x - ultravioletSite y‖ = Real.sqrt
      ((((x.2.1 - y.2.1 : ℤ) : ℝ) ^ 2) + (((x.2.2 - y.2.2 : ℤ) : ℝ) ^ 2)) := by
  rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq]
  simp [ultravioletSite]

private theorem sqrt_dist_le_support_walk {S : Finset FieldOccurrence}
    {G : SimpleGraph {x // x ∈ S}} {x y : {x // x ∈ S}} (p : G.Walk x y) :
    Real.sqrt ‖ultravioletSite x.val - ultravioletSite y.val‖ ≤
      (p.edges.map supportTreeEdgeCost).sum := by
  induction p with
  | nil => simp
  | @cons x y z h p ih =>
    rw [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons]
    have hxy : Real.sqrt ‖ultravioletSite x.val - ultravioletSite y.val‖ ≤
        supportTreeEdgeCost (Sym2.mk x y) := by
      rw [norm_ultravioletSite_sub]
      change _ ≤ occurrenceEdgeCost x.val y.val
      unfold occurrenceEdgeCost
      exact Real.sqrt_le_sqrt (by linarith)
    have htri' := norm_sub_le (ultravioletSite x.val - ultravioletSite y.val)
      (ultravioletSite z.val - ultravioletSite y.val)
    rw [sub_sub_sub_cancel_right, norm_sub_rev (ultravioletSite z.val) (ultravioletSite y.val)] at htri'
    have htri : Real.sqrt ‖ultravioletSite x.val - ultravioletSite z.val‖ ≤
        Real.sqrt ‖ultravioletSite x.val - ultravioletSite y.val‖ +
        Real.sqrt ‖ultravioletSite y.val - ultravioletSite z.val‖ := by
      apply (Real.sqrt_le_left (by positivity)).mpr
      nlinarith [htri', Real.sq_sqrt (norm_nonneg (ultravioletSite x.val - ultravioletSite y.val)),
        Real.sq_sqrt (norm_nonneg (ultravioletSite y.val - ultravioletSite z.val)),
        mul_nonneg (Real.sqrt_nonneg ‖ultravioletSite x.val - ultravioletSite y.val‖)
          (Real.sqrt_nonneg ‖ultravioletSite y.val - ultravioletSite z.val‖)]
    exact htri.trans (add_le_add hxy ih)

/-- The minimum tree in the ultraviolet marked norm pays at least the
square-root separation of every pair of marked sites. The proof uses
a simple path in a minimizing finite spanning tree
(§5.3 [`sec:first-integration`]; the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem sqrt_sourceOccurrenceSeparation_le_anchoredTreeLength
    {S : Finset FieldOccurrence} {x y : FieldOccurrence} (hx : x ∈ S) (hy : y ∈ S) :
    Real.sqrt (Real.sqrt
      ((((x.2.1 - y.2.1 : ℤ) : ℝ) ^ 2) + (((x.2.2 - y.2.2 : ℤ) : ℝ) ^ 2))) ≤
      anchoredTreeLength S := by
  classical
  obtain ⟨G, hG, hmin, _⟩ := anchoredTreeLength_attains_minimum S ⟨x, hx⟩
  obtain ⟨p, hp⟩ := hG.connected.exists_isPath ⟨x, hx⟩ ⟨y, hy⟩
  rw [← norm_ultravioletSite_sub, hmin]
  refine (sqrt_dist_le_support_walk p).trans ?_
  have hsub : p.edges.toFinset ⊆ G.edgeFinset := by
    intro e he
    exact SimpleGraph.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
  rw [← List.sum_toFinset _ hp.isTrail.edges_nodup]
  apply Finset.sum_le_sum_of_subset_of_nonneg hsub
  intro e _ _
  induction e using Sym2.inductionOn
  exact Real.sqrt_nonneg _


/-- In physical source coordinates, a pair of marked black anchors
gives a stretched exponential bound for the actual field-free
coefficient. The reflection in the Berezin coordinates preserves
their Euclidean separation (Theorem 5.13 [`thm:bulk-first-step`]; the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem norm_firstBulkSourceOnlyCoefficient_le_of_markedNorm_and_anchors
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : NNReal) (hρ : 0 < ρ) {B : ℝ} (hB : 0 ≤ B)
    (h : firstBulkSourceMarkedNorm w a c ρ ≤ ENNReal.ofReal B)
    {m : FirstBulkSourceMultiIndex} {e f : FirstSourceEdge}
    (he : m e ≠ 0) (hf : m f ≠ 0) :
    let d := Real.sqrt ((((e.1.1 - f.1.1 : ℤ) : ℝ) ^ 2) + (((e.1.2 - f.1.2 : ℤ) : ℝ) ^ 2))
    ‖w ∅ m‖ ≤ B * (ρ : ℝ)⁻¹ ^ firstBulkSourceDegree m * Real.exp (-a.val * Real.sqrt d) := by
  intro d
  have hm : m ≠ 0 := fun hm => he (by simp [hm])
  let S := firstBulkSourceMarkedSupport ∅ m
  have hmem (b : FirstSourceEdge) (hb : m b ≠ 0) :
      firstTreePlanarOccurrence (blackVertex b.1) ∈ S :=
    (mem_firstBulkSourceMarkedSupport _ _ _).mpr
      (Or.inr ⟨b, hb, by simp [firstBulkSourceEdgeOccurrences]⟩)
  have hgeom := sqrt_sourceOccurrenceSeparation_le_anchoredTreeLength
    (hmem e he) (hmem f hf)
  have hnorm :
      (((((firstTreePlanarOccurrence (blackVertex e.1)).2.1 -
          (firstTreePlanarOccurrence (blackVertex f.1)).2.1 : ℤ) : ℝ) ^ 2) +
        ((((firstTreePlanarOccurrence (blackVertex e.1)).2.2 -
          (firstTreePlanarOccurrence (blackVertex f.1)).2.2 : ℤ) : ℝ) ^ 2)) =
          (((e.1.1 - f.1.1 : ℤ) : ℝ) ^ 2) + (((e.1.2 - f.1.2 : ℤ) : ℝ) ^ 2) := by
    simp only [firstTreePlanarOccurrence, blackVertex, selectedPatchFourierCoord,
      Prod.fst_neg, Prod.snd_neg, neg_neg, Int.cast_sub, Int.cast_neg]
    ring
  rw [hnorm] at hgeom
  apply (norm_firstBulkSourceOnlyCoefficient_le_of_markedNorm w a c ρ hρ hB h hm).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hgeom (neg_nonpos.mpr a.property.le))

end TiltedIsing.Impl.RG
