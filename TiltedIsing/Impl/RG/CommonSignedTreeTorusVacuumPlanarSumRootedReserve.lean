-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRooting
public import TiltedIsing.Impl.RG.FirstSourcesFreeEdges
public import TiltedIsing.Impl.RG.FirstTreesAdmissiblePatternSeries
import Mathlib.Tactic

/-! # The rooted criterion with the original relative-image reserve -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge
open scoped ENNReal

/-- A free planar edge with its black endpoint first. -/
abbrev VacuumPlanarFreeEdge :=
  {e : HexVertex × HexVertex // honeycomb.Adj e.1 e.2 ∧ e.1.2 = true}

private noncomputable def freeEdgeOrientation (e : VacuumPlanarFreeEdge) : FirstSourceEdge :=
  (e.val.1.1, edgeOrientation e.val.1 e.val.2)

private theorem freeEdgeOrientation_sites (e : VacuumPlanarFreeEdge) :
    let f := freeEdgeOrientation e
    e.val.1 = blackVertex f.1 ∧ e.val.2 = whiteVertex (honeycombNeighborCoord f.1 f.2) := by
  intro f
  have hb : e.val.1 = blackVertex e.val.1.1 := Prod.ext rfl e.property.2
  have hadj := e.property.1
  rw [hb] at hadj
  obtain ⟨i,hi⟩ := (honeycomb_adj_black_iff _ _).mp hadj
  have hj : (freeEdgeOrientation e).2 = i := by
    unfold freeEdgeOrientation
    dsimp only
    generalize hx : e.val.1.1 = p at hb hi ⊢
    rw [hb, hi, edgeOrientation_blackNeighbor]
  refine ⟨hb, ?_⟩
  change _ = whiteVertex (honeycombNeighborCoord e.val.1.1 (freeEdgeOrientation e).2)
  rw [hj]
  exact hi

private theorem freeEdgeOrientation_support (e : VacuumPlanarFreeEdge) :
    TorusFirstTreesPlanarInput.support (.inr e) = firstSourceFreeSupport (freeEdgeOrientation e) := by
  have h := freeEdgeOrientation_sites e
  change {e.val.1,e.val.2} = _
  rw [h.1, h.2]
  rfl

private theorem freeEdge_orientation_injective_at_root (x : HexVertex) :
    Function.Injective (fun e : {e : VacuumPlanarFreeEdge // x ∈ TorusFirstTreesPlanarInput.support (.inr e)} =>
      (freeEdgeOrientation e.val).2) := by
  intro e f h
  have he := e.property
  have hf := f.property
  rw [freeEdgeOrientation_support] at he hf
  have hp := firstSourceFreeSupport_orientation_injective x he hf h
  have hn := freeEdgeOrientation_sites e.val
  have hm := freeEdgeOrientation_sites f.val
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext (hn.1.trans ((congrArg (fun z : FirstSourceEdge => blackVertex z.1) hp).trans hm.1.symm))
    (hn.2.trans ((congrArg (fun z : FirstSourceEdge => whiteVertex (honeycombNeighborCoord z.1 z.2)) hp).trans hm.2.symm))

/-- The free-edge part of the rooted input activity costs at most
three times a single reserved edge cost. The estimate holds for the
whole plane, with no restriction on the relative image. -/
theorem vacuumPlanar_free_rootedActivity_le
    (v : ℝ) (hv : 0 ≤ v) (A : TorusFirstTreesPlanarInput → ℝ≥0∞)
    (a : ℝ≥0∞) (ha : ∀ e : VacuumPlanarFreeEdge, A (.inr e) ≤ a) (x : HexVertex) :
    (∑' e : VacuumPlanarFreeEdge, if x ∈ TorusFirstTreesPlanarInput.support (.inr e) then
      A (.inr e) * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v)
        (TorusFirstTreesPlanarInput.support (.inr e)) else 0) ≤
      3 * (a * ENNReal.ofReal (Real.exp (2*v))) := by
  let X : Set VacuumPlanarFreeEdge := {e | x ∈ TorusFirstTreesPlanarInput.support (.inr e)}
  let weight (e : VacuumPlanarFreeEdge) := A (.inr e) * TiltedIsing.Impl.rootedTreeExpWeight
    (ENNReal.ofReal v) (TorusFirstTreesPlanarInput.support (.inr e))
  have hsub : (∑' e : X, weight e.val) = ∑' e : VacuumPlanarFreeEdge, if e ∈ X then weight e else 0 := by
    rw [tsum_subtype]
    apply tsum_congr
    intro e
    by_cases he : e ∈ X
    · rw [Set.indicator_of_mem he, if_pos he]
    · rw [Set.indicator_of_notMem he, if_neg he]
  change (∑' e, if e ∈ X then weight e else 0) ≤ _
  rw [← hsub]
  let j : X → Fin 3 := fun e => (freeEdgeOrientation e.val).2
  have hle (e : X) : weight e.val ≤ a * ENNReal.ofReal (Real.exp (2*v)) := by
    unfold weight
    rw [firstTreeExpWeight_ofReal v hv, freeEdgeOrientation_support, firstSourceFreeSupport_card]
    simpa only [Nat.cast_ofNat, mul_comm v 2] using
      mul_le_mul_of_nonneg_right (ha e.val) bot_le
  apply (ENNReal.tsum_le_tsum hle).trans
  apply (ENNReal.tsum_comp_le_tsum_of_injective (freeEdge_orientation_injective_at_root x)
    (fun _ : Fin 3 => a * ENNReal.ofReal (Real.exp (2*v)))).trans_eq
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

/-- The edge-count activity reserve can be spent before applying the
 rooted criterion. The interaction envelope and one free-edge
bound supply the entire anchored sum on the original planar inputs. -/
theorem vacuumPlanar_rootedSeries_ne_top_of_packetOneBudgets
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β K : ℝ) (ξ : Ξ)
    (pressure : ℝ) (hP : 0 < pressure)
    (A : TorusFirstTreesPlanarInput → ℝ≥0∞) (line : HexVertex → HexVertex → ℝ≥0∞)
    (G δ a : ℝ≥0∞) (hδ : δ ≠ ⊤) (hline : ∀ x, (∑' y, line x y) ≤ G)
    (hpat : ∀ p, A (.inl p) * (1 + ((rgPlanarPatternEdges p).card : ℝ≥0∞)) ≤
      firstTreeInputPatternActivity D β K ξ pressure p)
    (hfree : ∀ e : VacuumPlanarFreeEdge, A (.inr e) * 2 ≤ a)
    (hactivity : ∀ x, (∑' S : {S : Finset HexVertex // x ∈ S},
      firstTreeInputSupportActivity D β K ξ pressure S.val *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (pressure/16)) S.val) ≤
      δ)
    (hsmall : 4 * (G * (δ + 3 * (a * ENNReal.ofReal (Real.exp (2*(pressure/16))))) /
      ENNReal.ofReal (pressure/16)) < 1)
    (ha : a ≠ ⊤) (x : HexVertex) :
    firstTreePatternSeries TorusFirstTreesPlanarInput.support
      (fun p => A p * (1 + (p.edges.card : ℝ≥0∞))) line x ≠ ⊤ := by
  let v := pressure/16
  let B (p : TorusFirstTreesPlanarInput) := A p * (1 + (p.edges.card : ℝ≥0∞))
  have hv : 0 < v := by dsimp [v]; positivity
  apply firstTreePatternSeries_ne_top _ _ _ v hv G _ _ hline _ hsmall x
  · exact ENNReal.add_ne_top.mpr ⟨hδ, ENNReal.mul_ne_top (by norm_num)
      (ENNReal.mul_ne_top ha ENNReal.ofReal_ne_top)⟩
  · intro z
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
    apply add_le_add
    · have hp := hactivity z
      rw [← firstTreeInputPatternActivity_pushforward, firstTreeSupportActivity_rooted_sum] at hp
      apply (ENNReal.tsum_le_tsum (fun p : RGPlanarPattern => ?_)).trans hp
      by_cases he : z ∈ rgPlanarPatternSupportFinset p
      · rw [if_pos (show z ∈ TorusFirstTreesPlanarInput.support (.inl p) from he), if_pos he]
        exact mul_le_mul_of_nonneg_right (hpat p) bot_le
      · rw [if_neg (show z ∉ TorusFirstTreesPlanarInput.support (.inl p) from he), if_neg he]
    · have hf (e : VacuumPlanarFreeEdge) : B (.inr e) ≤ a := by
        change A (.inr e) * (1 + ((({e.val} : Finset (HexVertex × HexVertex)).card) : ℝ≥0∞)) ≤ a
        simpa only [Finset.card_singleton, Nat.cast_one, one_add_one_eq_two] using hfree e
      refine le_trans (le_of_eq ?_) (vacuumPlanar_free_rootedActivity_le v hv.le B a hf z)
      apply tsum_congr
      intro e
      by_cases he : z ∈ TorusFirstTreesPlanarInput.support (.inr e)
      · rw [if_pos he, if_pos he]
      · rw [if_neg he, if_neg he]

end TiltedIsing.Impl.RG.Packet3

