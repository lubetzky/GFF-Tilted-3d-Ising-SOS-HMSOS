-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepMarkedGraph
public import TiltedIsing.Impl.RG.FirstTreesMarkedRole
import Mathlib.Tactic

/-! # Source-input spatial weights for each fast/external choice

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. The marks remain on the original connected input
graph for every retained-field choice, even when no field is retained.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Every balanced actual retained-field choice has the spatial bound
including the original input-source locations. All external legs are
summed, as is appropriate for rooting at a source endpoint. -/
theorem firstBulkRole_source_input_spatial_bound
    {N r m d : ℕ} {A X : Type*} [Fintype A] [Nonempty A]
    (C : Matrix (Fin m) (Fin m) ℂ)
    (family : GaussianOccurrenceFamily (Fin (r+1)) N)
    (role : Fin N → FirstTreeFieldRole)
    (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack)
    (b w : Fin N → Fin m) (e : Fin N → GeneratorSpace d)
    (u v : Fin N → CorrectGramSpace)
    (heven : ∀ i, Even (family.words i).length)
    (hgram : ∀ i j, role i = .fastBlack → role j = .fastWhite →
      C (b i) (w j) = ⟪u i,v j⟫_ℂ)
    (block : A → Fin (r+1)) (inputs : SimpleGraph A)
    (hinput : ∀ x y, block x = block y → inputs.Reachable x y)
    (slot : Fin N → A) (hslot : ∀ j, block (slot j) = family.owner j)
    (position : A → FieldOccurrence)
    (site : Fin N → X) (support : Fin (r+1) → Finset X)
    (k : X → X → ℝ≥0∞) (hk : ∀ x y, k x y = k y x)
    (hb : Set.InjOn (fun j => (family.owner j,site j)) {j | role j = .fastBlack})
    (hw : Set.InjOn (fun j => (family.owner j,site j)) {j | role j = .fastWhite})
    (hpos : ∀ j, site j ∈ support (family.owner j))
    (output : Fin (2*d) → FieldOccurrence) (marks : Finset FieldOccurrence)
    (hm : marks ⊆ Finset.univ.image position) (a : ℝ) (ha : 0 ≤ a)
    (hC : ∀ i j, role i = .fastBlack → role j = .fastWhite →
      ENNReal.ofReal (‖C (b i) (w j)‖ *
        Real.exp (2*a*occurrenceEdgeCost (position (slot i)) (position (slot j)))) ≤
          k (site i) (site j))
    (external : Fin N → ℝ) (he : ∀ j, 0 ≤ external j)
    (hleg : ∀ j, (∑ y, ‖e j y‖ *
      Real.exp (2*a*occurrenceEdgeCost (position (slot j)) (output y))) ≤ external j) :
    (∑ U : Finset (Fin (2*d)), ENNReal.ofReal
      (‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C
        (family.insertion (firstTreeRoleVectors role b w e)))‖ *
          Real.exp (a*anchoredTreeLength (marks ∪ U.image output)))) ≤
      ENNReal.ofReal ((∏ j, firstTreeRoleSlotWeight role u v external j) *
        Real.exp (2*a*(∑ e ∈ inputs.edgeFinset, firstTreeMappedEdgeCost position e))) *
        ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2*k x y)
            (support (firstTreeLabelledParent T j)) (support j.succ) := by
  let black := firstTreeRoleBlackSlot role h
  let white := firstTreeRoleWhiteSlot role h
  let ext := firstTreeRoleExternalSlot role h
  let fam := firstTreeOccurrenceRelabel family (firstTreeBalancedRoleEnum role h)
  let CC := C.submatrix (b ∘ black) (w ∘ white)
  let G := (∏ i, max 1 ‖u (black i)‖)*(∏ j, max 1 ‖v (white j)‖)
  let reserve := Real.exp (2*a*(∑ e ∈ inputs.edgeFinset, firstTreeMappedEdgeCost position e))
  let budget := (∏ j, firstTreeRoleSlotWeight role u v external j)*reserve
  have hprod : 0 ≤ ∏ j, firstTreeRoleSlotWeight role u v external j := by
    apply Finset.prod_nonneg
    intro j hj
    unfold firstTreeRoleSlotWeight
    split <;> first | positivity | exact he j
  have hbudget : 0 ≤ budget := mul_nonneg hprod (Real.exp_pos _).le
  have hfinite := firstBulkCumulant_source_input_graph_bound C fam
    (b ∘ black) (w ∘ white) (e ∘ ext) (u ∘ black) (v ∘ white)
    (firstTreeOccurrenceRelabel_even family _ heven)
    (fun i j => hgram _ _ (firstTreeRoleBlackSlot_role role h i)
      (firstTreeRoleWhiteSlot_role role h j))
    block inputs hinput (slot ∘ black) (slot ∘ white)
    (fun i => hslot _) (fun j => hslot _) position (position ∘ slot ∘ ext)
    (fun i => Finset.mem_image.mpr ⟨slot (ext i),Finset.mem_univ _,rfl⟩)
    output marks hm a ha
  have hbud : G*(∏ i, ∑ y, ‖e (ext i) y‖*
      Real.exp (2*a*occurrenceEdgeCost (position (slot (ext i))) (output y))) ≤
      ∏ j, firstTreeRoleSlotWeight role u v external j := by
    rw [firstTreeRoleSlotWeight_product role h]
    apply mul_le_mul_of_nonneg_left _ (by dsimp [G]; positivity)
    exact Finset.prod_le_prod₀
      (fun i _ => Finset.sum_nonneg (fun y _ => by positivity)) (fun i _ => hleg _)
  have hscalar : G*(reserve*(∏ i, ∑ y, ‖e (ext i) y‖*
      Real.exp (2*a*occurrenceEdgeCost (position (slot (ext i))) (output y)))) ≤ budget := by
    have hh := mul_le_mul_of_nonneg_right hbud (Real.exp_pos
      (2*a*(∑ e ∈ inputs.edgeFinset, firstTreeMappedEdgeCost position e))).le
    simpa only [budget,reserve,mul_assoc,mul_comm,mul_left_comm] using hh
  have hreal := hfinite.trans (mul_le_mul_of_nonneg_left hscalar
    (firstTreeEndpointSum_nonneg fam.blackVertex fam.whiteVertex _))
  have hend := firstTreeWeightedEndpointSum_le_supportProducts
    fam.blackVertex fam.whiteVertex CC (position ∘ slot ∘ black) (position ∘ slot ∘ white)
    (2*a) (site ∘ black) (site ∘ white) support k hk
    (fun i j hij => firstTreeRoleBlackSlot_injective role h
      (hb (firstTreeRoleBlackSlot_role role h i) (firstTreeRoleBlackSlot_role role h j) hij))
    (fun i j hij => firstTreeRoleWhiteSlot_injective role h
      (hw (firstTreeRoleWhiteSlot_role role h i) (firstTreeRoleWhiteSlot_role role h j) hij))
    (fun i => hpos _) (fun j => hpos _)
    (fun i j => hC _ _ (firstTreeRoleBlackSlot_role role h i)
      (firstTreeRoleWhiteSlot_role role h j))
  simp_rw [firstTreeBalancedChoice_cumulant C family role h b w e]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun U _ => by positivity)]
  apply (ENNReal.ofReal_le_ofReal hreal).trans
  rw [ENNReal.ofReal_mul (firstTreeEndpointSum_nonneg _ _ _)]
  simpa only [budget,reserve,CC,mul_comm] using mul_le_mul_of_nonneg_right hend
    (bot_le : 0 ≤ ENNReal.ofReal budget)

end TiltedIsing.Impl.RG
