-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepMarkedOutputGraph
public import TiltedIsing.Impl.RG.FirstTreesMarkedBudgets
import Mathlib.Tactic

/-! # Marked spatial bound for each actual retained-field choice

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Occurrences retain their original input owners through
the role enumeration. Both the contracted endpoints and the output
marking are retained until their respective weighted norms are paid.
-/

@[expose] public section
open Classical
open scoped BigOperators InnerProductSpace ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Actual connected coefficient estimate for one globally balanced
fast/external choice. The graph is on the original input supports,
independently of which fields have been retained as fast. -/
theorem firstBulkRole_source_output_spatial_bound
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
    (hm : marks ⊆ Finset.univ.image position) (root : Fin (2*d)) (a : ℝ) (ha : 0 ≤ a)
    (hC : ∀ i j, role i = .fastBlack → role j = .fastWhite →
      ENNReal.ofReal (‖C (b i) (w j)‖ *
        Real.exp (2*a*occurrenceEdgeCost (position (slot i)) (position (slot j)))) ≤
          k (site i) (site j))
    (external profile : Fin N → ℝ)
    (he : ∀ j, 0 ≤ external j) (hp : ∀ j, 0 ≤ profile j)
    (hmark : ∀ j, ‖e j root‖ *
      Real.exp (2*a*occurrenceEdgeCost (position (slot j)) (output root)) ≤
        external j*profile j)
    (hleg : ∀ j, (∑ y, ‖e j y‖ *
      Real.exp (2*a*occurrenceEdgeCost (position (slot j)) (output y))) ≤ external j) :
    (∑ U : Finset (Fin (2*d)), ENNReal.ofReal (if root ∈ U then
      ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C
        (family.insertion (firstTreeRoleVectors role b w e)))‖ *
          Real.exp (a*anchoredTreeLength (marks ∪ U.image output)) else 0)) ≤
      ENNReal.ofReal ((∏ j, firstTreeRoleSlotWeight role u v external j) *
        Real.exp (2*a*(∑ e ∈ inputs.edgeFinset, firstTreeMappedEdgeCost position e)) *
          ∑ j, profile j) *
        ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2*k x y)
            (support (firstTreeLabelledParent T j)) (support j.succ) := by
  let black := firstTreeRoleBlackSlot role h
  let white := firstTreeRoleWhiteSlot role h
  let ext := firstTreeRoleExternalSlot role h
  let fam := firstTreeOccurrenceRelabel family (firstTreeBalancedRoleEnum role h)
  let CC := C.submatrix (b ∘ black) (w ∘ white)
  let weighted := firstTreeWeightedCovariance CC (position ∘ slot ∘ black)
    (position ∘ slot ∘ white) (2*a)
  let G := (∏ i, max 1 ‖u (black i)‖)*(∏ j, max 1 ‖v (white j)‖)
  let L := firstTreeMarkedSpatialLegs (e ∘ ext) (position ∘ slot ∘ ext) output root (2*a)
  let reserve := Real.exp (2*a*(∑ e ∈ inputs.edgeFinset, firstTreeMappedEdgeCost position e))
  let budget := (∏ j, firstTreeRoleSlotWeight role u v external j)*reserve*∑ j, profile j
  have hbudget : 0 ≤ budget := by
    apply mul_nonneg _ (Finset.sum_nonneg (fun j _ => hp j))
    apply mul_nonneg _ (Real.exp_pos _).le
    apply Finset.prod_nonneg
    intro j hj
    unfold firstTreeRoleSlotWeight
    split <;> first | positivity | exact he j
  have hfinite := firstBulkCumulant_source_output_graph_bound C fam
    (b ∘ black) (w ∘ white) (e ∘ ext) (u ∘ black) (v ∘ white)
    (firstTreeOccurrenceRelabel_even family _ heven)
    (fun i j => hgram _ _ (firstTreeRoleBlackSlot_role role h i)
      (firstTreeRoleWhiteSlot_role role h j))
    block inputs hinput (slot ∘ black) (slot ∘ white)
    (fun i => hslot _) (fun j => hslot _) position (position ∘ slot ∘ ext)
    (fun i => Finset.mem_image.mpr ⟨slot (ext i),Finset.mem_univ _,rfl⟩) output marks hm root a ha
  have hbud : G*L ≤ (∏ j, firstTreeRoleSlotWeight role u v external j)*∑ j, profile j :=
    firstTreeRole_marked_budget_bound role h e (position ∘ slot) output root (2*a)
      u v external profile he hp hmark hleg
  have hscalar : G*(reserve*L) ≤ budget := by
    have hm := mul_le_mul_of_nonneg_right hbud (Real.exp_pos
      (2*a*(∑ e ∈ inputs.edgeFinset, firstTreeMappedEdgeCost position e))).le
    simpa only [budget,reserve,mul_assoc,mul_comm,mul_left_comm] using hm
  have hreal := hfinite.trans (mul_le_mul_of_nonneg_left hscalar
    (firstTreeEndpointSum_nonneg fam.blackVertex fam.whiteVertex weighted))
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
  rw [← ENNReal.ofReal_sum_of_nonneg (fun U _ => by split_ifs <;> positivity)]
  apply (ENNReal.ofReal_le_ofReal hreal).trans
  rw [ENNReal.ofReal_mul (firstTreeEndpointSum_nonneg _ _ _)]
  simpa only [budget,reserve,CC,mul_comm] using mul_le_mul_of_nonneg_right hend
    (bot_le : 0 ≤ ENNReal.ofReal budget)

end TiltedIsing.Impl.RG
