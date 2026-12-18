-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchPathWeight
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ConnectingWeight
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Wick

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Telescope
import Mathlib.Tactic

/-! # One signed branching atom with its two path factors -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The selected child factor in the actual product telescope.
At every surviving occurrence it uses the unchanged coefficient
on the designated side of the finite difference. -/
@[expose] noncomputable def item5ChildMarkFactors {r : ℕ} (K K' : Fin r → ℂ)
    (i : Fin r) : Fin r → ℂ :=
  Function.update (fun l => if l < i then K' l else K l) i (K' i - K i)

/-- Ordered expansion retains each child factor once. -/
theorem item5_prod_childMarkFactors {r : ℕ} (K K' : Fin r → ℂ) (i : Fin r) :
    (∏ l, item5ChildMarkFactors K K' i l) = item5ProductMark K K' i := by
  rw [item5ChildMarkFactors, Finset.prod_update_of_mem (Finset.mem_univ i), item5ProductMark,
    Finset.sdiff_singleton_eq_erase, mul_comm]

/-- At a fixed Wick history and forest point, the actual child
replacement in the signed branching telescope propagates the two
path gains. The child estimates carry the unspent edge reserve. The
result retains the connecting weight and every surviving line and
child activity, with no division by a marked coefficient. The same
formula covers coincident and split child allocations. The covering
metric is kept at the branch, so converting to the ordered output
weight costs a spatial rate only at the terminal observation. -/
theorem item5_jointCover_weightedChildMark_le_of_factors {r q n m : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (s κ τ : ℝ) (hs : 0 < s) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (x : Fin (q + q + n) → Pt) (y : Fin (m + 1) → Pt)
    (owner : Fin (m + 1) → Fin (r + 1))
    (j : ℕ) (T : Fin (r + 1) → OccurrenceTree)
    (i k : Fin (r + 1)) (f : Located (T i)) (g : Located (T k))
    (hT : (vertexShape h.1.val h.2.val j T).ScalesOrdered)
    (K K' : Fin (r + 1) → ℂ) (A : Fin (r + 1) → ℝ)
    (line : Fin h.1.val.toList.length → ℂ) (residual : ℂ)
    (L : Fin h.1.val.toList.length → ℝ) (B : ℝ) (hB : ‖residual‖ ≤ B)
    (hc : ∀ l, ‖item5ChildMarkFactors K K' i l‖ *
      Real.exp ((κ + τ) * wickSpatialLength (item5ChildSites a s x y owner l)) ≤
      A l * item5BranchPathWeight (7 / 8) j T i k f g l)
    (hl : ∀ l, ‖line l‖ * Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
      (wickLineSites h.2.val x l).1 (wickLineSites h.2.val x l).2) ≤ L l) :
    let z := Fin.append (fun i => x (Fin.natAdd (q + q) i)) y
    let S := wickSpatialSites s z
    let v := (vertexShape h.1.val h.2.val j T).meetingScale (.descend i f) (.descend k g)
    ∀ u ∈ S, ∀ w ∈ S,
      ‖item5ProductMark K K' i * (∏ l, line l) * residual‖ *
        (Real.exp (κ * wickSpatialLength S) * Real.exp (τ * Real.sqrt (dist u w))) ≤
      (memory (1 / 4) j f.scale * memory (1 / 4) j g.scale) *
        (memory (5 / 8) v f.scale * memory (5 / 8) v g.scale * memory (3 / 8) j v) *
        (B * (∏ l, A l) * ∏ l, L l) := by
  intro z S v u hu w hw
  let C l := ‖item5ChildMarkFactors K K' i l‖ *
    Real.exp ((κ + τ) * wickSpatialLength (item5ChildSites a s x y owner l))
  let E l := ‖line l‖ * Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
    (wickLineSites h.2.val x l).1 (wickLineSites h.2.val x l).2)
  have hC : (∏ l, C l) ≤ ∏ l, A l * item5BranchPathWeight (7 / 8) j T i k f g l :=
    Finset.prod_le_prod₀ (fun _ _ => by dsimp [C]; positivity) (fun l _ => hc l)
  have hE : (∏ l, E l) ≤ ∏ l, L l :=
    Finset.prod_le_prod₀ (fun _ _ => by dsimp [E]; positivity) (fun l _ => hl l)
  have hwgt := item5_jointCover_connectingWeight_le_of_history a h s κ τ hs.le hκ hτ x y owner
    u hu w hw
  have hb :
      ‖item5ProductMark K K' i * (∏ l, line l) * residual‖ *
          (Real.exp (κ * wickSpatialLength S) * Real.exp (τ * Real.sqrt (dist u w))) ≤
        B * (∏ l, C l) * (∏ l, E l) := by
    let V := item5ProductMark K K' i * (∏ l, line l) * residual
    change ‖V‖ * _ ≤ _
    refine (mul_le_mul_of_nonneg_left hwgt (norm_nonneg V)).trans ?_
    calc
      _ = ‖residual‖ * ((∏ l, C l) * ∏ l, E l) := by
        simp only [V, ← item5_prod_childMarkFactors K K' i, C, E, norm_mul, norm_prod,
          Finset.prod_mul_distrib]
        ring
      _ ≤ _ := by
        rw [mul_assoc B]
        exact mul_le_mul_of_nonneg_right hB (mul_nonneg
          (Finset.prod_nonneg (fun _ _ => by dsimp [C]; positivity))
          (Finset.prod_nonneg (fun _ _ => by dsimp [E]; positivity)))
  refine hb.trans ?_
  change B * (∏ l, C l) * (∏ l, E l) ≤ _
  calc
    _ ≤ B * (∏ l, A l * item5BranchPathWeight (7 / 8) j T i k f g l) * (∏ l, L l) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hC ((norm_nonneg residual).trans hB)) hE
        (Finset.prod_nonneg fun _ _ => by dsimp [E]; positivity)
        (mul_nonneg ((norm_nonneg residual).trans hB)
          ((Finset.prod_nonneg fun _ _ => by dsimp [C]; positivity).trans hC))
    _ = _ := by
      rw [Finset.prod_mul_distrib, item5_prod_branchPathWeight_charge
        (l := h.1.val.toList.length) (d := q - h.1.val.toList.length) j T i k f g hT]
      dsimp only [v, vertexShape]
      ring

end TiltedIsing.Impl.RG.Packet3
