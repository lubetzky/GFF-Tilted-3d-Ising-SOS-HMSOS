-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceParentAxis
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceMarkedSpatialSum
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceTreeRows
import Mathlib.Tactic

/-! # The spatial sum for a BBF history with one moved selected line -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- Each intermediate row summand is a nonnegative weighted norm. -/
theorem sourceRGSelectedAxisRow_nonneg
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (κ s : ℝ)
    (endpoints : (JetLeg × (ℤ × ℤ)) × (JetLeg × (ℤ × ℤ)))
    (moveBlack : Bool) (u : ℤ × ℤ) :
    0 ≤ sourceRGSelectedAxisRow g κ s endpoints moveBlack u := by
  unfold sourceRGSelectedAxisRow jetKernelOneStepLineWeight
  exact add_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
    (Finset.sum_nonneg fun _ _ => by positivity)

/-- At fixed BBF history, a selected-line displacement is summed in the
same relative-position and anchor coordinates as the ordinary histories.
The marked child's first moment pays the only changed row. The other
rows use the original shell control (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGSelectedAxisRow_historySpatialSum_of_mass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ : ℝ}
    (S : SourceRGTreeRowControl g κ s c₁)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (v : {i : Fin (r + 1) // i ≠ root})
    (moveBlack : Bool)
    (u : {y : Fin (a.words root).length → JetLeg × (ℤ × ℤ) // (y (pivot root)).2 = 0} → ℤ × ℤ)
    {C : ℝ} (hC : 0 ≤ C) :
    let Y (i : Fin (r + 1)) := {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
      (y (pivot i)).2 = 0}
    let moment (y : Y root) := s * ‖rgIntegerDisplacement (u y)‖
    let row (y : (i : Fin (r + 1)) → Y i) (i : {i : Fin (r + 1) // i ≠ root})
        (t : ℤ × ℤ) :=
      if i = v then sourceRGSelectedAxisRow g κ s
        (jetKernelOneStepParentEndpoints a h root pivot y v t) moveBlack (u (y root))
      else jetKernelOneStepParentRow a g.value κ s root pivot h y i t
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
      (fun e => e.1.2) h.1.val
    let connected := (wickSpanningTrees_isTree h.1.property).connected
    (∀ y, Summable (row y v) ∧ (∑' t, row y v t) ≤ C * s * moment (y root)) →
    ∀ (A : (i : Fin (r + 1)) → Y i → ℝ) (N : Fin (r + 1) → ℝ)
      (F : (((i : Fin (r + 1)) → Y i) × {x : Fin (r + 1) → ℤ × ℤ // x root = 0}) → ℝ)
      (B : ℝ), 0 ≤ B →
      (∀ i y, 0 ≤ A i y) →
      (∀ i, i ≠ root → Summable (A i) ∧ (∑' y, A i y) ≤ N i) →
      (Summable (fun y => A root y * moment y) ∧
        (∑' y, A root y * moment y) ≤ N root) →
      (∀ z, 0 ≤ F z) →
      (∀ y x, F (y, x) ≤ B * (∏ i, A i (y i)) *
        ∏ i, row y i (x.val i.val - x.val (renormalizedAnchorParent G connected root i))) →
      Summable F ∧ (∑' z, F z) ≤ B * (∏ i, N i) *
        ∏ _i : {i : Fin (r + 1) // i ≠ root}, (max C c₁ * s) := by
  classical
  intro Y moment row G connected hmark A N F B hB hA hord hN hF hpoint
  have hcap : 0 ≤ max C c₁ * s :=
    mul_nonneg (hC.trans (le_max_left _ _)) S.scale_pos.le
  have hOrdRow (y : (i : Fin (r + 1)) → Y i) (i : {i : Fin (r + 1) // i ≠ root})
      (hi : i ≠ v) :
      Summable (row y i) ∧ (∑' t, row y i t) ≤ max C c₁ * s := by
    have hRow := jetKernelOneStepParentRow_summable a g.value g.translate κ s (c₁ / s)
      S.line_summable S.line_bound root pivot h y i
    have hcancel : s ^ 2 * (c₁ / s) = c₁ * s := by
      rw [← mul_div_assoc, div_sq_cancel, mul_comm]
    have hle := (hRow.2.trans_eq hcancel).trans
      (mul_le_mul_of_nonneg_right (le_max_right C c₁) S.scale_pos.le)
    simpa only [row, ite_eq_right hi] using And.intro hRow.1 hle
  have hr (y : (i : Fin (r + 1)) → Y i) (i : {i : Fin (r + 1) // i ≠ root}) (t : ℤ × ℤ) :
      0 ≤ row y i t := by
    by_cases hi : i = v
    · simpa only [row, ite_eq_left hi] using sourceRGSelectedAxisRow_nonneg g κ s
        (jetKernelOneStepParentEndpoints a h root pivot y v t) moveBlack (u (y root))
    · simp only [row, ite_eq_right hi]
      unfold jetKernelOneStepParentRow jetKernelOneStepLineWeight
      positivity
  have hrs (y : (i : Fin (r + 1)) → Y i) (i : {i : Fin (r + 1) // i ≠ root}) :
      Summable (row y i) := by
    by_cases hi : i = v
    · subst i
      exact (hmark y).1
    · exact (hOrdRow y i hi).1
  have hm (y : Y root) : 0 ≤ moment y := mul_nonneg S.scale_pos.le (norm_nonneg _)
  have hprod (I J : Fintype {i : Fin (r + 1) // i ≠ root})
      (f : {i : Fin (r + 1) // i ≠ root} → ℝ) :
      (∏ i ∈ @Finset.univ _ I, f i) = ∏ i ∈ @Finset.univ _ J, f i := by
    rw [Subsingleton.elim I J]
  have hsum := sourceSelectedLine_graph_spatial_sum G connected root v A moment N hA hm
    (fun i hi => (hord i hi).1) (fun i hi => (hord i hi).2) hN.1 hN.2 row
    (fun _ => max C c₁ * s) (fun _ => hcap) hr hrs (fun y i hi => (hOrdRow y i hi).2)
    (fun y => (hmark y).2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C c₁) S.scale_pos.le) (hm (y root))))
    B hB F hF (fun y x => (hpoint y x).trans_eq (by
      congr 1
      exact hprod _ _ _))
  refine ⟨hsum.1, hsum.2.trans_eq ?_⟩
  congr 1
  exact hprod _ _ _

/-! ## Statement

The carrier is a single Wick history with its actual rooted graph and
parent coordinates. The mass of the marked child includes exactly one
dimensionless first moment. Ordinary child masses and ordinary shell row
bounds remain the same. A pointwise majorant bounded by these rows is
summable on the relative-configuration and anchor product. This is the
positive spatial sum within the one-source estimate in the proof of Proposition 5.31 [`prop:source-flow-bound`]. -/

end TiltedIsing.Impl.RG
