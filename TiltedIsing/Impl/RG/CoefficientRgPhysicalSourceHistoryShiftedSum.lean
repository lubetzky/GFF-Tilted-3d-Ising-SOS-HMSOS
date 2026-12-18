-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistorySelectedCost
import Mathlib.Tactic

/-! # Translating parent rows in the centered BBF history -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- Two contracted legs of the same marked child cannot occupy opposite
ends of a selected line. A selected line connects its child vertex to a
distinct parent (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGMarkedParentLines_ne
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (v w : {i : Fin (r + 1) // i ≠ root})
    (hb : a.owner (jetKernelOneStepParentBlackSlot a h root v) = root)
    (hw : a.owner (jetKernelOneStepParentWhiteSlot a h root w) = root) : v ≠ w := by
  rintro rfl
  rcases jetKernelOneStep_parent_slot_owners a h root v with ⟨hchild, _⟩ | ⟨_, hchild⟩
  · exact v.property (hchild.symm.trans hb)
  · exact v.property (hchild.symm.trans hw)

/-- The second selected displacement is summed with the first line already
translated in its parent anchor. The selected row keeps its original anchor
variable. The shift can depend on the entire relative configuration and costs
nothing in the absolute spatial sum (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGSelectedAxisRow_historySpatialSum_of_shifted_mass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ : ℝ}
    (S : SourceRGTreeRowControl g κ s c₁)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (v : {i : Fin (r + 1) // i ≠ root}) (moveBlack : Bool)
    (u : {y : Fin (a.words root).length → JetLeg × (ℤ × ℤ) // (y (pivot root)).2 = 0} → ℤ × ℤ)
    {C : ℝ} (hC : 0 ≤ C) :
    let Y (i : Fin (r + 1)) := {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
      (y (pivot i)).2 = 0}
    let X := {x : Fin (r + 1) → ℤ × ℤ // x root = 0}
    let moment (y : Y root) := s * ‖rgIntegerDisplacement (u y)‖
    let row (y : (i : Fin (r + 1)) → Y i) (i : {i : Fin (r + 1) // i ≠ root})
        (t : ℤ × ℤ) :=
      if i = v then sourceRGSelectedAxisRow g κ s
        (jetKernelOneStepParentEndpoints a h root pivot y v t) moveBlack (u (y root))
      else jetKernelOneStepParentRow a g.value κ s root pivot h y i t
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
      (fun e => e.1.2) h.1.val
    let hc := (wickSpanningTrees_isTree h.1.property).connected
    (∀ y, Summable (row y v) ∧ (∑' t, row y v t) ≤ C * s * moment (y root)) →
    ∀ (shift : ((i : Fin (r + 1)) → Y i) → {i : Fin (r + 1) // i ≠ root} → ℤ × ℤ)
      (A : (i : Fin (r + 1)) → Y i → ℝ) (N : Fin (r + 1) → ℝ)
      (F : (((i : Fin (r + 1)) → Y i) × X) → ℝ) (B : ℝ),
      0 ≤ B → (∀ i y, 0 ≤ A i y) →
      (∀ i, i ≠ root → Summable (A i) ∧ (∑' y, A i y) ≤ N i) →
      (Summable (fun y => A root y * moment y) ∧
        (∑' y, A root y * moment y) ≤ N root) →
      (∀ z, 0 ≤ F z) →
      (∀ y x, F (y, x) ≤ B * (∏ i, A i (y i)) *
        ∏ i, row y i (x.val i.val - x.val (renormalizedAnchorParent G hc root i) - shift y i)) →
      Summable F ∧ (∑' z, F z) ≤ B * (∏ i, N i) *
        ∏ _i : {i : Fin (r + 1) // i ≠ root}, (max C c₁ * s) := by
  classical
  intro Y X moment row G hc hmark shift A N F B hB hA hOrd hMoment hF hpoint
  let E := (renormalizedGraphAnchorEquiv (X := ℤ × ℤ) G hc root).symm
  let T (y : (i : Fin (r + 1)) → Y i) : X ≃ X :=
    E.trans ((Equiv.subRight (shift y)).trans E.symm)
  have hT (y : (i : Fin (r + 1)) → Y i) (x : X) (i : {i : Fin (r + 1) // i ≠ root}) :
      (T y x).val i.val - (T y x).val (renormalizedAnchorParent G hc root i) =
        x.val i.val - x.val (renormalizedAnchorParent G hc root i) - shift y i := by
    change E (T y x) i = (E x - shift y) i
    simp [T]
  let U : (((i : Fin (r + 1)) → Y i) × X) ≃
      (((i : Fin (r + 1)) → Y i) × X) :=
    { toFun := fun z => (z.1, T z.1 z.2)
      invFun := fun z => (z.1, (T z.1).symm z.2)
      left_inv := fun z => Prod.ext rfl ((T z.1).symm_apply_apply z.2)
      right_inv := fun z => Prod.ext rfl ((T z.1).apply_symm_apply z.2) }
  let F' := F ∘ U.symm
  have hsum := sourceRGSelectedAxisRow_historySpatialSum_of_mass S a h root pivot v
    moveBlack u hC hmark A N F' B hB hA hOrd hMoment (fun z => hF _) (by
      intro y x
      have hp := hpoint y ((T y).symm x)
      have hre (i : {i : Fin (r + 1) // i ≠ root}) :
          ((T y).symm x).val i.val -
            ((T y).symm x).val (renormalizedAnchorParent G hc root i) - shift y i =
            x.val i.val - x.val (renormalizedAnchorParent G hc root i) := by
        rw [← hT y ((T y).symm x), Equiv.apply_symm_apply]
      simpa only [F', Function.comp_apply, show U.symm (y, x) = (y, (T y).symm x) from rfl,
        hre] using hp)
  exact ⟨U.symm.summable_iff.mp hsum.1, (U.symm.tsum_eq F).symm.trans_le hsum.2⟩

/-- A residual displacement or a retained phase contributes a factor
depending only on the marked child's relative configuration. All selected
lines use ordinary shell rows, possibly with a translated anchor argument
after a previous selected move (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGOrdinaryHistory_spatialSum_of_markedMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ : ℝ}
    (S : SourceRGTreeRowControl g κ s c₁)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length) :
    let Y (i : Fin (r + 1)) := {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
      (y (pivot i)).2 = 0}
    let X := {x : Fin (r + 1) → ℤ × ℤ // x root = 0}
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
      (fun e => e.1.2) h.1.val
    let hc := (wickSpanningTrees_isTree h.1.property).connected
    ∀ (shift : ((i : Fin (r + 1)) → Y i) → {i : Fin (r + 1) // i ≠ root} → ℤ × ℤ)
      (A : (i : Fin (r + 1)) → Y i → ℝ) (N : Fin (r + 1) → ℝ)
      (F : (((i : Fin (r + 1)) → Y i) × X) → ℝ) (B : ℝ),
      0 ≤ B → (∀ i y, 0 ≤ A i y) →
      (∀ i, Summable (A i) ∧ (∑' y, A i y) ≤ N i) →
      (∀ z, 0 ≤ F z) →
      (∀ y x, F (y, x) ≤ B * (∏ i, A i (y i)) *
        ∏ i, jetKernelOneStepParentRow a g.value κ s root pivot h y i
          (x.val i.val - x.val (renormalizedAnchorParent G hc root i) - shift y i)) →
      Summable F ∧ (∑' z, F z) ≤ B * (∏ i, N i) *
        ∏ _i : {i : Fin (r + 1) // i ≠ root}, (c₁ * s) := by
  intro Y X G hc shift A N F B hB hA hMass hF hpoint
  let row (y : (i : Fin (r + 1)) → Y i) (i : {i : Fin (r + 1) // i ≠ root}) (t : ℤ × ℤ) :=
    jetKernelOneStepParentRow a g.value κ s root pivot h y i (t - shift y i)
  have hn (y : (i : Fin (r + 1)) → Y i) (i : {i : Fin (r + 1) // i ≠ root}) (t : ℤ × ℤ) :
      0 ≤ row y i t := by
    unfold row jetKernelOneStepParentRow jetKernelOneStepLineWeight
    positivity
  have hrow (y : (i : Fin (r + 1)) → Y i) (i : {i : Fin (r + 1) // i ≠ root}) :
      Summable (row y i) ∧ (∑' t, row y i t) ≤ c₁ * s := by
    have hbase := jetKernelOneStepParentRow_summable a g.value g.translate κ s (c₁ / s)
      S.line_summable S.line_bound root pivot h y i
    have hcancel : s ^ 2 * (c₁ / s) = c₁ * s := by
      rw [← mul_div_assoc, div_sq_cancel, mul_comm]
    let e := Equiv.subRight (shift y i)
    exact ⟨e.summable_iff.mpr hbase.1,
      (e.tsum_eq _).trans_le (hbase.2.trans_eq hcancel)⟩
  have hprod (I J : Fintype {i : Fin (r + 1) // i ≠ root})
      (f : {i : Fin (r + 1) // i ≠ root} → ℝ) :
      (∏ i ∈ @Finset.univ _ I, f i) = ∏ i ∈ @Finset.univ _ J, f i := by
    rw [Subsingleton.elim I J]
  have hsum := jetKernelOneStep_graph_spatial_sum G hc root A N hA (fun i => (hMass i).1)
    (fun i => (hMass i).2) row (fun _ => c₁ * s)
    (fun _ => mul_nonneg S.line_pos.le S.scale_pos.le) hn
    (fun y i => (hrow y i).1) (fun y i => (hrow y i).2) B hB F hF (fun y x => (hpoint y x).trans_eq (by
      congr 1
      exact hprod _ _ _))
  refine ⟨hsum.1, hsum.2.trans_eq ?_⟩
  congr 1
  exact hprod _ _ _

end TiltedIsing.Impl.RG
