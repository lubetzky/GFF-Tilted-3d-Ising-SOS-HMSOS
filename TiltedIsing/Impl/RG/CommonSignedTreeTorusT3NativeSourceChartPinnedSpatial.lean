-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPinnedChildMass

/-! # Mixed child summation over complete sourced chart placements -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- Sum all relative configurations and anchors of one history. The
helpers for pinned children are integrated over both their relative
configurations and their absolute anchors. Bulk children require only the
relative mass, and the sourced root is integrated once. -/
theorem sourcedGraphSpatialSum_of_mixedProfiles
    {X V : Type*} [AddCommGroup X] [Fintype X] [Fintype V] [DecidableEq V]
    {Y : V → Type*} [∀ i, Fintype (Y i)]
    (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (pins : Finset {i : V // i ≠ root})
    (A : (i : V) → Y i → X → ℝ) (hA : ∀ i y t, 0 ≤ A i y t)
    (bulk : (i : V) → Y i → ℝ) (N : V → ℝ)
    (hdom : ∀ i : {i : V // i ≠ root}, i ∉ pins → ∀ y t, A i.val y t ≤ bulk i.val y)
    (hBulk : ∀ i : {i : V // i ≠ root}, i ∉ pins → (∑ y, bulk i.val y) ≤ N i.val)
    (hPinned : ∀ i : pins, (∑ y, ∑ t, A i.val.val y t) ≤ N i.val.val)
    (hRoot : (∑ y, ∑ t, A root y t) ≤ N root)
    (row : ((i : V) → Y i) → {i : V // i ≠ root} → X → ℝ)
    (P B : {i : V // i ≠ root} → ℝ)
    (hP₀ : ∀ i, 0 ≤ P i) (hB₀ : ∀ i, 0 ≤ B i)
    (hrow : ∀ y i x, 0 ≤ row y i x)
    (hP : ∀ y i, i ∈ pins → ∀ x, row y i x ≤ P i)
    (hB : ∀ y i, i ∉ pins → (∑' x, row y i x) ≤ B i) :
    let Z := {x : V → X // x root = 0}
    let L (y : (i : V) → Y i) (x : Z) :=
      ∏ i, row y i (x.val i.val - x.val (renormalizedAnchorParent G hc root i))
    (∑ y : (i : V) → Y i, ∑ t : X, ∑ x : Z, (∏ i, A i (y i) (x.val i + t)) * L y x) ≤
      (∏ i, N i) * ((∏ i ∈ pins, P i) *
        ∏ i : {i : {i : V // i ≠ root} // i ∉ pins}, B i.val) := by
  intro Z L
  let K := (∏ i ∈ pins, P i) * ∏ i : {i : {i : V // i ≠ root} // i ∉ pins}, B i.val
  have hK : 0 ≤ K := mul_nonneg (Finset.prod_nonneg fun i _ => hP₀ i)
    (Finset.prod_nonneg fun i _ => hB₀ i.val)
  let C (i : {i : V // i ≠ root}) (y : Y i.val) :=
    if i ∈ pins then ∑ x, A i.val y x else bulk i.val y
  have hC₀ (i : {i : V // i ≠ root}) (y : Y i.val) : 0 ≤ C i y := by
    by_cases h : i ∈ pins
    · simpa only [C, ite_eq_left h] using Finset.sum_nonneg (fun x _ => hA i.val y x)
    · exact (hA i.val y 0).trans (by simpa only [C, ite_eq_right h] using hdom i h y 0)
  have hC (i : {i : V // i ≠ root}) : (∑ y, C i y) ≤ N i.val := by
    by_cases h : i ∈ pins
    · simpa only [C, ite_eq_left h] using hPinned ⟨i, h⟩
    · simpa only [C, ite_eq_right h] using hBulk i h
  let D (i : V) (v : Y i × X) :=
    if h : i = root then A i v.1 v.2 else C ⟨i, h⟩ v.1 * (if v.2 = 0 then 1 else 0)
  have hD₀ (i : V) (v : Y i × X) : 0 ≤ D i v := by
    by_cases h : i = root
    · simpa only [D, dite_eq_left h] using hA i v.1 v.2
    · simp only [D, dite_eq_right h]
      exact mul_nonneg (hC₀ ⟨i, h⟩ v.1) (by split_ifs <;> norm_num)
  have hD (i : V) : (∑ v, D i v) ≤ N i := by
    rw [Fintype.sum_prod_type]
    by_cases h : i = root
    · subst i
      simpa only [D, dite_eq_left rfl] using hRoot
    · simp only [D, dite_eq_right h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      exact hC ⟨i, h⟩
  let lift (u : ((i : V) → Y i) × X) (i : V) : Y i × X :=
    (u.1 i, if i = root then u.2 else 0)
  have hLift : Function.Injective lift := by
    intro u v h
    apply Prod.ext
    · exact funext fun i => congrArg Prod.fst (congrFun h i)
    · simpa only [lift, ite_true] using congrArg Prod.snd (congrFun h root)
  let M (u : ((i : V) → Y i) × X) := ∏ i, D i (lift u i)
  have hM : (∑ u, M u) ≤ ∏ i, N i := by
    calc
      _ ≤ ∑ w : (i : V) → Y i × X, ∏ i, D i (w i) :=
        by
          have h := tsum_comp_le_tsum_of_inj
            (Summable.of_finite (f := fun w : (i : V) → Y i × X => ∏ i, D i (w i)))
            (fun w => Finset.prod_nonneg fun i _ => hD₀ i (w i)) hLift
          simpa only [tsum_fintype, Function.comp_def, M] using h
      _ = ∏ i, ∑ v, D i v := (Fintype.prod_sum D).symm
      _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun v _ => hD₀ i v)
        (fun i _ => hD i)
  have hMfactor (y : (i : V) → Y i) (t : X) :
      M (y, t) = (A root (y root) t * ∏ i ∈ pinsᶜ, bulk i.val (y i.val)) *
        (∏ i : pins, ∑ x, A i.val.val (y i.val.val) x) := by
    let d (i : V) := D i (lift (y, t) i)
    have hRest : (∏ i : {i : V // i ≠ root}, d i.val) =
        ∏ i ∈ Finset.univ.erase root, d i :=
      (Finset.prod_subtype _ (fun i => by simp) d).symm
    change (∏ i, d i) = _
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ root), ← hRest]
    have hroot : d root = A root (y root) t := by simp only [d, D, dite_eq_left rfl, lift, ite_true]
    have hother (i : {i : V // i ≠ root}) : d i.val = C i (y i.val) := by
      simp only [d, D, dite_eq_right i.property, lift, ite_eq_right i.property, ite_true, mul_one]
    simp only [hroot, hother]
    rw [← Finset.prod_mul_prod_compl pins (fun i => C i (y i.val))]
    have hFixed : (∏ i ∈ pins, C i (y i.val)) = ∏ i : pins, ∑ x, A i.val.val (y i.val.val) x := by
      calc
        _ = ∏ i ∈ pins, ∑ x, A i.val (y i.val) x :=
          Finset.prod_congr rfl fun i hi => by simp only [C, ite_eq_left hi]
        _ = _ := (Finset.prod_coe_sort pins (fun i => ∑ x, A i.val (y i.val) x)).symm
    have hBulkEq : (∏ i ∈ pinsᶜ, C i (y i.val)) = ∏ i ∈ pinsᶜ, bulk i.val (y i.val) :=
      Finset.prod_congr rfl fun i hi => by simp only [C, ite_eq_right (Finset.mem_compl.mp hi)]
    rw [hFixed, hBulkEq]
    ring
  calc
    _ ≤ ∑ y : (i : V) → Y i, ∑ t : X, M (y, t) * K := by
      refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun t _ => ?_
      have h := sourcedGraphAnchor_sum_le_of_mixedProfiles G hc root pins t (row y) P B
        (hrow y) (fun i hi => hP y i hi) (fun i hi => hB y i hi)
        (fun i => A i (y i)) (fun i => bulk i.val (y i.val)) (fun i x => hA i (y i) x)
        (fun i hi x => hdom i hi (y i.val) x)
      refine h.trans_eq ?_
      rw [hMfactor]
      exact (mul_assoc _ _ _).symm
    _ = (∑ w, M w) * K := by rw [Finset.sum_mul, Fintype.sum_prod_type]
    _ ≤ _ := mul_le_mul_of_nonneg_right hM hK

end TiltedIsing.Impl.RG
