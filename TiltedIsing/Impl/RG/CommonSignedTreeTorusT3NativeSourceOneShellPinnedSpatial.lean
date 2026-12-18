-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPinnedChildMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceSourcedSpatial

/-! # Mixed child summation over complete sourced chart placements -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- Sum all relative configurations and anchors of one history. The
helpers for pinned children are integrated over both their relative
configurations and their absolute anchors. Bulk children require only the
relative mass, and the sourced root is integrated once. -/
theorem sourcedGraphSpatialTsum_of_mixedProfiles
    {X V : Type*} [AddCommGroup X] [Fintype V] [DecidableEq V]
    {Y : V → Type*}
    (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (pins : Finset {i : V // i ≠ root})
    (A : (i : V) → Y i → X → ℝ) (hA : ∀ i y t, 0 ≤ A i y t)
    (bulk : (i : V) → Y i → ℝ) (N : V → ℝ)
    (hdom : ∀ i : {i : V // i ≠ root}, i ∉ pins → ∀ y t, A i.val y t ≤ bulk i.val y)
    (hBulkSum : ∀ i : {i : V // i ≠ root}, i ∉ pins → Summable (bulk i.val))
    (hPinnedSum : ∀ i : pins, Summable (fun v : Y i.val.val × X => A i.val.val v.1 v.2))
    (hRootSum : Summable (fun v : Y root × X => A root v.1 v.2))
    (hBulk : ∀ i : {i : V // i ≠ root}, i ∉ pins → (∑' y, bulk i.val y) ≤ N i.val)
    (hPinned : ∀ i : pins, (∑' v : Y i.val.val × X, A i.val.val v.1 v.2) ≤ N i.val.val)
    (hRoot : (∑' v : Y root × X, A root v.1 v.2) ≤ N root)
    (row : ((i : V) → Y i) → {i : V // i ≠ root} → X → ℝ)
    (P B : {i : V // i ≠ root} → ℝ)
    (hP₀ : ∀ i, 0 ≤ P i) (hB₀ : ∀ i, 0 ≤ B i)
    (hrow : ∀ y i x, 0 ≤ row y i x)
    (hP : ∀ y i, i ∈ pins → ∀ x, row y i x ≤ P i)
    (hRowSum : ∀ y i, i ∉ pins → Summable (row y i))
    (hB : ∀ y i, i ∉ pins → (∑' x, row y i x) ≤ B i) :
    let Z := {x : V → X // x root = 0}
    let L (y : (i : V) → Y i) (x : Z) :=
      ∏ i, row y i (x.val i.val - x.val (renormalizedAnchorParent G hc root i))
    let F (u : (((i : V) → Y i) × X) × Z) :=
      (∏ i, A i (u.1.1 i) (u.2.val i + u.1.2)) * L u.1.1 u.2
    Summable F ∧ (∑' u, F u) ≤
      (∏ i, N i) * ((∏ i ∈ pins, P i) *
        ∏ i : {i : {i : V // i ≠ root} // i ∉ pins}, B i.val) := by
  intro Z L F
  let K := (∏ i ∈ pins, P i) * ∏ i : {i : {i : V // i ≠ root} // i ∉ pins}, B i.val
  have hK : 0 ≤ K := mul_nonneg (Finset.prod_nonneg fun i _ => hP₀ i)
    (Finset.prod_nonneg fun i _ => hB₀ i.val)
  let C (i : {i : V // i ≠ root}) (y : Y i.val) :=
    if i ∈ pins then ∑' x, A i.val y x else bulk i.val y
  have hC₀ (i : {i : V // i ≠ root}) (y : Y i.val) : 0 ≤ C i y := by
    by_cases h : i ∈ pins
    · simpa only [C, ite_eq_left h] using tsum_nonneg (fun x => hA i.val y x)
    · exact (hA i.val y 0).trans (by simpa only [C, ite_eq_right h] using hdom i h y 0)
  have hC (i : {i : V // i ≠ root}) : Summable (C i) ∧ (∑' y, C i y) ≤ N i.val := by
    by_cases h : i ∈ pins
    · have hsum := hPinnedSum ⟨i, h⟩
      have h₁ : Summable (fun y => ∑' x, A i.val y x) := hsum.prod
      have h₂ := hsum.tsum_prod
      simp only [C, ite_eq_left h]
      exact ⟨h₁, h₂.ge.trans (hPinned ⟨i, h⟩)⟩
    · simpa only [C, ite_eq_right h] using And.intro (hBulkSum i h) (hBulk i h)
  let D (i : V) (v : Y i × X) :=
    if h : i = root then A i v.1 v.2 else C ⟨i, h⟩ v.1 * (if v.2 = 0 then 1 else 0)
  have hD₀ (i : V) (v : Y i × X) : 0 ≤ D i v := by
    by_cases h : i = root
    · simpa only [D, dite_eq_left h] using hA i v.1 v.2
    · simp only [D, dite_eq_right h]
      exact mul_nonneg (hC₀ ⟨i, h⟩ v.1) (by split_ifs <;> norm_num)
  have hD (i : V) : Summable (D i) ∧ (∑' v, D i v) ≤ N i := by
    by_cases h : i = root
    · subst i
      have hEq : D root = fun v => A root v.1 v.2 := by
        funext v
        unfold D
        split
        · rfl
        · contradiction
      rw [hEq]
      exact ⟨hRootSum, hRoot⟩
    · simp only [D, dite_eq_right h]
      have hx := sourced_extend_zero_summable (X := X) (C ⟨i, h⟩) (hC ⟨i, h⟩).1
      exact ⟨hx.1, hx.2.le.trans (hC ⟨i, h⟩).2⟩
  let lift (u : ((i : V) → Y i) × X) (i : V) : Y i × X :=
    (u.1 i, if i = root then u.2 else 0)
  have hLift : Function.Injective lift := by
    intro u v h
    apply Prod.ext
    · exact funext fun i => congrArg Prod.fst (congrFun h i)
    · simpa only [lift, ite_true] using congrArg Prod.snd (congrFun h root)
  let M (u : ((i : V) → Y i) × X) := ∏ i, D i (lift u i)
  have hProd := jetKernelOneStep_fintype_product_rows D N hD₀
    (fun i => (hD i).1) (fun i => (hD i).2)
  have hM₀ (u) : 0 ≤ M u := Finset.prod_nonneg fun i _ => hD₀ i _
  have hMsum : Summable M := hProd.1.comp_injective hLift
  have hM : (∑' u, M u) ≤ ∏ i, N i :=
    (tsum_comp_le_tsum_of_inj hProd.1
      (fun w => Finset.prod_nonneg fun i _ => hD₀ i (w i)) hLift).trans hProd.2
  have hMfactor (y : (i : V) → Y i) (t : X) :
      M (y, t) = (A root (y root) t * ∏ i ∈ pinsᶜ, bulk i.val (y i.val)) *
        (∏ i : pins, ∑' x, A i.val.val (y i.val.val) x) := by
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
    have hFixed : (∏ i ∈ pins, C i (y i.val)) = ∏ i : pins, ∑' x, A i.val.val (y i.val.val) x := by
      calc
        _ = ∏ i ∈ pins, ∑' x, A i.val (y i.val) x :=
          Finset.prod_congr rfl fun i hi => by simp only [C, ite_eq_left hi]
        _ = _ := (Finset.prod_coe_sort pins (fun i => ∑' x, A i.val (y i.val) x)).symm
    have hBulkEq : (∏ i ∈ pinsᶜ, C i (y i.val)) = ∏ i ∈ pinsᶜ, bulk i.val (y i.val) :=
      Finset.prod_congr rfl fun i hi => by simp only [C, ite_eq_right (Finset.mem_compl.mp hi)]
    rw [hFixed, hBulkEq]
    ring
  have hFib (u : ((i : V) → Y i) × X) :
      Summable (fun x => F (u, x)) ∧ (∑' x, F (u, x)) ≤ K * M u := by
    obtain ⟨y, t⟩ := u
    have h := sourcedGraphAnchor_tsum_le_of_mixedProfiles G hc root pins t (row y) P B
      (hrow y) (fun i hi => hP y i hi) (fun i hi => hRowSum y i hi) (fun i hi => hB y i hi)
      (fun i => A i (y i)) (fun i => bulk i.val (y i.val)) (fun i x => hA i (y i) x)
      (fun i hi x => hdom i hi (y i.val) x) (fun i => (hPinnedSum i).prod_factor (y i.val.val))
    refine ⟨h.1, h.2.trans_eq ?_⟩
    rw [hMfactor]
    ring
  have hF₀ (u) : 0 ≤ F u := mul_nonneg (Finset.prod_nonneg fun i _ => hA i _ _)
    (Finset.prod_nonneg fun i _ => hrow _ i _)
  have hOuter : Summable (fun u => ∑' x, F (u, x)) :=
    (hMsum.mul_left K).of_nonneg_of_le (fun u => tsum_nonneg fun x => hF₀ (u, x))
      (fun u => (hFib u).2)
  have hSum : Summable F :=
    (summable_prod_of_nonneg hF₀).2 ⟨fun u => (hFib u).1, hOuter⟩
  refine ⟨hSum, ?_⟩
  rw [hSum.tsum_prod]
  calc
    _ ≤ ∑' u, K * M u := hOuter.tsum_le_tsum (fun u => (hFib u).2) (hMsum.mul_left K)
    _ ≤ _ := by rw [tsum_mul_left, mul_comm K]; exact mul_le_mul_of_nonneg_right hM hK

end TiltedIsing.Impl.RG
