-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceSelectedHistory
public import TiltedIsing.Impl.RG.JetKernelOneStepPositiveSum
import Mathlib.Tactic

/-! # Summation of a BBF spatial fiber with one marked selected row -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped BigOperators

private theorem prod_update_weighted_value {V : Type*} [Fintype V] {Y : V → Type*}
    (A : (i : V) → Y i → ℝ) (r : V) (m : Y r → ℝ) (y : (i : V) → Y i) :
    (∏ i, Function.update A r (fun x => A r x * m x) i (y i)) =
      (∏ i, A i (y i)) * m (y r) := by
  let A' : (i : V) → Y i → ℝ := Function.update A r (fun x => A r x * m x)
  change (∏ i, A' i (y i)) = _
  rw [← Finset.mul_prod_erase Finset.univ (fun i => A' i (y i)) (Finset.mem_univ r),
    ← Finset.mul_prod_erase Finset.univ (fun i => A i (y i)) (Finset.mem_univ r)]
  have hprod : (∏ i ∈ Finset.univ.erase r, A' i (y i)) =
      ∏ i ∈ Finset.univ.erase r, A i (y i) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [show A' i = A i from Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _]
  rw [hprod, show A' r (y r) = A r (y r) * m (y r) from by simp [A']]
  ac_rfl

private theorem sourceOneMarkedRow_graph_anchor_sum
    {X V Y : Type*} [AddCommGroup X] [Fintype V]
    (G : SimpleGraph V) (hc : G.Connected) (root : V) (v : {i : V // i ≠ root})
    (row : Y → {i : V // i ≠ root} → X → ℝ)
    (B : {i : V // i ≠ root} → ℝ) (moment : Y → ℝ)
    (hrow : ∀ y i x, 0 ≤ row y i x) (hrs : ∀ y i, Summable (row y i))
    (hrB : ∀ y i, i ≠ v → ∑' x, row y i x ≤ B i)
    (hrM : ∀ y, ∑' x, row y v x ≤ B v * moment y) (y : Y) :
    let R (x : {x : V → X // x root = 0}) :=
      ∏ i, row y i (x.val i.val - x.val (renormalizedAnchorParent G hc root i))
    Summable R ∧ (∑' x, R x) ≤ (∏ i, B i) * moment y := by
  intro R
  let bounds := Function.update B v (B v * moment y)
  have hb (i : {i : V // i ≠ root}) : ∑' x, row y i x ≤ bounds i := by
    by_cases hi : i = v
    · subst i
      simpa only [bounds, Function.update_self] using hrM y
    · simpa only [bounds, Function.update_of_ne hi] using hrB y i hi
  have h := renormalizedGraphAnchor_product_summable G hc root
    (row y) bounds (hrow y) (hrs y) hb
  have hprod : (∏ i, bounds i) = (∏ i, B i) * moment y := by
    rw [← Finset.mul_prod_erase Finset.univ bounds (Finset.mem_univ v),
      ← Finset.mul_prod_erase Finset.univ B (Finset.mem_univ v)]
    have hp : (∏ i ∈ Finset.univ.erase v, bounds i) = ∏ i ∈ Finset.univ.erase v, B i := by
      exact Finset.prod_congr rfl (fun i hi =>
        Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _)
    rw [hp, show bounds v = B v * moment y from Function.update_self _ _ _]
    ac_rfl
  exact ⟨h.1, h.2.trans_eq hprod⟩

private theorem sourceWeighted_fiber_sum {U Z : Type*}
    (A moment : U → ℝ) (N B D : ℝ)
    (hA : ∀ y, 0 ≤ A y) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hAm : Summable (fun y => A y * moment y))
    (hN : (∑' y, A y * moment y) ≤ N)
    (P : U → Z → ℝ) (hPs : ∀ y, Summable (P y))
    (hP : ∀ y, ∑' z, P y z ≤ B * moment y)
    (F : U × Z → ℝ) (hn : ∀ z, 0 ≤ F z)
    (hF : ∀ y z, F (y, z) ≤ D * A y * P y z) :
    Summable F ∧ (∑' z, F z) ≤ D * N * B := by
  have hfiber (y : U) : Summable (fun x => F (y, x)) :=
    ((hPs y).mul_left _).of_nonneg_of_le (fun x => hn (y, x)) (hF y)
  have hfiber_bound (y : U) :
      (∑' x, F (y, x)) ≤ (D * B) * (A y * moment y) := by
    calc
      _ ≤ ∑' x, (D * A y) * P y x :=
        (hfiber y).tsum_le_tsum (hF y) ((hPs y).mul_left _)
      _ = (D * A y) * ∑' x, P y x := tsum_mul_left
      _ ≤ (D * A y) * (B * moment y) :=
        mul_le_mul_of_nonneg_left (hP y) (mul_nonneg hD (hA y))
      _ = _ := by ac_rfl
  have hmajor := hAm.mul_left (D * B)
  have hout := hmajor.of_nonneg_of_le (fun y => tsum_nonneg fun x => hn (y, x)) hfiber_bound
  have hsum := (summable_prod_of_nonneg hn).mpr ⟨hfiber, hout⟩
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_prod]
  calc
    _ ≤ ∑' y, (D * B) * (A y * moment y) := hout.tsum_le_tsum hfiber_bound hmajor
    _ = (D * B) * ∑' y, A y * moment y := tsum_mul_left
    _ ≤ (D * B) * N := mul_le_mul_of_nonneg_left hN (mul_nonneg hD hB)
    _ = _ := mul_right_comm _ _ _

/-- Summing the anchors of a fixed Wick tree transfers the first moment
of its displaced selected row into the mass of the marked source child.
Only the row indexed by `v` has this moment. The other rows keep their
individual bounds, including any scale and jet factors. This sums the
joint relative-position and anchor series (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceSelectedLine_graph_spatial_sum
    {X V : Type*} [AddCommGroup X] [Fintype V] {Y : V → Type*}
    (G : SimpleGraph V) (hc : G.Connected) (root : V) (v : {i : V // i ≠ root})
    (A : (i : V) → Y i → ℝ) (moment : Y root → ℝ) (N : V → ℝ)
    (hA : ∀ i y, 0 ≤ A i y) (hm : ∀ y, 0 ≤ moment y)
    (hAs : ∀ i, i ≠ root → Summable (A i))
    (hN : ∀ i, i ≠ root → ∑' y, A i y ≤ N i)
    (hMark : Summable (fun y => A root y * moment y))
    (hNm : (∑' y, A root y * moment y) ≤ N root)
    (row : ((i : V) → Y i) → {i : V // i ≠ root} → X → ℝ)
    (B : {i : V // i ≠ root} → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hrow : ∀ y i x, 0 ≤ row y i x)
    (hrs : ∀ y i, Summable (row y i))
    (hrB : ∀ y i, i ≠ v → ∑' x, row y i x ≤ B i)
    (hrM : ∀ y, ∑' x, row y v x ≤ B v * moment (y root))
    (D : ℝ) (hD : 0 ≤ D)
    (F : (((i : V) → Y i) × {x : V → X // x root = 0}) → ℝ)
    (hn : ∀ z, 0 ≤ F z)
    (hF : ∀ y x, F (y, x) ≤ D * (∏ i, A i (y i)) *
      ∏ i, row y i (x.val i.val - x.val (renormalizedAnchorParent G hc root i))) :
    Summable F ∧ (∑' z, F z) ≤ D * (∏ i, N i) * ∏ i, B i := by
  let R (y : (i : V) → Y i) (x : {x : V → X // x root = 0}) :=
    ∏ i, row y i (x.val i.val - x.val (renormalizedAnchorParent G hc root i))
  let mass : (i : V) → Y i → ℝ :=
    Function.update A root (fun y => A root y * moment y)
  have hmass0 (i : V) (y : Y i) : 0 ≤ mass i y := by
    by_cases hi : i = root
    · subst i
      simpa only [mass, Function.update_self] using mul_nonneg (hA root y) (hm y)
    · simpa only [mass, Function.update_of_ne hi] using hA i y
  have hmass (i : V) : Summable (mass i) ∧ (∑' y, mass i y) ≤ N i := by
    by_cases hi : i = root
    · subst i
      simpa only [mass, Function.update_self] using And.intro hMark hNm
    · simpa only [mass, Function.update_of_ne hi] using And.intro (hAs i hi) (hN i hi)
  have hR (y : (i : V) → Y i) :
      Summable (R y) ∧ (∑' x, R y x) ≤ (∏ i, B i) * moment (y root) :=
    sourceOneMarkedRow_graph_anchor_sum G hc root v row B (fun y => moment (y root))
      hrow hrs hrB hrM y
  have hmprod (y : (i : V) → Y i) : (∏ i, mass i (y i)) =
      (∏ i, A i (y i)) * moment (y root) := by
    simpa only [mass] using prod_update_weighted_value A root moment y
  have hprod := jetKernelOneStep_fintype_product_rows mass N hmass0
    (fun i => (hmass i).1) (fun i => (hmass i).2)
  have hps : Summable (fun y : (i : V) → Y i => (∏ i, A i (y i)) * moment (y root)) :=
    hprod.1.congr hmprod
  have hpt : (∑' y : (i : V) → Y i, (∏ i, A i (y i)) * moment (y root)) ≤ ∏ i, N i :=
    (tsum_congr hmprod).symm.trans_le hprod.2
  exact sourceWeighted_fiber_sum (U := (i : V) → Y i) (Z := {x : V → X // x root = 0})
    (fun y => ∏ i, A i (y i)) (fun y => moment (y root))
    (∏ i, N i) (∏ i, B i) D (fun y => Finset.prod_nonneg fun i _ => hA i (y i))
    (Finset.prod_nonneg fun i _ => hB i) hD hps hpt R
    (fun y => (hR y).1) (fun y => (hR y).2) F hn hF

end TiltedIsing.Impl.RG
