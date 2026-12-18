-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistoryRows
import Mathlib.Tactic

/-! # Summing the geometric contribution of one moved selected line -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- Sum the selected contribution on the actual anchored configuration
space. The ordinary vertices use their relative masses, and the marked
vertex pays one first moment. Its pivot slot and the direction of its
displacement are fixed by the selected edge. This is the selected-line
part of the spatial sum in the proof of Proposition 5.31 [`prop:source-flow-bound`]. -/
theorem sourceRGSelectedHistory_spatialSum_of_mass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ : ℝ}
    (S : SourceRGTreeRowControl g κ s c₁)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (v : {i : Fin (r + 1) // i ≠ root}) (source : ℤ × ℤ)
    (slot : Fin (a.words root).length) {C : ℝ} (hC : 0 ≤ C) :
    let Y (i : Fin (r + 1)) := {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
      (y (pivot i)).2 = 0}
    let X := {x : Fin (r + 1) → ℤ × ℤ // x root = 0}
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
      (fun e => e.1.2) h.1.val
    let P := renormalizedAnchorParent G (wickSpanningTrees_isTree h.1.property).connected root
    let b i := jetKernelOneStepParentBlackSlot a h root i
    let w i := jetKernelOneStepParentWhiteSlot a h root i
    let moveBlack := decide (a.owner (b v) ≠ v.val)
    let u (y : Y root) :=
      if moveBlack then source - (y.val slot).2 else (y.val slot).2 - source
    let row (y : (i : Fin (r + 1)) → Y i) (t : ℤ × ℤ) :=
      sourceRGSelectedAxisRow g κ s (jetKernelOneStepParentEndpoints a h root pivot y v t)
        moveBlack (u (y root))
    P v = root →
    (a.words root).get slot = (if moveBlack then b v else w v) →
    (∀ y, Summable (row y) ∧ (∑' t, row y t) ≤ C * s * (s * ‖rgIntegerDisplacement (u (y root))‖)) →
    ∀ (K : (i : Fin (r + 1)) → Y i → ℝ) (N : Fin (r + 1) → ℝ),
      let A (i : Fin (r + 1)) (y : Y i) := K i y *
        if i = root then jetPositionWeight κ s (Fin.cons source (fun j => (y.val j).2))
        else jetPositionWeight κ s (fun j => (y.val j).2)
      (∀ i y, 0 ≤ K i y) →
      (∀ i, i ≠ root → Summable (A i) ∧ (∑' y, A i y) ≤ N i) →
      (Summable (fun y => A root y * (s * ‖rgIntegerDisplacement (u y)‖)) ∧
        (∑' y, A root y * (s * ‖rgIntegerDisplacement (u y)‖)) ≤ N root) →
      let F (yx : ((i : Fin (r + 1)) → Y i) × X) :=
        let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
          a root pivot).symm yx).val
        let l := z (b v)
        let m := z (w v)
        let l' := (l.1, if moveBlack then source else l.2)
        let m' := (m.1, if moveBlack then m.2 else source)
        jetPositionWeight κ s (Fin.cons source (fun j => (z (Fin.natAdd (q + q) j)).2)) *
          (s ^ 2 * ‖g.value l' m' - g.value l m‖) *
          (∏ i ∈ Finset.univ.erase v, s ^ 2 * ‖g.value (z (b i)) (z (w i))‖) *
          ∏ i, K i (yx.1 i)
      Summable F ∧ (∑' yx, F yx) ≤ (∏ i, N i) *
        ∏ _i : {i : Fin (r + 1) // i ≠ root}, (max C c₁ * s) := by
  classical
  intro Y X G P b w moveBlack u row hv hslot hrow K N A hK hOrd hMark F
  have hA (i : Fin (r + 1)) (y : Y i) : 0 ≤ A i y := by
    apply mul_nonneg (hK i y)
    split <;> exact Real.exp_nonneg _
  have hF (yx : ((i : Fin (r + 1)) → Y i) × X) : 0 ≤ F yx := by
    dsimp only [F]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _)
      (mul_nonneg (sq_nonneg _) (norm_nonneg _)))
      (Finset.prod_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)))
      (Finset.prod_nonneg fun i _ => hK i (yx.1 i))
  have hh := sourceRGSelectedAxisRow_historySpatialSum_of_mass S a h root pivot
    v moveBlack u hC (by intro y; simpa only [ite_true] using hrow y)
    A N F 1 zero_le_one hA hOrd hMark hF
  have hpoint : Summable F ∧ (∑' yx, F yx) ≤
      1 * (∏ i, N i) * ∏ _i : {i : Fin (r + 1) // i ≠ root}, (max C c₁ * s) := by
    apply hh
    intro y x
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
      a root pivot).symm (y,x)).val
    have hsite :
        (z ((a.words root).get slot)).2 = ((y root).val slot).2 := by
      have hz := congrArg Prod.snd (jetKernelOneStepSpatialEquiv_symm_word a root pivot y x root slot)
      simpa only [z, x.property, add_zero] using hz
    rw [hslot] at hsite
    have ht := sourceRGSelectedAxisRow_history_weighted_product_le g a h root pivot y x v
      source κ s S.kappa_nonneg S.scale_pos.le hv
    dsimp only at ht
    have hd :
        (if moveBlack then source - (z (b v)).2 else (z (w v)).2 - source) = u (y root) := by
      by_cases hb : moveBlack = true
      · simp only [ite_eq_left hb] at hsite
        simp only [u, ite_eq_left hb, hsite]
      · simp only [ite_eq_right hb] at hsite
        simp only [u, ite_eq_right hb, hsite]
    rw [hd] at ht
    have hprod := Finset.prod_nonneg (s := (Finset.univ : Finset (Fin (r + 1))))
      (fun i _ => hK i (y i))
    have hterm := mul_le_mul_of_nonneg_right ht hprod
    dsimp only [F]
    apply hterm.trans_eq
    let t (i : {i : Fin (r + 1) // i ≠ root}) := x.val i.val - x.val (P i)
    let ordinary (i : {i : Fin (r + 1) // i ≠ root}) :=
      jetKernelOneStepParentRow a g.value κ s root pivot h y i (t i)
    let rows (i : {i : Fin (r + 1) // i ≠ root}) :=
      if i = v then row y (t i) else ordinary i
    have hrows : (∏ i, rows i) = row y (t v) * ∏ i ∈ Finset.univ.erase v, ordinary i := by
      rw [← Finset.mul_prod_erase Finset.univ rows (Finset.mem_univ v)]
      have hv' : rows v = row y (t v) := ite_eq_left rfl
      rw [hv']
      congr 1
      exact Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)
    change _ = (1 * ∏ i, A i (y i)) * ∏ i, rows i
    rw [hrows]
    simp only [one_mul, A, Finset.prod_mul_distrib]
    ring
  simpa only [one_mul] using hpoint

end TiltedIsing.Impl.RG
