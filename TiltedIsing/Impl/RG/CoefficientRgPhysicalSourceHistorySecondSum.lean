-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistorySecondMove
import Mathlib.Tactic

/-! # Absolute spatial sum of the second selected move -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- Sum the white selected displacement with the black selected endpoint
already at the source. The white marked moment is charged to the root;
the ordinary shell-row mass of the black edge stays the same by
translation (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGSelectedHistory_afterSelectedMove_spatialSum_of_mass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ : ℝ}
    (S : SourceRGTreeRowControl g κ s c₁)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (v moved : {i : Fin (r + 1) // i ≠ root}) (source : ℤ × ℤ)
    (slot : Fin (a.words root).length) {C : ℝ} (hC : 0 ≤ C) :
    let Y (i : Fin (r + 1)) := {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
      (y (pivot i)).2 = 0}
    let X := {x : Fin (r + 1) → ℤ × ℤ // x root = 0}
    let b i := jetKernelOneStepParentBlackSlot a h root i
    let w i := jetKernelOneStepParentWhiteSlot a h root i
    let u (y : Y root) := (y.val slot).2 - source
    let row (y : (i : Fin (r + 1)) → Y i) (t : ℤ × ℤ) :=
      sourceRGSelectedAxisRow g κ s (jetKernelOneStepParentEndpoints a h root pivot y v t)
        false (u (y root))
    a.owner (b moved) = root →
    (a.words root).get slot = w v →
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
        let l i := ((z (b i)).1, if i = moved then source else (z (b i)).2)
        let m i := z (w i)
        jetPositionWeight κ s (Fin.cons source (fun j => (z (Fin.natAdd (q + q) j)).2)) *
          (s ^ 2 * ‖g.value (l v) ((m v).1, source) - g.value (l v) (m v)‖) *
          (∏ i ∈ Finset.univ.erase v, s ^ 2 * ‖g.value (l i) (m i)‖) *
          ∏ i, K i (yx.1 i)
      Summable F ∧ (∑' yx, F yx) ≤ (∏ i, N i) *
        ∏ _i : {i : Fin (r + 1) // i ≠ root}, (max C c₁ * s) := by
  intro Y X b w u row hblack hslot hrow K N A hK hOrd hMark F
  let shift (y : (i : Fin (r + 1)) → Y i) (i : {i : Fin (r + 1) // i ≠ root}) :=
    if i = moved then source - (jetKernelOneStepRelativeOccurrence a pivot y (b i)).2 else 0
  have hwhite : a.owner (w v) = root := by
    rw [← hslot]
    exact a.support root _ (List.get_mem _ _)
  have hne := (sourceRGMarkedParentLines_ne a h root moved v hblack hwhite).symm
  have hA (i : Fin (r + 1)) (y : Y i) : 0 ≤ A i y := by
    apply mul_nonneg (hK i y)
    split <;> exact Real.exp_nonneg _
  have hF (yx : ((i : Fin (r + 1)) → Y i) × X) : 0 ≤ F yx := by
    dsimp only [F]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _)
      (mul_nonneg (sq_nonneg _) (norm_nonneg _)))
      (Finset.prod_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)))
      (Finset.prod_nonneg fun i _ => hK i (yx.1 i))
  have hs' := sourceRGSelectedAxisRow_historySpatialSum_of_shifted_mass S a h root pivot v
    false u hC (by intro y; simpa only [ite_true] using hrow y)
    shift A N F 1 zero_le_one hA hOrd hMark hF
  simp only [one_mul] at hs'
  apply hs'
  intro y x
  let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
    a root pivot).symm (y,x)).val
  have hsite : (z (w v)).2 = ((y root).val slot).2 := by
    have hz := congrArg Prod.snd (jetKernelOneStepSpatialEquiv_symm_word a root pivot y x root slot)
    simpa only [z, hslot, x.property, add_zero] using hz
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
    (fun e => e.1.2) h.1.val
  let P := renormalizedAnchorParent G (wickSpanningTrees_isTree h.1.property).connected root
  let t (i : {i : Fin (r + 1) // i ≠ root}) := x.val i.val - x.val (P i)
  let ordinary i := jetKernelOneStepParentRow a g.value κ s root pivot h y i (t i - shift y i)
  let rows (i : {i : Fin (r + 1) // i ≠ root}) :=
    if i = v then row y (t i - shift y i) else ordinary i
  have ht := sourceRGSelectedHistory_afterSelectedMove_weighted_product_le
    g a h root pivot y x v moved source κ s S.kappa_nonneg S.scale_pos.le hblack hwhite
  have hrows : (∏ i, rows i) = row y (t v) * ∏ i ∈ Finset.univ.erase v, ordinary i := by
    rw [← Finset.mul_prod_erase Finset.univ rows (Finset.mem_univ v)]
    have hv : rows v = row y (t v) := by simp only [rows, ite_true, shift, ite_eq_right hne, sub_zero]
    rw [hv]
    congr 1
    exact Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)
  dsimp only at ht
  have harg :
      (((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
        a root pivot).symm (y,x)).val (jetKernelOneStepParentWhiteSlot a h root v)).2 =
      ((y root).val slot).2 := hsite
  rw [harg] at ht
  have hKprod : 0 ≤ ∏ i, K i (y i) := Finset.prod_nonneg fun i _ => hK i (y i)
  have ht' := mul_le_mul_of_nonneg_right ht hKprod
  refine ht'.trans_eq ?_
  change _ = (∏ i, A i (y i)) * ∏ i, rows i
  rw [hrows]
  simp only [A, Finset.prod_mul_distrib, row, u, ordinary, t, P, G, shift, b]
  ring

end TiltedIsing.Impl.RG
