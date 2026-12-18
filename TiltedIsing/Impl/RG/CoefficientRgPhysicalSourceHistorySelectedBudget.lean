-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistorySecondCost
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistoryWhiteAfterResidual
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceSelectedRootMoment
import Mathlib.Tactic

/-! # Selected-line summation with a common marked moment mass -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- A selected difference with no selected black row already moved spends
one copy of the enlarged marked mass. The bound is in terms of the actual
area-scaled covariance array in the Wick history (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGSelectedHistory_spatialSum_of_markedMoment
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ C b : ℝ}
    (S : SourceRGTreeRowControl g κ s c₁) (hC : 0 ≤ C) (hb : 0 < b)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (v : {i : Fin (r + 1) // i ≠ root}) (source : ℤ × ℤ)
    (slot : Fin (a.words root).length) (black : Bool) :
    let e := jetKernelOneStepParentLineIndex h.1.val h.1.property root
    let vB := jetKernelOneStepParentBlackSlot a h root v
    let vW := jetKernelOneStepParentWhiteSlot a h root v
    let Y (i : Fin (r + 1)) := {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
      (y (pivot i)).2 = 0}
    let X := {x : Fin (r + 1) → ℤ × ℤ // x root = 0}
    let u (y : Y root) := if black then source - (y.val slot).2 else (y.val slot).2 - source
    let row (y : (i : Fin (r + 1)) → Y i) (t : ℤ × ℤ) :=
      sourceRGSelectedAxisRow g κ s (jetKernelOneStepParentEndpoints a h root pivot y v t)
        black (u (y root))
    (a.words root).get slot = (if black then vB else vW) →
    (∀ y, Summable (row y) ∧ (∑' t, row y t) ≤ C * s * (s * ‖rgIntegerDisplacement (u (y root))‖)) →
    ∀ (K : (j : Fin (r + 1)) → Y j → ℝ) (N : Fin (r + 1) → ℝ),
      let A (j : Fin (r + 1)) (y : Y j) :=
        K j y * jetPositionWeight κ s (fun t => (y.val t).2)
      let M (y : Y root) := K root y *
        jetPositionWeight (κ + b * Real.sqrt (Real.sqrt 2)) s
          (Fin.cons source (fun t => (y.val t).2))
      (∀ j y, 0 ≤ K j y) →
      (∀ j, j ≠ root → Summable (A j) ∧ (∑' y, A j y) ≤ N j) →
      Summable M → (∑' y, M y) ≤ N root →
      let F (yx : ((j : Fin (r + 1)) → Y j) × X) :=
        let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
          a root pivot).symm yx).val
        let i := jetKernelOneStepHistoryBlackEmbedding h.2.val (e v)
        let j := jetKernelOneStepHistoryWhiteEmbedding h.2.val (e v)
        let P : Matrix (Fin q) (Fin q) ℂ := fun f t =>
          g.value (z (sourceBlackBlock q n f)) (z (sourceWhiteBlock q n t))
        let Q := if black then
          P.updateRow i (fun t => g.value ((z (sourceBlackBlock q n i)).1, source)
            (z (sourceWhiteBlock q n t)))
          else P.updateCol j (fun f => g.value (z (sourceBlackBlock q n f))
            ((z (sourceWhiteBlock q n j)).1, source))
        jetPositionWeight κ s (Fin.cons source (fun t => (z (sourceRetainedBlock q n t)).2)) *
          ((s ^ 2) ^ r * sourceShellHistoryLineDifference h.2.val P Q (e v)) *
          ∏ j, K j (yx.1 j)
      Summable F ∧ (∑' yx, F yx) ≤ (2 / b ^ 2) * (∏ j, N j) *
        ∏ _j : {j : Fin (r + 1) // j ≠ root}, (max C c₁ * s) := by
  classical
  intro e vB vW Y X u row hslot hrow K N A M hK hA hM hSum F
  let J := 2 / b ^ 2
  let N₁ (j : Fin (r + 1)) := if j = root then J * N j else N j
  have howner : a.owner (if black then vB else vW) = root :=
    hslot ▸ a.support _ _ (List.get_mem _ _)
  obtain ⟨hparent, horientation⟩ := sourceRGSelectedParentLine_of_owner a h root (e v) black
    (by simpa only [e, Equiv.symm_apply_apply] using howner)
  simp only [e, Equiv.symm_apply_apply] at hparent horientation
  have hcharged := sourceRGSelectedRoot_charge_tsum_le
    (fun (y : Y root) t => (y.val t).2) slot source black κ S.scale_pos hb
    (K root) (hK root) hM hSum
  have huse := sourceRGSelectedHistory_spatialSum_of_mass S a h root pivot v source slot hC
    hparent (by simpa only [horientation] using hslot)
    (by simpa only [horientation] using hrow) K N₁
    hK (by intro j hj; simpa only [N₁, hj, ite_false, A] using hA j hj)
    (by simpa only [horientation, J, N₁, ite_true, u] using hcharged)
  simp only [horientation] at huse
  have hprod : (∏ j, N₁ j) = J * ∏ j, N j := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ root),
      ← Finset.mul_prod_erase Finset.univ N (Finset.mem_univ root)]
    simp only [N₁, ite_true]
    rw [mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)
  rw [hprod] at huse
  have hcongr {f : ((j : Fin (r + 1)) → Y j) × X → ℝ}
      (hf : Summable f ∧ (∑' yx, f yx) ≤ J * (∏ j, N j) *
        ∏ _j : {j : Fin (r + 1) // j ≠ root}, (max C c₁ * s))
      (heq : ∀ yx, F yx = f yx) : Summable F ∧ (∑' yx, F yx) ≤
        J * (∏ j, N j) * ∏ _j : {j : Fin (r + 1) // j ≠ root}, (max C c₁ * s) := by
    rwa [funext heq]
  refine hcongr huse ?_
  intro yx
  let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
    a root pivot).symm yx).val
  let W := jetPositionWeight κ s (Fin.cons source (fun t => (z (sourceRetainedBlock q n t)).2))
  let weight := ∏ j, K j (yx.1 j)
  calc
    _ = _ := congrArg (fun t : ℝ => W * t * weight) (sourceShellHistoryLineDifference_eq_parentProduct g a h root v z source black s)
    _ = _ := by
      simp only [mul_assoc]
      rfl

/-- The selected white displacement after a selected black move spends one
copy of the enlarged marked mass. Its covariance uses the already moved
black occurrence on the other parent row (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGSelectedHistory_afterSelectedMove_spatialSum_of_markedMoment
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ C b : ℝ}
    (S : SourceRGTreeRowControl g κ s c₁) (hC : 0 ≤ C) (hb : 0 < b)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (v moved : {i : Fin (r + 1) // i ≠ root}) (source : ℤ × ℤ)
    (slot : Fin (a.words root).length) :
    let e := jetKernelOneStepParentLineIndex h.1.val h.1.property root
    let bMoved := jetKernelOneStepParentBlackSlot a h root moved
    let vW := jetKernelOneStepParentWhiteSlot a h root v
    let Y (i : Fin (r + 1)) := {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
      (y (pivot i)).2 = 0}
    let X := {x : Fin (r + 1) → ℤ × ℤ // x root = 0}
    let u (y : Y root) := (y.val slot).2 - source
    let row (y : (i : Fin (r + 1)) → Y i) (t : ℤ × ℤ) :=
      sourceRGSelectedAxisRow g κ s (jetKernelOneStepParentEndpoints a h root pivot y v t)
        false (u (y root))
    a.owner bMoved = root →
    (a.words root).get slot = vW →
    (∀ y, Summable (row y) ∧ (∑' t, row y t) ≤ C * s * (s * ‖rgIntegerDisplacement (u (y root))‖)) →
    ∀ (K : (j : Fin (r + 1)) → Y j → ℝ) (N : Fin (r + 1) → ℝ),
      let A (j : Fin (r + 1)) (y : Y j) :=
        K j y * jetPositionWeight κ s (fun t => (y.val t).2)
      let M (y : Y root) := K root y *
        jetPositionWeight (κ + b * Real.sqrt (Real.sqrt 2)) s
          (Fin.cons source (fun t => (y.val t).2))
      (∀ j y, 0 ≤ K j y) →
      (∀ j, j ≠ root → Summable (A j) ∧ (∑' y, A j y) ≤ N j) →
      Summable M → (∑' y, M y) ≤ N root →
      let F (yx : ((j : Fin (r + 1)) → Y j) × X) :=
        let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
          a root pivot).symm yx).val
        let z₁ := Function.update z bMoved ((z bMoved).1, source)
        let j := jetKernelOneStepHistoryWhiteEmbedding h.2.val (e v)
        let P : Matrix (Fin q) (Fin q) ℂ := fun f t =>
          g.value (z₁ (sourceBlackBlock q n f)) (z (sourceWhiteBlock q n t))
        let Q := P.updateCol j (fun f => g.value (z₁ (sourceBlackBlock q n f))
          ((z (sourceWhiteBlock q n j)).1, source))
        jetPositionWeight κ s (Fin.cons source (fun t => (z (sourceRetainedBlock q n t)).2)) *
          ((s ^ 2) ^ r * sourceShellHistoryLineDifference h.2.val P Q (e v)) *
          ∏ j, K j (yx.1 j)
      Summable F ∧ (∑' yx, F yx) ≤ (2 / b ^ 2) * (∏ j, N j) *
        ∏ _j : {j : Fin (r + 1) // j ≠ root}, (max C c₁ * s) := by
  classical
  intro e bMoved vW Y X u row hmoved hslot hrow K N A M hK hA hM hSum F
  let J := 2 / b ^ 2
  let N₁ (j : Fin (r + 1)) := if j = root then J * N j else N j
  have hcharged := sourceRGSelectedRoot_charge_tsum_le
    (fun (y : Y root) t => (y.val t).2) slot source false κ S.scale_pos hb
    (K root) (hK root) hM hSum
  have huse := sourceRGSelectedHistory_afterSelectedMove_spatialSum_of_mass S
    a h root pivot v moved source slot hC hmoved hslot hrow K N₁
    hK (by intro j hj; simpa only [N₁, hj, ite_false, A] using hA j hj)
    (by simpa only [J, N₁, ite_true, u, Bool.false_eq_true, ite_false] using hcharged)
  have hprod : (∏ j, N₁ j) = J * ∏ j, N j := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ root),
      ← Finset.mul_prod_erase Finset.univ N (Finset.mem_univ root)]
    simp only [N₁, ite_true]
    rw [mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)
  rw [hprod] at huse
  have hcongr {f : ((j : Fin (r + 1)) → Y j) × X → ℝ}
      (hf : Summable f ∧ (∑' yx, f yx) ≤ J * (∏ j, N j) *
        ∏ _j : {j : Fin (r + 1) // j ≠ root}, (max C c₁ * s))
      (heq : ∀ yx, F yx = f yx) : Summable F ∧ (∑' yx, F yx) ≤
        J * (∏ j, N j) * ∏ _j : {j : Fin (r + 1) // j ≠ root}, (max C c₁ * s) := by
    rwa [funext heq]
  refine hcongr huse ?_
  intro yx
  let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
    a root pivot).symm yx).val
  let W := jetPositionWeight κ s (Fin.cons source (fun t => (z (sourceRetainedBlock q n t)).2))
  let weight := ∏ j, K j (yx.1 j)
  calc
    _ = _ := congrArg (fun t : ℝ => W * t * weight) (sourceShellHistoryLineDifference_afterBlack_eq_parentProduct g a h root v moved z source s)
    _ = _ := by
      simp only [mul_assoc]
      rfl

end TiltedIsing.Impl.RG
