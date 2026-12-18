-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickNormalizedGram

import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveCoordinates
import Mathlib.Tactic

/-! # A normalized comparison block on actual centered parent coordinates -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators TensorProduct InnerProductSpace

/-- Use the black-minus-white displacement of each selected line as its
coordinate. The parent's anchor difference accounts for the relative
position of each of the line's actual occurrences and its orientation. -/
@[expose] noncomputable def wickSineLineAnchors {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) d pivot)
    (x : Fin (r + 1) → Pt) : {x : Fin (r + 1) → Pt // x root = 0} :=
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
    (fun e : ForestPair (Fin (r + 1)) => e.1.2) h.1.val
  let ht := (wickSpanningTrees_isTree h.1.property).connected
  renormalizedGraphAnchorEquiv G ht root fun v =>
    let b := jetKernelOneStepParentBlackSlot d h root v
    let w := jetKernelOneStepParentWhiteSlot d h root v
    let z := (jetKernelOneStepRelativeOccurrence d pivot y b).2 -
      (jetKernelOneStepRelativeOccurrence d pivot y w).2
    if d.owner b = v.val then x v.val - z else z - x v.val

/-- The constructed parent-anchor coordinates give precisely the
selected black-minus-white displacements, including reversed lines. -/
theorem wickSineLineAnchors_displacement {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) d pivot)
    (x : Fin (r + 1) → Pt) (v : {v : Fin (r + 1) // v ≠ root}) :
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root pivot).symm
      (y, wickSineLineAnchors d h root pivot y x)).val
    (z (jetKernelOneStepParentBlackSlot d h root v)).2 -
      (z (jetKernelOneStepParentWhiteSlot d h root v)).2 = x v.val := by
  intro z
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
    (fun e : ForestPair (Fin (r + 1)) => e.1.2) h.1.val
  let ht := (wickSpanningTrees_isTree h.1.property).connected
  let e := renormalizedGraphAnchorEquiv (X := Pt) G ht root
  let b := jetKernelOneStepParentBlackSlot d h root v
  let w := jetKernelOneStepParentWhiteSlot d h root v
  let w₀ := (jetKernelOneStepRelativeOccurrence d pivot y b).2 -
    (jetKernelOneStepRelativeOccurrence d pivot y w).2
  let pos := wickSineLineAnchors d h root pivot y x
  let f (v : {v : Fin (r + 1) // v ≠ root}) :=
    let b := jetKernelOneStepParentBlackSlot d h root v
    let w := jetKernelOneStepParentWhiteSlot d h root v
    let z := (jetKernelOneStepRelativeOccurrence d pivot y b).2 -
      (jetKernelOneStepRelativeOccurrence d pivot y w).2
    if d.owner b = v.val then x v.val - z else z - x v.val
  have hdiff : pos.val v.val - pos.val (renormalizedAnchorParent G ht root v) = f v :=
    congrFun (e.left_inv f) v
  have hl := jetKernelOneStep_parent_slot_owners d h root v
  change (z b).2 - (z w).2 = _
  simp_rw [z, jetKernelOneStepSpatialEquiv_symm_occurrence]
  change (jetKernelOneStepRelativeOccurrence d pivot y b).2 + pos.val (d.owner b) -
    ((jetKernelOneStepRelativeOccurrence d pivot y w).2 + pos.val (d.owner w)) = x v.val
  obtain (⟨hb, hw⟩ | ⟨hb, hw⟩) := hl
  · rw [hb, hw]
    calc
      _ = w₀ + (pos.val v.val - pos.val (renormalizedAnchorParent G ht root v)) := by dsimp [w₀]; abel
      _ = _ := by
        rw [hdiff]
        change w₀ + (if d.owner b = v.val then x v.val - w₀ else w₀ - x v.val) = _
        rw [if_pos hb]
        abel
  · have hne : d.owner b ≠ v.val := by
      rw [hb]
      exact fun he => (ne_of_lt (renormalizedAnchorParent_decreases G ht root v)) (congrArg
        (fun a => G.dist a root) he)
    rw [hb, hw]
    calc
      _ = w₀ - (pos.val v.val - pos.val (renormalizedAnchorParent G ht root v)) := by dsimp [w₀]; abel
      _ = _ := by
        rw [hdiff]
        change w₀ - (if d.owner b = v.val then x v.val - w₀ else w₀ - x v.val) = _
        rw [if_neg hne]
        abel

/-- The primitive comparison uses a unit mass at the root anchor and
one weighted signed line for each actual selected occurrence pair. -/
@[expose] noncomputable def wickSineParentBlockEdge
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (g : JetKernelOneStepPairingData p) (root : Fin (r + 1)) (κ s : ℝ)
    (a b : Fin q → Option (Fin 2)) (l m : Fin q → JetLeg)
    (v : Fin (r + 1)) (x : Pt) : ℂ :=
  if hv : v = root then if x = 0 then 1 else 0
  else
    let k := jetKernelOneStepParentLineIndex h.1.val h.1.property root ⟨v, hv⟩
    let i := jetKernelOneStepHistoryBlackEmbedding h.2.val k
    let j := jetKernelOneStepHistoryWhiteEmbedding h.2.val k
    sineWickCovariance g.value (a i) (b j) (l i, x) (m j, 0) *
      (Real.exp (κ * conditionalRGScaledEdgeLength s x 0) : ℂ)

/-- The edge mass for each comparison row is supplied by its own primitive
line estimate, while the pinned root contributes exactly one. -/
theorem wickSineParentBlockEdge_summable
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (g : JetKernelOneStepPairingData p) (root : Fin (r + 1)) (κ s : ℝ)
    (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (a b : Fin q → Option (Fin 2)) (l m : Fin q → JetLeg)
    (B : Fin q → Fin q → ℝ)
    (hB : ∀ i j,
      let F (x : Pt) := ‖sineWickCovariance g.value (a i) (b j) (l i, x) (m j, 0)‖ *
        jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
      Summable F ∧ (∑' x, F x) ≤ B i j)
    (v : Fin (r + 1)) :
    let P x := ‖wickSineParentBlockEdge d h g root κ s a b l m v x‖
    let bound := if hv : v = root then 1 else
      let k := jetKernelOneStepParentLineIndex h.1.val h.1.property root ⟨v, hv⟩
      B (jetKernelOneStepHistoryBlackEmbedding h.2.val k)
        (jetKernelOneStepHistoryWhiteEmbedding h.2.val k)
    Summable P ∧ (∑' x, P x) ≤ bound := by
  intro P bound
  by_cases hv : v = root
  · have he (x : Pt) : P x = if x = 0 then 1 else 0 := by
      by_cases hx : x = 0 <;> simp [P, wickSineParentBlockEdge, hv, hx]
    have hp : HasSum P 1 := (hasSum_ite_eq (0 : Pt) (1 : ℝ)).congr_fun (fun x => he x)
    exact ⟨hp.summable, hp.tsum_eq.le.trans (by simp [bound, hv])⟩
  · let k := jetKernelOneStepParentLineIndex h.1.val h.1.property root ⟨v, hv⟩
    let i := jetKernelOneStepHistoryBlackEmbedding h.2.val k
    let j := jetKernelOneStepHistoryWhiteEmbedding h.2.val k
    obtain ⟨hg, hb⟩ := hB i j
    have hp (x : Pt) :
        P x ≤ ‖sineWickCovariance g.value (a i) (b j) (l i, x) (m j, 0)‖ *
          jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x := by
      dsimp only [P, wickSineParentBlockEdge]
      rw [dite_eq_right hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [sub_zero] using sourceWickEdgeWeight_le_lineWeight κ s hκ hs x 0)
        (norm_nonneg _)
    have he := hg.of_nonneg_of_le (fun _ => norm_nonneg _) hp
    exact ⟨he, (he.tsum_le_tsum hp hg).trans (by simpa only [bound, dite_eq_right hv] using hb)⟩

/-- A normalized positive block for any fixed actual child-relative
configuration and complete label of the sine Wick row. The interpolation
parameter can depend on the displacement word. The residual factors reproduce the original centered matrix
after row and column extraction, and the line functions are the original
weighted signed lines on their independent displacement coordinates. -/
theorem wickSineParentBlock_hasInfiniteNormalizedInputs_of_rows
    {p : Fin 2 → ℝ × ℝ} {r q n gap : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ radius : ℝ}
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (hS : S.HasDisplacementBound radius) (hr : 0 < radius) (hκ : 0 ≤ κ)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) d pivot)
    (a b : Fin q → Option (Fin 2)) (l m : Fin q → JetLeg)
    (B : Fin q → Fin q → ℝ) (hBpos : ∀ i j, 0 < B i j)
    (hB : ∀ i j,
      let F (x : Pt) := ‖sineWickCovariance g.value (a i) (b j) (l i, x) (m j, 0)‖ *
        jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
      Summable F ∧ (∑' x, F x) ≤ B i j)
    (t : (Fin (r + 1) → Pt) → h.1.val → ℝ) (child : Fin (r + 1) → ℂ) (N : Fin (r + 1) → ℝ)
    (hNpos : ∀ i, 0 < N i) (hN : ∀ i, ‖child i‖ ≤ N i)
    (loss : ℝ) (ζ : Fin (gap + 1) → ℂ) (hζ : ∀ i, ‖ζ i‖ ≤ (2 : ℝ) ^ loss) :
    letI shellNormedGroup := S.normedGroup
    letI shellInnerSpace := S.innerSpace
    let H := S.gramSpace ⊗[ℂ] EuclideanSpace ℂ (Fin (r + 1))
    let m₀ := q - h.1.val.toList.length
    let dl i := Real.sqrt (cΓ * s) * ((a i).elim 1 (fun _ => radius) * s ^ (l i).2.order)
    let dr j := Real.sqrt (cΓ * s) * ((b j).elim 1 (fun _ => radius) * s ^ (m j).2.order)
    let edgeBudget (v : Fin (r + 1)) :=
      if hv : v = root then 1 else
        let k := jetKernelOneStepParentLineIndex h.1.val h.1.property root ⟨v, hv⟩
        B (jetKernelOneStepHistoryBlackEmbedding h.2.val k) (jetKernelOneStepHistoryWhiteEmbedding h.2.val k)
    let z (x : Fin (r + 1) → Pt) :=
      ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root pivot).symm
        (y, wickSineLineAnchors d h root pivot y x)).val
    ∃ L U : (Fin (r + 1) → Pt) → Fin m₀ → H,
      let V : ShortMemorySpatialVertexData Pt H n gap :=
        { branches := r + 1
          loops := m₀
          edge := fun i x => ((edgeBudget i : ℂ)⁻¹) * wickSineParentBlockEdge d h g root κ s a b l m i x
          child := fun i _ => ((N i : ℂ)⁻¹) * child i
          length := fun _ _ => 0
          phase := fun _ => (2 : ℝ) ^ (-((gap : ℝ) + 1))
          left := L
          right := U
          normalization := ζ }
      V.HasInfiniteNormalizedInputs loss ∧
      ∀ (x : Fin (r + 1) → Pt) i j,
        let C : Matrix (Fin q) (Fin q) ℂ := fun i j =>
          sineWickCovariance g.value (a i) (b j)
            (l i, (z x (Fin.castAdd n (Fin.castAdd q i))).2)
            (m j, (z x (Fin.castAdd n (Fin.natAdd q j))).2)
        wickResidualMatrix h.1.val d.blackVertex d.whiteVertex C (t x) h.2.val i j =
          ((dl (contractionResidualBlack h.2.val i) * dr (contractionResidualWhite h.2.val j) : ℝ) : ℂ) *
            ⟪L x i, U x j⟫_ℂ := by
  let shellNormedGroup := S.normedGroup
  let shellInnerSpace := S.innerSpace
  intro H m₀ dl dr edgeBudget z
  have hgram (x : Fin (r + 1) → Pt) := wickSineResidual_normalizedGram S hS hr h.1.val
    d.blackVertex d.whiteVertex (t x) h.2.val a b l m
  choose L U hL hU he using hgram
  let xb (x : Fin (r + 1) → Pt) (i : Fin q) := (z x (Fin.castAdd n (Fin.castAdd q i))).2
  let xw (x : Fin (r + 1) → Pt) (j : Fin q) := (z x (Fin.castAdd n (Fin.natAdd q j))).2
  refine ⟨fun x => L x (xb x), fun x => U x (xw x), ?_, fun x i j => he x (xb x) (xw x) i j⟩
  let row := wickSineParentBlockEdge d h g root κ s a b l m
  have hrpos v : 0 < edgeBudget v := by
    dsimp only [edgeBudget]
    split_ifs
    · exact zero_lt_one
    · exact hBpos _ _
  have hrs v := wickSineParentBlockEdge_summable d h g root κ s hκ S.scale_pos.le a b l m B hB v
  simp only [ShortMemorySpatialVertexData.HasInfiniteNormalizedInputs, add_zero, one_pow, mul_one,
    abs_of_nonneg (Real.rpow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) _), Finset.prod_const_one]
  refine ⟨fun _ _ => le_rfl, ?_, ?_, ?_, fun x i => hL x (xb x) i, fun x j => hU x (xw x) j,
    fun _ => le_rfl, hζ⟩
  · intro v
    simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hrpos v).le]
    exact (hrs v).1.mul_left _
  · intro v
    simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hrpos v).le, tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left (hrs v).2 (inv_nonneg.mpr (hrpos v).le)).trans_eq
      (inv_mul_cancel₀ (hrpos v).ne')
  · intro i x
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hNpos i).le]
    exact (mul_le_mul_of_nonneg_left (hN i) (inv_nonneg.mpr (hNpos i).le)).trans_eq
      (inv_mul_cancel₀ (hNpos i).ne')

end TiltedIsing.Impl.RG.Packet3
