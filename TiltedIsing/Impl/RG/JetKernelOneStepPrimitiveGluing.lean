-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveCoordinates
import Mathlib.Tactic

/-! # Exact measure factors in primitive norm gluing

 Every child mass carries one inverse area factor and
every parent row carries one area factor. These cancel before counting
histories or taking any spatial sums.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Reconstruction on an original local word slot. -/
theorem jetKernelOneStepSpatialEquiv_symm_word
    {r N : ℕ} (a : GaussianOccurrenceFamily (Fin r) N) (root : Fin r)
    (pivot : (i : Fin r) → Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
    (x : {x : Fin r → ℤ × ℤ // x root = 0}) (i : Fin r) (j : Fin (a.words i).length) :
    ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ) a root pivot).symm
      (y,x)).val ((a.words i).get j) =
      (((y i).val j).1, ((y i).val j).2 + x.val i) := by
  have hh := a.wordSlotsEquiv.symm_apply_apply ⟨i,j⟩
  change a.wordSlotsEquiv.symm ((a.words i).get j) = ⟨i,j⟩ at hh
  change (((y (a.wordSlotsEquiv.symm _).1).val (a.wordSlotsEquiv.symm _).2).1,
    ((y (a.wordSlotsEquiv.symm _).1).val (a.wordSlotsEquiv.symm _).2).2 +
      x.val (a.wordSlotsEquiv.symm _).1) = _
  rw [hh]

/-- The line-weight product in the original history's edge order. -/
@[expose] noncomputable def jetKernelOneStepHistoryLineWeight {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (κ s : ℝ)
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) : ℝ :=
  (s ^ 2) ^ r * ∏ k : Fin h.1.val.toList.length,
    jetKernelOneStepLineWeight κ s
      ((z (Fin.castAdd n (Fin.castAdd q
        (jetKernelOneStepHistoryBlackEmbedding h.2.val k)))).2 -
      (z (Fin.castAdd n (Fin.natAdd q
        (jetKernelOneStepHistoryWhiteEmbedding h.2.val k)))).2)

/-- The exact row identity required by the primitive norm datum, with
all area factors and the original selected covariance product. -/
theorem jetKernelOneStep_parent_rows_product {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (κ s : ℝ) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
    (x : {x : Fin (r + 1) → ℤ × ℤ // x root = 0}) :
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
      a root pivot).symm (y,x)).val
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
      (fun e => e.1.2) h.1.val
    ‖contractionCovarianceProduct
      (jetKernelOneStepCovariance g (fun i => z (Fin.castAdd n i))) h.2.val‖ *
        jetKernelOneStepHistoryLineWeight a κ s h z =
      ∏ v, jetKernelOneStepParentRow a g κ s root pivot h y v
        (x.val v.val - x.val (renormalizedAnchorParent G
          (wickSpanningTrees_isTree h.1.property).connected root v)) := by
  dsimp only
  simp_rw [jetKernelOneStepParentRow_eq a g ht]
  rw [Finset.prod_mul_distrib]
  have hcard : Fintype.card {v : Fin (r + 1) // v ≠ root} = r := by
    rw [Fintype.card_subtype_compl (fun v : Fin (r + 1) => v = root)]
    simp
  rw [Finset.prod_const, Finset.card_univ, hcard]
  rw [jetKernelOneStepHistoryLineWeight]
  rw [mul_left_comm]
  congr 1
  exact jetKernelOneStep_parent_row_product h.1.val h.1.property root h.2.val _ _

/-- W1–W2 for the scaled output and child weights. This is pointwise
on the actual spatial bijection, with no output estimate as a premise. -/
theorem jetKernelOneStep_scaled_weight_gluing {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
    (x : {x : Fin (r + 1) → ℤ × ℤ // x root = 0}) :
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
      a root pivot).symm (y,x)).val
    (s ^ 2)⁻¹ * jetPositionWeight κ s (fun i => (z (Fin.natAdd (q + q) i)).2) ≤
      (∏ i, (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => ((y i).val j).2)) *
        jetKernelOneStepHistoryLineWeight a κ s h z := by
  dsimp only
  let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
    a root pivot).symm (y,x)).val
  have hh := jetKernelOneStep_weight_history a h root (fun j => (z j).2) κ s hκ hs.le
  have hw (i : Fin (r + 1)) :
      jetPositionWeight κ s (fun j => (z ((a.words i).get j)).2) =
        jetPositionWeight κ s (fun j => ((y i).val j).2) := by
    change jetPositionWeight κ s (fun j =>
      (((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
        a root pivot).symm (y,x)).val ((a.words i).get j)).2) = _
    simp_rw [jetKernelOneStepSpatialEquiv_symm_word]
    simp only [jetPositionWeight, jetPositionDiameter_translate]
  simp_rw [hw] at hh
  apply (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (sq_nonneg s))).trans_eq
  simp only [jetKernelOneStepHistoryLineWeight, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hs0 : s ^ 2 ≠ 0 := pow_ne_zero _ hs.ne'
  have hc : ((s ^ 2)⁻¹) ^ (r + 1) * (s ^ 2) ^ r = (s ^ 2)⁻¹ := by
    rw [pow_succ, mul_right_comm, ← mul_pow, inv_mul_cancel₀ hs0, one_pow, one_mul]
  let W := ∏ i, jetPositionWeight κ s (fun j => ((y i).val j).2)
  let L := ∏ k : Fin h.1.val.toList.length,
    jetKernelOneStepLineWeight κ s
      ((z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val k)))).2 -
        (z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val k)))).2)
  change (s ^ 2)⁻¹ * (W * L) = (((s ^ 2)⁻¹) ^ (r + 1) * W) * ((s ^ 2) ^ r * L)
  linear_combination -W * L * hc

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetKernelOneStepSpatialEquiv_symm_word`

```lean
theorem jetKernelOneStepSpatialEquiv_symm_word
 {r N: ℕ} (a: GaussianOccurrenceFamily (Fin r) N) (root: Fin r)
 (pivot: (i: Fin r) → Fin (a.words i).length)
 (y: JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
 (x: {x: Fin r → ℤ × ℤ // x root = 0}) (i: Fin r) (j: Fin (a.words i).length):
 ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ) a root pivot).symm
 (y,x)).val ((a.words i).get j) =
 (((y i).val j).1, ((y i).val j).2 + x.val i)
```

All displayed binders are helper quantifiers or primitive hypotheses, in
their displayed order. The conclusion is the proposition after the final
binder. 

### `jetKernelOneStep_parent_rows_product`

```lean
theorem jetKernelOneStep_parent_rows_product {r q n: ℕ}
 (a: GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
 (g: (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
 (ht: ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
 (κ s: ℝ) (root: Fin (r + 1))
 (pivot: (i: Fin (r + 1)) → Fin (a.words i).length)
 (h: JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
 (y: JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
 (x: {x: Fin (r + 1) → ℤ × ℤ // x root = 0}):
 let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
 a root pivot).symm (y,x)).val
 let G := forestEdgeSetGraph (fun e: ForestPair (Fin (r + 1)) => e.1.1)
 (fun e => e.1.2) h.1.val
 ‖contractionCovarianceProduct
 (jetKernelOneStepCovariance g (fun i => z (Fin.castAdd n i))) h.2.val‖ *
 jetKernelOneStepHistoryLineWeight a κ s h z =
 ∏ v, jetKernelOneStepParentRow a g κ s root pivot h y v
 (x.val v.val - x.val (renormalizedAnchorParent G
 (wickSpanningTrees_isTree h.1.property).connected root v))
```

All displayed binders are helper quantifiers or primitive hypotheses, in
their displayed order. The conclusion is the proposition after the final
binder. 

### `jetKernelOneStep_scaled_weight_gluing`

```lean
theorem jetKernelOneStep_scaled_weight_gluing {r q n: ℕ}
 (a: GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
 (κ s: ℝ) (hκ : 0 ≤ κ) (hs: 0 < s) (root: Fin (r + 1))
 (pivot: (i: Fin (r + 1)) → Fin (a.words i).length)
 (h: JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
 (y: JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
 (x: {x: Fin (r + 1) → ℤ × ℤ // x root = 0}):
 let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
 a root pivot).symm (y,x)).val
 (s ^ 2)⁻¹ * jetPositionWeight κ s (fun i => (z (Fin.natAdd (q + q) i)).2) ≤
 (∏ i, (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => ((y i).val j).2)) *
 jetKernelOneStepHistoryLineWeight a κ s h z
```

All displayed binders are helper quantifiers or primitive hypotheses, in
their displayed order. The conclusion is the proposition after the final
binder. 
-/
