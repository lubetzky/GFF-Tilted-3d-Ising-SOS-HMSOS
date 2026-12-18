-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesMarkedSupportBound
public import TiltedIsing.Impl.RG.TorusFirstTreesInputGraph
public import TiltedIsing.Impl.RG.TorusFirstTreesFatCumulantTransport
public import TiltedIsing.Impl.RG.FirstTreesPatchSupport
import TiltedIsing.Impl.RG.FirstTreesVertexWeights
import Mathlib.Tactic

/-! # Selected-column connected coefficient comparison

The original cumulant has the same quotient coefficient as its
selected-column expression. The chart determines the physical support
of each slot, and the full input graph pays the internal length.
-/

@[expose] public section
open Classical
open scoped BigOperators InnerProductSpace ENNReal

namespace TiltedIsing.Impl.RG
open Lozenge Grassmann

/-- The complete labelled position data of the selected input charts. -/
noncomputable def torusFirstTreesSelectedSite {V : Type*} [Fintype V] [LinearOrder V]
    {n t : V → ℕ} (Γ : AddSubgroup HexCoord)
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (x : FirstTreePatchLabel n) :
    QuotientHexVertex Γ :=
  quotientHex Γ (firstTreePatchVertexEquiv.symm (firstTreePatchLabelPosition S x))

/-- The transformed covariance acts on the original complete input
positions. Its two indices may belong to different input nodes. -/
noncomputable def torusFirstTreesSelectedCovariance
    {V : Type*} [Fintype V] [LinearOrder V] {n : V → ℕ}
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (C : Matrix (Fin (Fintype.card (Σ v, Fin (n v))))
      (Fin (Fintype.card (Σ v, Fin (n v)))) ℂ) :
    Matrix (Fin (Fintype.card (Σ v, Fin (n v)))) (Fin (Fintype.card (Σ v, Fin (n v)))) ℂ :=
  Matrix.of fun i j => ∑ l, torusFirstTreesInputColumnMatrix K j l * C i l

/-- On embedded charts, distinct selected slots of one colour are
still distinct quotient endpoints owned by their original input. -/
theorem torusFirstTrees_selectedSite_injOn {V : Type*} [Fintype V] [LinearOrder V]
    {n t : V → ℕ} (Γ : AddSubgroup HexCoord)
    (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (hchart : ∀ v, Set.InjOn (quotientHex Γ ∘ firstTreePatchVertexEquiv.symm) (firstTreePatchSupport (S v) : Set HexVertex))
    (colour : Bool) :
    Set.InjOn (fun j =>
      ((firstTreeInputWordFamily (firstTreePatchWord n)).owner j,
        torusFirstTreesSelectedSite Γ S (firstTreeInputSlotLabel (firstTreePatchWord n) j)))
      {j | (firstTreeInputSlotLabel (firstTreePatchWord n) j).2 = colour} := by
  intro i hi j hj hij
  have howner :
      (firstTreeInputWordFamily (firstTreePatchWord n)).owner i =
      (firstTreeInputWordFamily (firstTreePatchWord n)).owner j :=
    congrArg (fun p : V × QuotientHexVertex Γ => p.1) hij
  have hpos := congrArg (fun p : V × QuotientHexVertex Γ => p.2) hij
  have hjpos := firstTreePatchSlotPosition_mem S j
  rw [← howner] at hjpos
  exact firstTreePatchSlotPosition_injOn S colour hi hj
    (Prod.ext howner (hchart _ (firstTreePatchSlotPosition_mem S i) hjpos hpos))

/-- The labelled quotient support of a selected slot is present in
the original input's support. -/
theorem torusFirstTrees_selectedSite_mem {V : Type*} [Fintype V] [LinearOrder V]
    {n t : V → ℕ} (Γ : AddSubgroup HexCoord)
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (support : V → Finset (QuotientHexVertex Γ))
    (hs : ∀ v, (firstTreePatchSupport (S v)).image
      (quotientHex Γ ∘ firstTreePatchVertexEquiv.symm) = support v)
    (j : Fin (Fintype.card (FirstTreeInputSlot (firstTreePatchWord n)))) :
    torusFirstTreesSelectedSite Γ S (firstTreeInputSlotLabel (firstTreePatchWord n) j) ∈
      support ((firstTreeInputWordFamily (firstTreePatchWord n)).owner j) := by
  rw [← hs]
  exact Finset.mem_image.mpr ⟨_, firstTreePatchSlotPosition_mem S j, rfl⟩

/-- The actual selected-column identity transfers the full weighted
connected norm, with the determinant denominator occurring once per node. -/
theorem torusFirstTrees_selectedCumulant_markedNorm_eq
    {r d : ℕ} {n : Fin (r+1) → ℕ} (Γ : AddSubgroup HexCoord)
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (C : Matrix (Fin (Fintype.card (Σ v, Fin (n v))))
      (Fin (Fintype.card (Σ v, Fin (n v)))) ℂ)
    (coef : Fin (r+1) → ℂ) (e : FirstTreePatchLabel n → GeneratorSpace d)
    (hdet : ∀ v, coef v ≠ 0 → (K v).det ≠ 0)
    (output : Fin (2*d) → QuotientHexVertex Γ) (root : Fin (2*d)) (a : ℝ) :
    let norm (P : Algebra d) := ∑ U : Finset (Fin (2*d)), ENNReal.ofReal (if root ∈ U then
      ‖(monomialBasis d).coord U P‖ * Real.exp (a *
        torusFirstTreesQuotientTreeLength Γ Prod.fst (U.image output)) else 0)
    norm (gaussianCovarianceJointCumulant C (fun v => coef v • firstTreePatchFullInput e v)) =
      norm (gaussianCovarianceJointCumulant (torusFirstTreesSelectedCovariance K C)
        (fun v => (coef v / (K v).det) •
          firstTreePatchFullInput (torusFirstTreesTransformExternal K e) v)) := by
  intro norm
  exact congrArg norm (torusFirstTrees_connectedCumulant_selectedColumns K C coef e hdet)

/-- The complete selected-column cumulant is dominated by its weighted
quotient support tree, with the exact selected determinant denominator
and a linear internal reserve. The covariance and leg budgets are explicit
so the same comparison handles ordinary inputs and free sources. -/
theorem torusFirstTrees_selectedCumulant_output_le_with_source_marks_of_budgets
    {r d : ℕ} {n t : Fin (r+1) → ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Γ : AddSubgroup HexCoord)
    (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (support : Fin (r+1) → Finset (QuotientHexVertex Γ))
    (hS : ∀ v, (firstTreePatchSupport (S v)).image
      (quotientHex Γ ∘ firstTreePatchVertexEquiv.symm) = support v)
    (hchart : ∀ v, Set.InjOn (quotientHex Γ ∘ firstTreePatchVertexEquiv.symm) (firstTreePatchSupport (S v) : Set HexVertex))
    (hconn : ∀ i, ((quotientHoneycomb Γ).induce (support i : Set (QuotientHexVertex Γ))).Connected)
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (C : Matrix (Fin (Fintype.card (Σ v, Fin (n v))))
      (Fin (Fintype.card (Σ v, Fin (n v)))) ℂ)
    (coef : Fin (r+1) → ℂ) (e : FirstTreePatchLabel n → GeneratorSpace d)
    (hdet : ∀ v, coef v ≠ 0 → (K v).det ≠ 0)
    (u v : FirstTreePatchLabel n → H)
    (k : QuotientHexVertex Γ → QuotientHexVertex Γ → ℝ≥0∞)
    (hk : ∀ x y, k x y = k y x)
    (output : Fin (2*d) → QuotientHexVertex Γ) (root : Fin (2*d))
    (marks : Finset (QuotientHexVertex Γ)) (hmarks : ∀ x ∈ marks, ∃ i, x ∈ support i)
    (a : ℝ) (ha : 0 ≤ a)
    (ext profile : FirstTreePatchLabel n → ℝ)
    (hext : ∀ j, 0 ≤ ext j) (hp : ∀ j, 0 ≤ profile j)
    (hgram : ∀ x y : FirstTreePatchLabel n, x.2 = true → y.2 = false →
      torusFirstTreesSelectedCovariance K C
        ((firstTreePatchEnum n).symm x.1) ((firstTreePatchEnum n).symm y.1) = ⟪u x, v y⟫_ℂ)
    (hcov : ∀ x y : FirstTreePatchLabel n, x.2 = true → y.2 = false →
      ENNReal.ofReal (‖torusFirstTreesSelectedCovariance K C
        ((firstTreePatchEnum n).symm x.1) ((firstTreePatchEnum n).symm y.1)‖ *
        Real.exp (2*a*torusFirstTreesQuotientEdgeCost Γ
          (torusFirstTreesSelectedSite Γ S x).1 (torusFirstTreesSelectedSite Γ S y).1)) ≤
        k (torusFirstTreesSelectedSite Γ S x) (torusFirstTreesSelectedSite Γ S y))
    (hmark : ∀ j, ‖torusFirstTreesTransformExternal K e j root‖ *
      Real.exp (2*a*torusFirstTreesQuotientEdgeCost Γ
        (torusFirstTreesSelectedSite Γ S j).1 (output root).1) ≤ ext j * profile j)
    (hleg : ∀ j, (∑ y, ‖torusFirstTreesTransformExternal K e j y‖ *
      Real.exp (2*a*torusFirstTreesQuotientEdgeCost Γ
        (torusFirstTreesSelectedSite Γ S j).1 (output y).1)) ≤ ext j) :
    let label := firstTreeInputSlotLabel (firstTreePatchWord n)
    let f := fun j => ext (label j) + if (label j).2 then max 1 ‖u (label j)‖ else max 1 ‖v (label j)‖
    (∑ U : Finset (Fin (2*d)), ENNReal.ofReal (if root ∈ U then
      ‖(monomialBasis d).coord U
        (gaussianCovarianceJointCumulant C (fun v => coef v • firstTreePatchFullInput e v))‖ *
          Real.exp (a * torusFirstTreesQuotientTreeLength Γ Prod.fst (marks ∪ U.image output)) else 0)) ≤
        ENNReal.ofReal (∏ v, ‖coef v / (K v).det‖) *
          (ENNReal.ofReal ((∏ j, f j) * Real.exp (2*a*(3*∑ i, ((support i).card : ℝ))) *
            ∑ j, profile (label j)) *
          ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
            ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2*k x y)
              (support (firstTreeLabelledParent T j)) (support j.succ)) := by
  intro label f
  let fam := firstTreeInputWordFamily (firstTreePatchWord n)
  let y := torusFirstTreesSelectedSite Γ S ∘ label
  let slot j : TorusFirstTreesSupportSlot support :=
    ⟨fam.owner j, y j, torusFirstTrees_selectedSite_mem Γ S support hS j⟩
  have hne := (hconn 0).nonempty
  obtain ⟨z⟩ := hne
  letI : Nonempty (TorusFirstTreesSupportSlot support) := ⟨⟨0, z⟩⟩
  let C' := torusFirstTreesSelectedCovariance K C
  let e' := torusFirstTreesTransformExternal K e
  let idx := firstTreePatchSlotIndex n
  have h := torusFirstTrees_allChoices_marked_le_of_siteBudgets_withSourceMarks Γ Prod.fst C' fam
    (fun j => (label j).2) idx idx (e' ∘ label) (u ∘ label) (v ∘ label)
    (firstTreeInputWordFamily_even _ (firstTreePatchWord_even n))
    (fun i j hi hj => hgram _ _ hi hj)
    Sigma.fst (torusFirstTreesInputGraph support)
    (torusFirstTreesInputGraph_within support hconn) slot (fun _ => rfl)
    (fun x => x.2.val) support k hk
    (torusFirstTrees_selectedSite_injOn Γ S hchart true)
    (torusFirstTrees_selectedSite_injOn Γ S hchart false)
    (torusFirstTrees_selectedSite_mem Γ S support hS)
    output root marks (fun x hx => by
      obtain ⟨i, hi⟩ := hmarks x hx
      exact ⟨⟨i, x, hi⟩, rfl⟩) a ha (fun i j hi hj => hcov _ _ hi hj)
    (ext ∘ label) (profile ∘ label) (fun j => hext _) (fun j => hp _)
    (fun j => hmark _) (fun j => hleg _)
  dsimp only [fam, label, idx, Function.comp_apply] at h
  rw [firstTreePatchFullInput_insertion e'] at h
  have hsize := torusFirstTreesInputGraph_cost_le support
  dsimp only at hsize
  have hb := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsize (by positivity : 0 ≤ 2*a))
  have hscalar : 0 ≤ ∏ j, f j := by
    apply Finset.prod_nonneg
    intro j _
    dsimp [f]
    split <;> exact add_nonneg (hext _) (by positivity)
  have hp' : 0 ≤ ∑ j, profile (label j) := Finset.sum_nonneg (fun _ _ => hp _)
  have h' := h.trans (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb hscalar) hp')) bot_le)
  rw [torusFirstTrees_connectedCumulant_selectedColumns K C coef e hdet,
    firstTreeCovarianceCumulant_smul_inputs]
  rw [← norm_prod]
  apply le_trans _ (mul_le_mul_of_nonneg_left h' bot_le)
  rw [Finset.mul_sum]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro U _
  by_cases hr : root ∈ U
  · simp only [hr, ite_true, map_smul, norm_smul]
    rw [mul_assoc, ENNReal.ofReal_mul (norm_nonneg _)]
    have himage :
        @Finset.image _ (QuotientHexVertex Γ) (fun x y => instDecidableEqProd x y) output U =
          @Finset.image _ (QuotientHexVertex Γ) (fun x y => Classical.propDecidable (x = y))
            output U := by
      congr 1
      exact Subsingleton.elim _ _
    rw [himage]
    have hunion (R : Finset (QuotientHexVertex Γ)) :
        @Union.union _ (@Finset.instUnion _ (fun x y => instDecidableEqProd x y)) marks R =
          @Union.union _ (@Finset.instUnion _ (fun x y => Classical.propDecidable (x = y)))
            marks R := by
      ext x
      simp only [Finset.mem_union]
    rw [hunion]
    rfl
  · simp [hr]

/-- Specialization to a pinned output with no source endpoints in the weight. -/
theorem torusFirstTrees_selectedCumulant_marked_le_of_budgets
    {r d : ℕ} {n t : Fin (r+1) → ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Γ : AddSubgroup HexCoord)
    (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (support : Fin (r+1) → Finset (QuotientHexVertex Γ))
    (hS : ∀ v, (firstTreePatchSupport (S v)).image
      (quotientHex Γ ∘ firstTreePatchVertexEquiv.symm) = support v)
    (hchart : ∀ v, Set.InjOn (quotientHex Γ ∘ firstTreePatchVertexEquiv.symm) (firstTreePatchSupport (S v) : Set HexVertex))
    (hconn : ∀ i, ((quotientHoneycomb Γ).induce (support i : Set (QuotientHexVertex Γ))).Connected)
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (C : Matrix (Fin (Fintype.card (Σ v, Fin (n v))))
      (Fin (Fintype.card (Σ v, Fin (n v)))) ℂ)
    (coef : Fin (r+1) → ℂ) (e : FirstTreePatchLabel n → GeneratorSpace d)
    (hdet : ∀ v, coef v ≠ 0 → (K v).det ≠ 0)
    (u v : FirstTreePatchLabel n → H)
    (k : QuotientHexVertex Γ → QuotientHexVertex Γ → ℝ≥0∞)
    (hk : ∀ x y, k x y = k y x)
    (output : Fin (2*d) → QuotientHexVertex Γ) (root : Fin (2*d)) (a : ℝ) (ha : 0 ≤ a)
    (ext profile : FirstTreePatchLabel n → ℝ)
    (hext : ∀ j, 0 ≤ ext j) (hp : ∀ j, 0 ≤ profile j)
    (hgram : ∀ x y : FirstTreePatchLabel n, x.2 = true → y.2 = false →
      torusFirstTreesSelectedCovariance K C
        ((firstTreePatchEnum n).symm x.1) ((firstTreePatchEnum n).symm y.1) = ⟪u x, v y⟫_ℂ)
    (hcov : ∀ x y : FirstTreePatchLabel n, x.2 = true → y.2 = false →
      ENNReal.ofReal (‖torusFirstTreesSelectedCovariance K C
        ((firstTreePatchEnum n).symm x.1) ((firstTreePatchEnum n).symm y.1)‖ *
        Real.exp (2*a*torusFirstTreesQuotientEdgeCost Γ
          (torusFirstTreesSelectedSite Γ S x).1 (torusFirstTreesSelectedSite Γ S y).1)) ≤
        k (torusFirstTreesSelectedSite Γ S x) (torusFirstTreesSelectedSite Γ S y))
    (hmark : ∀ j, ‖torusFirstTreesTransformExternal K e j root‖ *
      Real.exp (2*a*torusFirstTreesQuotientEdgeCost Γ
        (torusFirstTreesSelectedSite Γ S j).1 (output root).1) ≤ ext j * profile j)
    (hleg : ∀ j, (∑ y, ‖torusFirstTreesTransformExternal K e j y‖ *
      Real.exp (2*a*torusFirstTreesQuotientEdgeCost Γ
        (torusFirstTreesSelectedSite Γ S j).1 (output y).1)) ≤ ext j) :
    let label := firstTreeInputSlotLabel (firstTreePatchWord n)
    let f := fun j => ext (label j) + if (label j).2 then max 1 ‖u (label j)‖ else max 1 ‖v (label j)‖
    (∑ U : Finset (Fin (2*d)), ENNReal.ofReal (if root ∈ U then
      ‖(monomialBasis d).coord U
        (gaussianCovarianceJointCumulant C (fun v => coef v • firstTreePatchFullInput e v))‖ *
          Real.exp (a * torusFirstTreesQuotientTreeLength Γ Prod.fst (U.image output)) else 0)) ≤
        ENNReal.ofReal (∏ v, ‖coef v / (K v).det‖) *
          (ENNReal.ofReal ((∏ j, f j) * Real.exp (2*a*(3*∑ i, ((support i).card : ℝ))) *
            ∑ j, profile (label j)) *
          ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
            ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2*k x y)
              (support (firstTreeLabelledParent T j)) (support j.succ)) := by
  simpa only [Finset.empty_union] using
    torusFirstTrees_selectedCumulant_output_le_with_source_marks_of_budgets Γ S support
      hS hchart hconn K C coef e hdet u v k hk output root ∅
      (fun _ h => (Finset.notMem_empty _ h).elim) a ha ext profile hext hp hgram hcov hmark hleg

/-- The selected-column transport also bounds the actual cumulant when
rooting at a source edge. Source locations remain in the spatial weight,
even for an output of degree zero (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_selectedCumulant_sourceInput_le_of_budgets
    {r d : ℕ} {n t : Fin (r+1) → ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Γ : AddSubgroup HexCoord)
    (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (support : Fin (r+1) → Finset (QuotientHexVertex Γ))
    (hS : ∀ v, (firstTreePatchSupport (S v)).image
      (quotientHex Γ ∘ firstTreePatchVertexEquiv.symm) = support v)
    (hchart : ∀ v, Set.InjOn (quotientHex Γ ∘ firstTreePatchVertexEquiv.symm) (firstTreePatchSupport (S v) : Set HexVertex))
    (hconn : ∀ i, ((quotientHoneycomb Γ).induce (support i : Set (QuotientHexVertex Γ))).Connected)
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (C : Matrix (Fin (Fintype.card (Σ v, Fin (n v))))
      (Fin (Fintype.card (Σ v, Fin (n v)))) ℂ)
    (coef : Fin (r+1) → ℂ) (e : FirstTreePatchLabel n → GeneratorSpace d)
    (hdet : ∀ v, coef v ≠ 0 → (K v).det ≠ 0)
    (u v : FirstTreePatchLabel n → H)
    (k : QuotientHexVertex Γ → QuotientHexVertex Γ → ℝ≥0∞)
    (hk : ∀ x y, k x y = k y x)
    (output : Fin (2*d) → QuotientHexVertex Γ)
    (marks : Finset (QuotientHexVertex Γ)) (hmarks : ∀ x ∈ marks, ∃ i, x ∈ support i)
    (a : ℝ) (ha : 0 ≤ a)
    (ext : FirstTreePatchLabel n → ℝ) (hext : ∀ j, 0 ≤ ext j)
    (hgram : ∀ x y : FirstTreePatchLabel n, x.2 = true → y.2 = false →
      torusFirstTreesSelectedCovariance K C
        ((firstTreePatchEnum n).symm x.1) ((firstTreePatchEnum n).symm y.1) = ⟪u x, v y⟫_ℂ)
    (hcov : ∀ x y : FirstTreePatchLabel n, x.2 = true → y.2 = false →
      ENNReal.ofReal (‖torusFirstTreesSelectedCovariance K C
        ((firstTreePatchEnum n).symm x.1) ((firstTreePatchEnum n).symm y.1)‖ *
        Real.exp (2*a*torusFirstTreesQuotientEdgeCost Γ
          (torusFirstTreesSelectedSite Γ S x).1 (torusFirstTreesSelectedSite Γ S y).1)) ≤
        k (torusFirstTreesSelectedSite Γ S x) (torusFirstTreesSelectedSite Γ S y))
    (hleg : ∀ j, (∑ y, ‖torusFirstTreesTransformExternal K e j y‖ *
      Real.exp (2*a*torusFirstTreesQuotientEdgeCost Γ
        (torusFirstTreesSelectedSite Γ S j).1 (output y).1)) ≤ ext j) :
    let label := firstTreeInputSlotLabel (firstTreePatchWord n)
    let f := fun j => ext (label j) + if (label j).2 then max 1 ‖u (label j)‖ else max 1 ‖v (label j)‖
    (∑ U : Finset (Fin (2*d)), ENNReal.ofReal (
      ‖(monomialBasis d).coord U
        (gaussianCovarianceJointCumulant C (fun v => coef v • firstTreePatchFullInput e v))‖ *
          Real.exp (a * torusFirstTreesQuotientTreeLength Γ Prod.fst (marks ∪ U.image output)))) ≤
        ENNReal.ofReal (∏ v, ‖coef v / (K v).det‖) *
          (ENNReal.ofReal ((∏ j, f j) * Real.exp (2*a*(3*∑ i, ((support i).card : ℝ)))) *
          ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
            ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2*k x y)
              (support (firstTreeLabelledParent T j)) (support j.succ)) := by
  intro label f
  let fam := firstTreeInputWordFamily (firstTreePatchWord n)
  let y := torusFirstTreesSelectedSite Γ S ∘ label
  let slot j : TorusFirstTreesSupportSlot support :=
    ⟨fam.owner j, y j, torusFirstTrees_selectedSite_mem Γ S support hS j⟩
  have hne := (hconn 0).nonempty
  obtain ⟨z⟩ := hne
  letI : Nonempty (TorusFirstTreesSupportSlot support) := ⟨⟨0, z⟩⟩
  let C' := torusFirstTreesSelectedCovariance K C
  let e' := torusFirstTreesTransformExternal K e
  let idx := firstTreePatchSlotIndex n
  have h := torusFirstTrees_allChoices_sourceInput_le_of_siteBudgets Γ Prod.fst C' fam
    (fun j => (label j).2) idx idx (e' ∘ label) (u ∘ label) (v ∘ label)
    (firstTreeInputWordFamily_even _ (firstTreePatchWord_even n))
    (fun i j hi hj => hgram _ _ hi hj)
    Sigma.fst (torusFirstTreesInputGraph support)
    (torusFirstTreesInputGraph_within support hconn) slot (fun _ => rfl)
    (fun x => x.2.val) support k hk
    (torusFirstTrees_selectedSite_injOn Γ S hchart true)
    (torusFirstTrees_selectedSite_injOn Γ S hchart false)
    (torusFirstTrees_selectedSite_mem Γ S support hS)
    output marks (fun x hx => by
      obtain ⟨i, hi⟩ := hmarks x hx
      exact ⟨⟨i, x, hi⟩, rfl⟩)
    a ha (fun i j hi hj => hcov _ _ hi hj) (ext ∘ label)
    (fun j => hext _) (fun j => hleg _)
  dsimp only [fam, label, idx, Function.comp_apply] at h
  rw [firstTreePatchFullInput_insertion e'] at h
  have hsize := torusFirstTreesInputGraph_cost_le support
  dsimp only at hsize
  have hb := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsize (by positivity : 0 ≤ 2*a))
  have hscalar : 0 ≤ ∏ j, f j := by
    apply Finset.prod_nonneg
    intro j _
    dsimp [f]
    split <;> exact add_nonneg (hext _) (by positivity)
  have h' := h.trans (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hb hscalar)) bot_le)
  rw [torusFirstTrees_connectedCumulant_selectedColumns K C coef e hdet,
    firstTreeCovarianceCumulant_smul_inputs]
  rw [← norm_prod]
  apply le_trans _ (mul_le_mul_of_nonneg_left h' bot_le)
  rw [Finset.mul_sum]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro U _
  simp only [map_smul, norm_smul]
  rw [mul_assoc, ENNReal.ofReal_mul (norm_nonneg _)]
  have himage :
      @Finset.image _ (QuotientHexVertex Γ) (fun x y => instDecidableEqProd x y) output U =
        @Finset.image _ (QuotientHexVertex Γ) (fun x y => Classical.propDecidable (x = y))
          output U := by
    congr 1
    exact Subsingleton.elim _ _
  rw [himage]
  have hunion (R : Finset (QuotientHexVertex Γ)) :
      @Union.union _ (@Finset.instUnion _ (fun x y => instDecidableEqProd x y)) marks R =
        @Union.union _ (@Finset.instUnion _ (fun x y => Classical.propDecidable (x = y)))
          marks R := by
    ext x
    simp only [Finset.mem_union]
  rw [hunion]
  rfl

end TiltedIsing.Impl.RG
