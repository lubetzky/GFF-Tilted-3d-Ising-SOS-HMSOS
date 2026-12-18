-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBTail
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchRelativePlacement
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5TaggedMass
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestAssembly
import Mathlib.Tactic

/-! # Testing the children of a fixed Route B Wick allocation -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Reference
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- The profile product of a complete source word separates over the
ordered requests to its Wick children. The same edge can be tested in
several occurrences, including occurrences assigned to different children. -/
theorem packet9_allocatedSourceTests_prod {m r : ℕ}
    (owner : Fin m → Fin r) (A : Fin m → CoefficientRgEdge → ℂ)
    (e : Fin m → CoefficientRgEdge) :
    (∏ j, ‖A j (e j)‖ₑ) = ∏ i : Fin r, ∏ k : Fin (item5AllocationSlots owner i).length,
      ‖A (item5AllocationSlotsEquiv owner i k).val (e (item5AllocationSlotsEquiv owner i k).val)‖ₑ := by
  rw [← Finset.prod_fiberwise Finset.univ owner (fun j => ‖A j (e j)‖ₑ)]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.prod_subtype (p := fun j => owner j = i) _ (fun j => by simp) (fun j => ‖A j (e j)‖ₑ)]
  exact (Fintype.prod_equiv (item5AllocationSlotsEquiv owner i)
    (fun k => ‖A (item5AllocationSlotsEquiv owner i k).val
      (e (item5AllocationSlotsEquiv owner i k).val)‖ₑ)
    (fun k => ‖A k.val (e k.val)‖ₑ) (fun _ => rfl)).symm

/-- At fixed relative Wick data, integrate the parent lines while the
sourced pivots are fixed, then sum those pivots against their tested
child masses. Sourced nonroot children use pointwise parent-line
bounds and the other children use the summed bounds. -/
theorem packet9_allocatedWickChildren_parentMass_le
    {r m : ℕ} {X : Type} [AddCommGroup X] (owner : Fin (m + 1) → Fin (r + 1))
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees)
    {I : Fin (r + 1) → Type}
    (row : ((i : Fin (r + 1)) → I i) → Fin S.toList.length → X → ℝ)
    (point total : Fin S.toList.length → ℝ)
    (hrow : ∀ z k x, 0 ≤ row z k x) (hpoint₀ : ∀ k, 0 ≤ point k)
    (child : (i : Fin (r + 1)) → X → I i → ℝ≥0∞)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (edge : (i : Fin (r + 1)) → X → I i →
      Fin (item5AllocationSlots owner i).length → CoefficientRgEdge)
    (ordinary : (i : Fin (r + 1)) → I i → ℝ≥0∞) (cap : Fin (r + 1) → ℝ≥0∞) :
    let root := owner 0
    let pins := Set.range owner
    let k := jetKernelOneStepParentLineIndex S hS root
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.val.1)
      (fun e : ForestPair (Fin (r + 1)) => e.val.2) S
    let hc := (wickSpanningTrees_isTree hS).connected
    let M (i : Fin (r + 1)) (x : X) (z : I i) := child i x z *
      ∏ a : Fin (item5AllocationSlots owner i).length,
        ‖A (item5AllocationSlotsEquiv owner i a).val (edge i x z a)‖ₑ
    (∀ z (v : {v : Fin (r + 1) // v ≠ root}), v.val ∈ pins → ∀ x, row z (k v) x ≤ point (k v)) →
    (∀ z (v : {v : Fin (r + 1) // v ≠ root}), v.val ∉ pins →
      Summable (row z (k v)) ∧ (∑' x, row z (k v) x) ≤ total (k v)) →
    (∀ i ∉ pins, ∀ x z, M i x z ≤ ordinary i z) →
    (∀ i ∉ pins, (∑' z, ordinary i z) ≤ cap i) →
    (∀ i ∈ pins, (∑' x, ∑' z, M i x z) ≤ cap i) →
    (∑' x : Fin (r + 1) → X, ∑' z : (i : Fin (r + 1)) → I i,
      (∏ i, M i (x i) (z i)) * ENNReal.ofReal
        (∏ v : {v : Fin (r + 1) // v ≠ root},
          row z (k v) (x v.val - x (renormalizedAnchorParent G hc root v)))) ≤
      (∏ i, cap i) *
        (ENNReal.ofReal (∏ v : {v : {v : Fin (r + 1) // v ≠ root} // v.val ∈ pins},
            point (k v.val)) *
          ENNReal.ofReal (∏ v : {v : {v : Fin (r + 1) // v ≠ root} // v.val ∉ pins},
            total (k v.val))) := by
  intro root pins k G hc M hpoint htotal hu huSum hp
  letI : Fintype ↥pins := Subtype.fintype (· ∈ pins)
  let Z := (i : Fin (r + 1)) → I i
  let line (z : Z) (x : Fin (r + 1) → X) :=
    ∏ v : {v : Fin (r + 1) // v ≠ root},
      row z (k v) (x v.val - x (renormalizedAnchorParent G hc root v))
  let P := ∏ v : {v : {v : Fin (r + 1) // v ≠ root} // v.val ∈ pins}, point (k v.val)
  let U := ∏ v : {v : {v : Fin (r + 1) // v ≠ root} // v.val ∉ pins}, total (k v.val)
  let f (x : Fin (r + 1) → X) := fun i : ↥pins => x i.val
  let g (z : Z) (y : ↥pins → X) := ∏ i : ↥pins, M i.val (y i) (z i.val)
  let C (z : Z) := ∏ i : {i : Fin (r + 1) // i ∉ pins}, ordinary i.val (z i.val)
  let T (i : Fin (r + 1)) (v : I i) :=
    if i ∈ pins then ∑' y, M i y v else ordinary i v
  have hroot : root ∈ pins := ⟨0, rfl⟩
  have hP : 0 ≤ P := Finset.prod_nonneg fun _ _ => hpoint₀ _
  have hfiber (z : Z) (y : ↥pins → X) :
      (∑' x : f ⁻¹' {y}, ENNReal.ofReal (line z x.val)) ≤ ENNReal.ofReal P * ENNReal.ofReal U := by
    let fixed (i : Fin (r + 1)) := if h : i ∈ pins then y ⟨i, h⟩ else 0
    let e : (f ⁻¹' {y} : Set (Fin (r + 1) → X)) ≃
        {x : Fin (r + 1) → X // ∀ i ∈ pins, x i = fixed i} :=
      Equiv.subtypeEquivRight fun x => by
        change f x = y ↔ _
        constructor
        · intro hx i hi
          simpa [fixed, hi, f] using congrFun hx ⟨i, hi⟩
        · intro hx
          funext i
          simpa [fixed, i.property, f] using hx i.val i.property
    have hh := item5_fixedSourceAnchors_parentRows_le_of_bounds S hS root pins hroot fixed
      (row z) point total (hrow z) hpoint₀ (hpoint z) (htotal z)
    dsimp only at hh
    have hb : Summable (fun x : {x : Fin (r + 1) → X // ∀ i ∈ pins, x i = fixed i} =>
      line z x.val) := hh.1
    have he : (∑' x : f ⁻¹' {y}, ENNReal.ofReal (line z x.val)) =
        ∑' x : {x : Fin (r + 1) → X // ∀ i ∈ pins, x i = fixed i},
          ENNReal.ofReal (line z x.val) :=
      e.tsum_eq (fun x => ENNReal.ofReal (line z x.val))
    rw [he, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => Finset.prod_nonneg fun _ _ => hrow _ _ _) hb,
      ← ENNReal.ofReal_mul hP]
    apply ENNReal.ofReal_le_ofReal
    convert hh.2 using 1
    congr 1 <;> apply Finset.prod_congr
    all_goals first
      | (intro v hv; rfl)
      | exact congrArg (@Fintype.elems _) (Subsingleton.elim _ _)
  have hchild (z : Z) (x : Fin (r + 1) → X) : (∏ i, M i (x i) (z i)) ≤ g z (f x) * C z := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin (r + 1) => i ∈ pins)
      (fun i => M i (x i) (z i))]
    change g z (f x) * (∏ i : {i : Fin (r + 1) // i ∉ pins}, M i.val (x i.val) (z i.val)) ≤ _
    exact mul_le_mul_right (Finset.prod_le_prod fun i _ => hu i.val i.property (x i.val) (z i.val)) _
  have hg (z : Z) : (∑' y, g z y) = ∏ i : ↥pins, ∑' y, M i.val y (z i.val) := by
    let e := Fintype.equivFin ↥pins
    let reindex := e.symm.arrowCongr (Equiv.refl X)
    calc
      (∑' y, g z y) = ∑' y : Fin (Fintype.card ↥pins) → X,
          ∏ j, M (e.symm j).val (y j) (z (e.symm j).val) := by
        rw [← reindex.tsum_eq (g z)]
        congr 1
        funext y
        exact Fintype.prod_equiv e (fun i => M i.val (reindex y i) (z i.val))
          (fun j => M (e.symm j).val (y j) (z (e.symm j).val)) fun i => by
            rw [e.symm_apply_apply]
            rfl
      _ = ∏ j, ∑' y, M (e.symm j).val y (z (e.symm j).val) :=
        Item5BranchPlacementLabel.tsum_requestProduct
          (fun (j : Fin (Fintype.card ↥pins)) (y : X) => M (e.symm j).val y (z (e.symm j).val))
      _ = _ := Fintype.prod_equiv e.symm _ _ fun _ => rfl
  have hcap (i : Fin (r + 1)) : (∑' v, T i v) ≤ cap i := by
    by_cases hi : i ∈ pins
    · simpa only [T, ite_eq_left hi, ENNReal.tsum_comm (f := fun (v : I i) (y : X) => M i y v)] using hp i hi
    · simpa only [T, ite_eq_right hi] using huSum i hi
  have hprod (z : Z) : (∑' y, g z y) * C z = ∏ i, T i (z i) := by
    rw [hg, ← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin (r + 1) => i ∈ pins)
      (fun i => T i (z i))]
    unfold C
    congr 1 <;> apply Finset.prod_congr rfl <;> intro i _ <;> simp [T, i.property]
  have hs (z : Z) :
      (∑' x, (∏ i, M i (x i) (z i)) * ENNReal.ofReal (line z x)) ≤
        (∏ i, T i (z i)) * (ENNReal.ofReal P * ENNReal.ofReal U) := by
    calc
      _ ≤ ∑' x, (g z (f x) * C z) * ENNReal.ofReal (line z x) :=
        ENNReal.tsum_le_tsum fun x => mul_le_mul_left (hchild z x) _
      _ ≤ ∑' y, (g z y * C z) * (ENNReal.ofReal P * ENNReal.ofReal U) := by
        rw [← ENNReal.tsum_fiberwise _ f]
        apply ENNReal.tsum_le_tsum
        intro y
        calc
          _ = (g z y * C z) * ∑' x : f ⁻¹' {y}, ENNReal.ofReal (line z x.val) := by
            rw [← ENNReal.tsum_mul_left]
            apply tsum_congr
            intro x
            have hx : f x.val = y := x.property
            rw [hx]
          _ ≤ _ := mul_le_mul_right (hfiber z y) _
      _ = _ := by simp only [ENNReal.tsum_mul_right, hprod]
  rw [ENNReal.tsum_comm]
  change (∑' z, ∑' x, (∏ i, M i (x i) (z i)) * ENNReal.ofReal (line z x)) ≤ _
  refine (ENNReal.tsum_le_tsum hs).trans ?_
  rw [ENNReal.tsum_mul_right, Item5BranchPlacementLabel.tsum_requestProduct]
  exact mul_le_mul_left (Finset.prod_le_prod fun i _ => hcap i) _

private def absolutePivotsEquiv {r : ℕ} (root : Fin r) (offset : Pt) :
    (Pt × {x : Fin r → Pt // x root = 0}) ≃ (Fin r → Pt) where
  toFun ux i := ux.2.val i + (ux.1 - offset)
  invFun x := (x root + offset, ⟨fun i => x i - x root, sub_self _⟩)
  left_inv := by
    rintro ⟨u, x⟩
    apply Prod.ext
    · simp [x.property]
    · apply Subtype.ext
      funext i
      simp [x.property]
  right_inv x := by
    funext i
    simp

/-- The positive parent-line bound applies to the actual source-pinned
Wick coordinates. The global ordered tests are evaluated on the edges
restored by the sampler's pinned allocation equivalence. -/
theorem packet9_pinnedWickChildren_parentMass_le
    {r N m : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) N)
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (owner : Fin (m + 1) → Fin (r + 1))
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees)
    (row : ((i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) a pivot owner i) →
      Fin S.toList.length → Pt → ℝ)
    (point total : Fin S.toList.length → ℝ)
    (hrow : ∀ z k x, 0 ≤ row z k x) (hpoint₀ : ∀ k, 0 ≤ point k)
    (child : (i : Fin (r + 1)) → Pt → Item5ChildAllocation (L := JetLeg) a pivot owner i → ℝ≥0∞)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (ordinary : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) a pivot owner i → ℝ≥0∞)
    (cap : Fin (r + 1) → ℝ≥0∞) :
    let root := owner 0
    let pins := Set.range owner
    let k := jetKernelOneStepParentLineIndex S hS root
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.val.1)
      (fun e : ForestPair (Fin (r + 1)) => e.val.2) S
    let hc := (wickSpanningTrees_isTree hS).connected
    let M i x (z : Item5ChildAllocation (L := JetLeg) a pivot owner i) := child i x z *
      ∏ b : Fin (item5AllocationSlots owner i).length,
        ‖A (item5AllocationSlotsEquiv owner i b).val
          (item5TranslateSource x (z.2 (item5AllocationSlotsEquiv owner i b)))‖ₑ
    (∀ z (v : {v : Fin (r + 1) // v ≠ root}), v.val ∈ pins → ∀ x, row z (k v) x ≤ point (k v)) →
    (∀ z (v : {v : Fin (r + 1) // v ≠ root}), v.val ∉ pins →
      Summable (row z (k v)) ∧ (∑' x, row z (k v) x) ≤ total (k v)) →
    (∀ i ∉ pins, ∀ x z, M i x z ≤ ordinary i z) →
    (∀ i ∉ pins, (∑' z, ordinary i z) ≤ cap i) →
    (∀ i ∈ pins, (∑' x, ∑' z, M i x z) ≤ cap i) →
    (∑' (u : Pt) (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) a pivot owner i)
        (x : {x : Fin (r + 1) → Pt // x root = 0}),
      let p := (item5PinnedBranchEquiv a pivot owner u).symm (z, x)
      ((∏ i, child i (item5BranchAbsolutePivot u z x i) (z i)) * (∏ j, ‖A j (p.2.val j)‖ₑ)) *
        ENNReal.ofReal (∏ v : {v : Fin (r + 1) // v ≠ root},
          row z (k v) (x.val v.val - x.val (renormalizedAnchorParent G hc root v)))) ≤
      (∏ i, cap i) *
        (ENNReal.ofReal (∏ v : {v : {v : Fin (r + 1) // v ≠ root} // v.val ∈ pins},
            point (k v.val)) *
          ENNReal.ofReal (∏ v : {v : {v : Fin (r + 1) // v ≠ root} // v.val ∉ pins},
            total (k v.val))) := by
  classical
  intro root pins k G hc M hpoint htotal hu huSum hp
  let I i := Item5ChildAllocation (L := JetLeg) a pivot owner i
  let Q (z : (i : Fin (r + 1)) → I i) (x : Fin (r + 1) → Pt) := ENNReal.ofReal
    (∏ v : {v : Fin (r + 1) // v ≠ root},
      row z (k v) (x v.val - x (renormalizedAnchorParent G hc root v)))
  let e (z : (i : Fin (r + 1)) → I i) :=
    absolutePivotsEquiv root (anchor (item5BranchSourceOffsets z 0))
  have htest (u : Pt) (z : (i : Fin (r + 1)) → I i)
      (x : {x : Fin (r + 1) → Pt // x root = 0}) :
      let p := (item5PinnedBranchEquiv a pivot owner u).symm (z, x)
      ((∏ i, child i (item5BranchAbsolutePivot u z x i) (z i)) * (∏ j, ‖A j (p.2.val j)‖ₑ)) *
        Q z x.val = (∏ i, M i (e z (u, x) i) (z i)) * Q z (e z (u, x)) := by
    intro p
    have hQ : Q z (e z (u, x)) = Q z x.val := by simp [Q, e, absolutePivotsEquiv]
    rw [hQ, packet9_allocatedSourceTests_prod owner A p.2.val, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    change child i _ _ * _ = child i _ _ * _
    congr 1
    apply Finset.prod_congr rfl
    intro b _
    let j := item5AllocationSlotsEquiv owner i b
    have he : p.2.val j.val =
        item5TranslateSource (item5BranchAbsolutePivot u z x i) ((z i).2 j) := by
      rcases j with ⟨j, hj⟩
      subst i
      exact item5PinnedBranchEquiv_symm_source a pivot owner u z x j
    rw [he]
    rfl
  calc
    _ = ∑' (u : Pt) (z : (i : Fin (r + 1)) → I i)
        (x : {x : Fin (r + 1) → Pt // x root = 0}),
      (∏ i, M i (e z (u, x) i) (z i)) * Q z (e z (u, x)) := by
      exact tsum_congr fun u => tsum_congr fun z => tsum_congr fun x => htest u z x
    _ = ∑' z : (i : Fin (r + 1)) → I i, ∑' x : Fin (r + 1) → Pt,
        (∏ i, M i (x i) (z i)) * Q z x := by
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro z
      exact (ENNReal.tsum_prod' (f := fun ux =>
        (∏ i, M i (e z ux i) (z i)) * Q z (e z ux))).symm.trans
          ((e z).tsum_eq (fun x => (∏ i, M i (x i) (z i)) * Q z x))
    _ = ∑' x : Fin (r + 1) → Pt, ∑' z : (i : Fin (r + 1)) → I i,
        (∏ i, M i (x i) (z i)) * Q z x := ENNReal.tsum_comm
    _ ≤ _ := packet9_allocatedWickChildren_parentMass_le owner S hS row point total hrow hpoint₀
      child A (fun i x z b => item5TranslateSource x (z.2 (item5AllocationSlotsEquiv owner i b)))
      ordinary cap hpoint htotal hu huSum hp

private theorem translateSource_cancel (x : Pt) (e : CoefficientRgEdge) :
    item5TranslateSource (-x) (item5TranslateSource x e) = e := by
  rw [item5TranslateSource_add, add_neg_cancel]
  simpa [item5TranslateSource] using item5SourceAt_reconstruct e

private def absoluteChildEquiv
    {r N m n o : ℕ} (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length) (owner : Fin (m + 1) → Fin r)
    (i : Fin r) (ho : (item5AllocationSlots owner i).length = o)
    (hn : (a.words i).length = n) :
    (Pt × Item5ChildAllocation (L := JetLeg) a pivot owner i) ≃
      ((Fin o → CoefficientRgEdge) × (Fin (n) → JetLeg) × (Fin (n) → Pt)) :=
  let slots := (finCongr ho.symm).trans (item5AllocationSlotsEquiv owner i)
  let deg := finCongr hn.symm
  { toFun := fun (x, z) =>
      (fun b => item5TranslateSource x (z.2 (slots b)),
        fun k => (z.1.val (deg k)).1,
        fun k => (z.1.val (deg k)).2 + x)
    invFun := fun (e, l, x) =>
      let p := x (deg.symm (pivot i))
      (p, ⟨(fun k => (l (deg.symm k), x (deg.symm k) - p)), sub_self _⟩,
        fun b => item5TranslateSource (-p) (e (slots.symm b)))
    left_inv := by
      rintro ⟨x, z⟩
      dsimp only
      have hp : (z.1.val (deg (deg.symm (pivot i)))).2 + x = x := by
        rw [deg.apply_symm_apply, z.1.property, zero_add]
      apply Prod.ext hp
      apply Prod.ext
      · apply Subtype.ext
        funext k
        change ((z.1.val (deg (deg.symm k))).1,
          (z.1.val (deg (deg.symm k))).2 + x -
            ((z.1.val (deg (deg.symm (pivot i)))).2 + x)) = z.1.val k
        rw [hp, deg.apply_symm_apply, add_sub_cancel_right]
      · funext b
        change item5TranslateSource (-((z.1.val (deg (deg.symm (pivot i)))).2 + x))
          (item5TranslateSource x (z.2 (slots (slots.symm b)))) = z.2 b
        rw [hp, slots.apply_symm_apply, translateSource_cancel]
    right_inv := by
      rintro ⟨e, l, x⟩
      dsimp only
      apply Prod.ext
      · funext b
        change item5TranslateSource (x (deg.symm (pivot i)))
          (item5TranslateSource (-(x (deg.symm (pivot i)))) (e (slots.symm (slots b)))) = e b
        rw [slots.symm_apply_apply]
        simpa using translateSource_cancel (-(x (deg.symm (pivot i)))) (e b)
      · apply Prod.ext
        · funext k
          change l (deg.symm (deg k)) = l k
          rw [deg.symm_apply_apply]
        · funext k
          change x (deg.symm (deg k)) - x (deg.symm (pivot i)) + x (deg.symm (pivot i)) = x k
          rw [deg.symm_apply_apply, sub_add_cancel] }

/-- A sourced child's ordered absolute tests and its positive-field
weight are the degree slice of the tested incoming norm. Reindexing
the field pivot and every allocated edge preserves the complete tuple. -/
theorem packet9_allocatedChild_testedMass_le
    {r N m q o : ℕ} (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length) (owner : Fin (m + 1) → Fin r)
    (i : Fin r) (ho : (item5AllocationSlots owner i).length = o)
    (hn : (a.words i).length = 2 * (q + 1))
    (U : SourceWord → Raw) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ b s : ℝ} (hb : 0 ≤ b) (hs : 0 < s) :
    let slots := (finCongr ho.symm).trans (item5AllocationSlotsEquiv owner i)
    let deg := finCongr hn.symm
    let n := 2 * (q + 1)
    (∑' (x : Pt) (z : Item5ChildAllocation (L := JetLeg) a pivot owner i),
      let E := fun j => item5TranslateSource x (z.2 (slots j))
      let l := fun j => (z.1.val (deg j)).1
      let p := fun j => (z.1.val (deg j)).2 + x
      ENNReal.ofReal (‖U (List.ofFn E) n l p‖ * (b ^ n / n.factorial) *
        s ^ ((n : ℝ) / 2) * s ^ jetWordOrder l *
        Real.exp (κ * conditionalRGPositionTreeLength s (Fin.append p (anchor ∘ E)))) *
        ∏ j, ‖A (slots j).val (E j)‖ₑ) ≤
      packet9TestedPositiveFieldMass U (fun j => A (slots j).val) κ b s := by
  intro slots deg n
  let f (e : Fin o → CoefficientRgEdge) (l : Fin n → JetLeg) (p : Fin n → Pt) :=
    ENNReal.ofReal (‖U (List.ofFn e) n l p‖ * (b ^ n / n.factorial) *
        s ^ ((n : ℝ) / 2) * s ^ jetWordOrder l *
        Real.exp (κ * conditionalRGPositionTreeLength s (Fin.append p (anchor ∘ e))) *
        ∏ j, ‖A (slots j).val (e j)‖)
  calc
    _ = ∑' (e : Fin o → CoefficientRgEdge) (l : Fin n → JetLeg) (p : Fin n → Pt), f e l p := by
      let E := absoluteChildEquiv a pivot owner i ho hn
      have he (x : Pt) (z : Item5ChildAllocation (L := JetLeg) a pivot owner i) :
          let v := E (x, z)
          ENNReal.ofReal (‖U (List.ofFn v.1) n v.2.1 v.2.2‖ * (b ^ n / n.factorial) *
            s ^ ((n : ℝ) / 2) * s ^ jetWordOrder v.2.1 *
            Real.exp (κ * conditionalRGPositionTreeLength s (Fin.append v.2.2 (anchor ∘ v.1)))) *
            ∏ j, ‖A (slots j).val (v.1 j)‖ₑ = f v.1 v.2.1 v.2.2 := by
        intro v
        let w := ‖U (List.ofFn v.1) n v.2.1 v.2.2‖ * (b ^ n / n.factorial) *
          s ^ ((n : ℝ) / 2) * s ^ jetWordOrder v.2.1 *
          Real.exp (κ * conditionalRGPositionTreeLength s (Fin.append v.2.2 (anchor ∘ v.1)))
        change ENNReal.ofReal w * (∏ j, ‖A (slots j).val (v.1 j)‖ₑ) =
          ENNReal.ofReal (w * ∏ j, ‖A (slots j).val (v.1 j)‖)
        have hw : 0 ≤ w := by dsimp [w]; positivity
        rw [ENNReal.ofReal_mul hw, ENNReal.ofReal_prod_of_nonneg (by intros; positivity)]
        simp only [ofReal_norm]
      simp only [← ENNReal.tsum_prod]
      refine (tsum_congr fun (xz : Pt × Item5ChildAllocation (L := JetLeg) a pivot owner i) =>
        he xz.1 xz.2).trans ?_
      exact E.tsum_eq (fun v => f v.1 v.2.1 v.2.2)
    _ ≤ _ := by
      unfold packet9TestedPositiveFieldMass
      exact ENNReal.le_tsum (f := fun j =>
        ∑' (e : Fin o → CoefficientRgEdge) (l : Fin (2 * (j + 1)) → JetLeg)
            (p : Fin (2 * (j + 1)) → Pt),
          ENNReal.ofReal (‖U (List.ofFn e) (2 * (j + 1)) l p‖ *
            (b ^ (2 * (j + 1)) / (2 * (j + 1)).factorial) *
            s ^ (((2 * (j + 1) : ℕ) : ℝ) / 2) * s ^ jetWordOrder l *
            Real.exp (κ * conditionalRGPositionTreeLength s (Fin.append p (anchor ∘ e))) *
            ∏ k, ‖A (slots k).val (e k)‖)) q

/-- At the observation restart the common cutoff bounds the tested
absolute chronological remainder, including any selected connecting
segments and ordinary tag. This uses the mass of the signed addresses
on the cutoff, including their absolute values before testing. -/
theorem packet9RouteB_finiteRestartMass_le_of_weightedBounds
    {G : KernelChart} (Y P : Item5PrescribedExpansion G) (j : ℕ)
    (F : Item5Cutoff) {m q : ℕ}
    (a : Fin m → EdgeSourceProfiles) (slots : Fin (q + 1) ↪ Fin m)
    (k : ℕ+) {B κ b τ C Q f : ℝ} {birth : ℕ → ℝ} (hB : 0 ≤ B) (hb : 0 ≤ b)
    (hMass : ∀ i, (∑' e, ‖packet9LatticeProfiles a k i e‖) ≤ B * ((k : ℕ) : ℝ))
    (hPoint : ∀ i e, ‖packet9LatticeProfiles a k i e‖ ≤ B / ((k : ℕ) : ℝ))
    (keep : ∀ o : Item5Observation,
      (Item5Observation.addressChronological P.toPrimitive Y.toPrimitive j o).Ix → Prop)
    (path : ∀ o : Item5Observation,
      (Item5Observation.addressChronological P.toPrimitive Y.toPrimitive j o).ConnectingSegments)
    (h : P.WeightedMarkedBoundsAt Y F κ b τ C 0 (q + 1) j Q birth f keep path) :
    let s := infraredScale G.shell (j + 1)
    let U := Item5Observation.kernel (fun o =>
      ((Item5Observation.addressChronological P.toPrimitive Y.toPrimitive j o).markedMass
        G F τ (keep o) (path o) : ℂ)) 1
    1 ≤ ((k : ℕ) : ℝ) * s → ((k : ℕ) : ℝ) * s < 2 →
    packet9TestedPositiveFieldMass U (packet9LatticeProfiles (a ∘ slots) k) κ b s ≤
      ENNReal.ofReal (2 * B ^ (q + 1)) * ENNReal.ofReal (f * C * activities j (1 / 4) Q birth) := by
  intro s U hObs hObs'
  have hs : 0 < s := div_pos G.shell.dStar.property (by positivity)
  have hSector := h.2.1
  simp only [Nat.add_sub_cancel, mul_zero, zero_mul, Real.rpow_zero, mul_one] at hSector
  refine le_trans ?_ (packet9_testedFieldMass_le_of_jointSectorMass U (a ∘ slots) k hB
    (hMass (slots 0)) (fun i => hPoint (slots i)) hs hb hObs hObs' hSector)
  let A := packet9LatticeProfiles (a ∘ slots) k
  let V (n : ℕ) := ∑' e : Fin (q + 1) → CoefficientRgEdge,
    ∑' l : Fin n → JetLeg, ∑' x : Fin n → Pt,
    ENNReal.ofReal (‖U (List.ofFn e) n l x‖ * (b ^ n / n.factorial) * s ^ ((n : ℝ) / 2) *
      s ^ jetWordOrder l * Real.exp (κ * conditionalRGPositionTreeLength s (Fin.append x (anchor ∘ e))) *
      ∏ i, ‖A i (e i)‖)
  exact ENNReal.tsum_comp_le_tsum_of_injective
    (show Function.Injective (fun d : ℕ => 2 * (d + 1)) by intro i j h; dsimp at h; omega) V

end TiltedIsing.Impl.RG.Weak51
end
