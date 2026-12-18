-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourcePivot
public import TiltedIsing.Impl.RG.JetKernelOneStepPositiveSum
import Mathlib.Tactic

/-! # Summing the pinned allocation and the selected parent lines -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators

/-- Relative field and source coordinates assigned to a single actual child. -/
abbrev Item5ChildAllocation {L : Type*} {r N m : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length) (owner : Fin (m + 1) → Fin r) (i : Fin r) :=
  {z : Fin (a.words i).length → L × Pt // (z (pivot i)).2 = 0} ×
    ({j : Fin (m + 1) // owner j = i} → CoefficientRgEdge)

/-- A source-pinned Wick configuration is a product of independent
relative child fibres and ordinary rooted pivot displacements. -/
noncomputable def item5PinnedBranchEquiv {L : Type*} {r N m : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length) (owner : Fin (m + 1) → Fin r) (y : Pt) :
    ((Fin N → L × Pt) × Item5PinnedSources m y) ≃
      (((i : Fin r) → Item5ChildAllocation (L := L) a pivot owner i) ×
        {x : Fin r → Pt // x (owner 0) = 0}) :=
  let E := Equiv.piCongrFiberwise (f := owner)
    (fun i => Equiv.refl ({j : Fin (m + 1) // owner j = i} → CoefficientRgEdge))
  (item5PinnedAllocationEquiv a pivot owner y).trans
  { toFun := fun ⟨z, e, x⟩ => (fun i => (z i, E e i), item5SourcePivotsZeroEquiv owner y e x)
    invFun := fun u =>
      let e := E.symm (fun i => (u.1 i).2)
      (fun i => (u.1 i).1, ⟨e, (item5SourcePivotsZeroEquiv owner y e).symm u.2⟩)
    left_inv := by
      rintro ⟨z, e, x⟩
      have he : E.symm (fun i => E e i) = e := E.symm_apply_apply e
      refine Prod.ext rfl ?_
      apply Sigma.subtype_ext he
      change (((item5SourcePivotsZeroEquiv owner y (E.symm (fun i => E e i))).symm
        (item5SourcePivotsZeroEquiv owner y e x))).val = x.val
      rw [he]
      exact congrArg Subtype.val ((item5SourcePivotsZeroEquiv owner y e).symm_apply_apply x)
    right_inv := by
      rintro ⟨z, x⟩
      let e := E.symm (fun i => (z i).2)
      refine Prod.ext ?_ ((item5SourcePivotsZeroEquiv owner y e).apply_symm_apply x)
      funext i
      exact Prod.ext rfl (congrFun (E.apply_symm_apply (fun i => (z i).2)) i) }

/-- Sum the pointwise positive branch majorant over all ordered fields
and sources with the first source pinned. The product estimate uses the
actual parent displacements of the Wick tree. The hypotheses on the row
being summed are pointwise, and the other bounds are on primitive rows. -/
theorem item5_pinnedBranch_sum_le_of_factors {r q n m : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (owner : Fin (m + 1) → Fin (r + 1)) (y : Pt)
    (A : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) a pivot owner i → ℝ)
    (N : Fin (r + 1) → ℝ)
    (hA : ∀ i z, 0 ≤ A i z) (hAs : ∀ i, Summable (A i))
    (hN : ∀ i, ∑' z, A i z ≤ N i)
    (row : ((i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) a pivot owner i) →
      {i : Fin (r + 1) // i ≠ owner 0} → Pt → ℝ)
    (B : {i : Fin (r + 1) // i ≠ owner 0} → ℝ) (hBn : ∀ i, 0 ≤ B i)
    (hrow : ∀ z i x, 0 ≤ row z i x)
    (hrs : ∀ z i, Summable (row z i)) (hB : ∀ z i, ∑' x, row z i x ≤ B i)
    (D : ℝ) (hD : 0 ≤ D)
    (F : ((Fin (q + q + n) → JetLeg × Pt) × Item5PinnedSources m y) → ℝ)
    (hF : ∀ z, 0 ≤ F z) :
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
      (fun e : ForestPair (Fin (r + 1)) => e.1.2) h.1.val
    let hc : G.Connected := (wickSpanningTrees_isTree h.1.property).connected
    let E := item5PinnedBranchEquiv (L := JetLeg) a pivot owner y
    (∀ z x, F (E.symm (z, x)) ≤ D * (∏ i, A i (z i)) *
      ∏ i, row z i (x.val i.val - x.val (renormalizedAnchorParent G hc (owner 0) i))) →
    Summable F ∧ (∑' z, F z) ≤ D * (∏ i, N i) * ∏ i, B i := by
  intro G hc E hpoint
  have hU :
      @Finset.univ {i : Fin (r + 1) // i ≠ owner 0}
        (@Subtype.fintype (Fin (r + 1)) (fun i => i ≠ owner 0)
          (fun i => @instDecidableNot (i = owner 0) (instDecidableEqFin (r + 1) i (owner 0)))
          (Fin.fintype (r + 1))) =
      @Finset.univ {i : Fin (r + 1) // i ≠ owner 0}
        (@Subtype.fintype (Fin (r + 1)) (fun i => i ≠ owner 0)
          (fun i => @instDecidableNot (i = owner 0) (Classical.propDecidable (i = owner 0)))
          (Fin.fintype (r + 1))) := by
    ext i
    simp
  have hsum := jetKernelOneStep_graph_spatial_sum G hc (owner 0) A N
    hA hAs hN row B hBn hrow hrs hB D hD (F ∘ E.symm)
    (fun z => hF (E.symm z))
    (fun z x => by simpa only [Function.comp_apply, hU] using (hpoint z x))
  refine ⟨E.symm.summable_iff.mp hsum.1, (E.symm.tsum_eq F).symm.trans_le ?_⟩
  simpa only [Function.comp_apply, ← hU] using hsum.2

end TiltedIsing.Impl.RG.Packet3
