-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceSummable
import Mathlib.Tactic

/-! # Removing the finite source-edge restriction in the rooted sum -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge Grassmann
open scoped BigOperators ENNReal

/-- The complete labelled pattern series has the same bound as the
uniformly bounded finite-source carriers. Each finite sample of
labelled tuples uses only finitely many pure-source vertices
(the proof of Theorem 5.13 [`thm:bulk-first-step`]). -/
theorem firstTreePatternSeries_le_of_finiteSourceCarriers
    (support : FirstSourceCombinedInput → Finset HexVertex)
    (activity : FirstSourceCombinedInput → ℝ≥0∞)
    (k : HexVertex → HexVertex → ℝ≥0∞) (root : HexVertex) (M : ℝ≥0∞)
    (h : ∀ J, firstTreePatternSeries (support ∘ firstSourceFiniteInputMap J)
      (activity ∘ firstSourceFiniteInputMap J) k root ≤ M) :
    firstTreePatternSeries support activity k root ≤ M := by
  let Index (P : Type) := Σ r : ℕ,
    {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees} × (Fin (r+1) → P)
  let full := fun (i : Index FirstSourceCombinedInput) =>
    firstTreePatternParentTerm (firstTreeLabelledParent i.2.1) support activity k root i.2.2 /
      (i.1.factorial : ℝ≥0∞)
  let finite := fun J (i : Index (FirstSourceFiniteInput J)) =>
    firstTreePatternParentTerm (firstTreeLabelledParent i.2.1)
      (support ∘ firstSourceFiniteInputMap J) (activity ∘ firstSourceFiniteInputMap J) k root i.2.2 /
      (i.1.factorial : ℝ≥0∞)
  have hflatten {P : Type} (s : P → Finset HexVertex) (a : P → ℝ≥0∞) :
      firstTreePatternSeries s a k root = ∑' i : Index P,
        firstTreePatternParentTerm (firstTreeLabelledParent i.2.1) s a k root i.2.2 /
          (i.1.factorial : ℝ≥0∞) := by
    unfold firstTreePatternSeries
    rw [ENNReal.tsum_sigma']
    apply tsum_congr
    intro r
    rw [ENNReal.tsum_prod', div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro tree
    simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
  rw [hflatten]
  change (∑' i, full i) ≤ M
  apply ENNReal.summable.tsum_le_of_sum_le
  intro A
  let pureEdges (q : FirstSourceCombinedInput) : Finset FirstSourceEdge :=
    Sum.elim (fun _ => ∅) (fun e => {e}) q
  let J := A.biUnion fun i => Finset.univ.biUnion fun v => pureEdges (i.2.2 v)
  let restrict (i : {i // i ∈ A}) : Index (FirstSourceFiniteInput J) :=
    ⟨i.val.1, i.val.2.1, fun v =>
      match he : i.val.2.2 v with
      | .inl p => .inl p
      | .inr e => .inr ⟨e, Finset.mem_biUnion.mpr ⟨i.val,i.property,
          Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,by simp [pureEdges,he]⟩⟩⟩⟩
  let lift (i : Index (FirstSourceFiniteInput J)) : Index FirstSourceCombinedInput :=
    ⟨i.1, i.2.1, firstSourceFiniteInputMap J ∘ i.2.2⟩
  have hl (i : {i // i ∈ A}) : lift (restrict i) = i.val := by
    apply congrArg (fun p => (⟨i.val.1,i.val.2.1,p⟩ : Index FirstSourceCombinedInput))
    funext v
    change firstSourceFiniteInputMap J ((restrict i).2.2 v) = _
    dsimp only [restrict]
    split <;> rename_i x hx <;> exact hx.symm
  have hinj : Function.Injective restrict :=
    fun i j hij => Subtype.ext ((hl i).symm.trans ((congrArg lift hij).trans (hl j)))
  have he (i : {i // i ∈ A}) : finite J (restrict i) = full i.val := by
    rw [← hl i]
    rfl
  calc
    _ = ∑ i ∈ A.attach, finite J (restrict i) := by
      simp_rw [he]
      exact (Finset.sum_attach A full).symm
    _ = ∑ i ∈ A.attach.image restrict, finite J i :=
      (Finset.sum_image hinj.injOn).symm
    _ ≤ ∑' i, finite J i := ENNReal.sum_le_tsum _
    _ ≤ M := by
      rw [← hflatten]
      exact h J

end TiltedIsing.Impl.RG
