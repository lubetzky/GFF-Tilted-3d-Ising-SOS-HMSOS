-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularDensity
public import TiltedIsing.Impl.RG.TorusFirstTreesBulkIndex

/-! # The same regular torus carrier in the signed and absolute sums -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge

/-- The source-free rooted torus tuples at the common threshold are
exactly the small-pattern tuples used by the regular moving vacuum
estimate. Both sides keep the same physical root and input order
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingVacuum_regularRootedEquiv
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (T : RGTorusShape) (x : HexCoord) :
    let a := min A.cstar (18 * A.shapeConstant)⁻¹
    let q := QuotientAddGroup.mk' (rgPeriodLattice T.basis)
    let Rooted := {p : FirstTreeInputTupleIndex
      (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) // q x ∈ witnessFirstStepVacuumCells p}
    let R := {p : Rooted // ¬ torusFirstStepImageTorusLarge T a p.val}
    let I := FirstTreeInputTupleIndex (TorusFirstTreesSmallPattern A T)
    let tp (i : I) : FirstTreeInputTupleIndex (TorusFirstTreesInput T ∅) := ⟨i.1, fun v => .inl (i.2 v).val⟩
    let S := {i : I // q x ∈ witnessFirstStepVacuumCells (tp i) ∧
      ∀ v, (rgTorusPatternSize (i.2 v).val : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)}
    ∃ e : S ≃ R, ∀ i, (e i).val.val = tp i.val := by
  intro a q Rooted R I tp S
  let supportSize := (18 * A.shapeConstant)⁻¹
  let N : ℝ := T.scale
  have hn : 0 ≤ N := by positivity
  let input (p : Rooted) (j : Fin (p.val.1 + 1)) := torusFirstTreesInputPattern (p.val.2 j)
  have heq (p : Rooted) (j : Fin (p.val.1 + 1)) :
      p.val.2 j = Sum.inl (input p j) := by
    dsimp only [input]
    generalize p.val.2 j = u
    cases u with
    | inl u => rfl
    | inr u => exact (Finset.notMem_empty u.val u.property).elim
  have hsmall (p : R) (j : Fin (p.val.val.1 + 1)) :
      (rgTorusPatternSize (input p.val j) : ℝ) < a * N := by
    by_contra! h
    exact p.property ⟨j, input p.val j, heq p.val j, h⟩
  let back (p : R) : I :=
    ⟨p.val.val.1, fun j => ⟨input p.val j, (hsmall p j).trans_le
      (mul_le_mul_of_nonneg_right (min_le_left A.cstar supportSize) hn)⟩⟩
  have hback (p : R) : tp (back p) = p.val.val := by
    exact congrArg (Sigma.mk p.val.val.1) (funext fun j => (heq p.val j).symm)
  let g (p : R) : S :=
    ⟨back p, by rw [hback]; exact p.val.property,
      fun j => (hsmall p j).trans_le (mul_le_mul_of_nonneg_right (min_le_right A.cstar supportSize) hn)⟩
  let f (i : S) : R := ⟨⟨tp i.val, i.property.1⟩, by
    rintro ⟨j, P, he, hj⟩
    change Sum.inl (i.val.2 j).val = Sum.inl P at he
    have hv : (rgTorusPatternSize (i.val.2 j).val : ℝ) < a * N := by
      change _ < min A.cstar supportSize * N
      rw [min_mul_of_nonneg _ _ hn]
      exact lt_min (i.val.2 j).property (i.property.2 j)
    exact (not_lt_of_ge hj) ((Sum.inl.inj he) ▸ hv)⟩
  have htp : Function.Injective tp := by
    rintro ⟨n, p⟩ ⟨m, r⟩ he
    have hnm : n = m := congrArg Sigma.fst he
    subst m
    apply congrArg (Sigma.mk n)
    apply funext
    intro j
    apply Subtype.ext
    have h : (fun v => Sum.inl (p v).val : Fin (n + 1) → TorusFirstTreesInput T ∅) =
        (fun v => Sum.inl (r v).val) := Sigma.mk.inj_iff.mp he |>.2 |> eq_of_heq
    exact Sum.inl.inj (congrFun h j)
  refine ⟨⟨f, g, ?_, ?_⟩, fun _ => rfl⟩
  · intro i
    apply Subtype.ext
    exact htp (hback (f i))
  · intro p
    apply Subtype.ext
    apply Subtype.ext
    exact hback p

end TiltedIsing.Impl.Transfer
