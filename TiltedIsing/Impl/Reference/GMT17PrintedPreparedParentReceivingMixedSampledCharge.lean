-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedSampledCharge
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedFastCharge
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedSampledCharge
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedPreparedResponse
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopChargeTest
import Mathlib.Tactic

/-! # Signed charge sectors at the sampled positions of an inherited child -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- Charge cancellation on the alternating responses of the prepared
word at each placement implies the all-charge coefficient identity.
The finite signed exterior sum is performed before discarding the
unbalanced sector. -/
theorem printedPreparedSampledInheritedChild_value_eq_all_charges_of_alternating
    (D : InfraredShellData) (a w z : ℝ) (j : ℕ) (s : ShellHistory j) (τ : ShellTree j)
    (hZ : ∀ i, 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (d : ℕ) (α : Fin (2 * (d + 1)) → Fin 4) (x : Fin (2 * (d + 1)) → Position)
    (hZero : ¬ InfraredBalancedLabels α →
      ∀ (p : τ.Positions j) (t : Position)
        (T : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ),
        TreeWords.response ((τ.words a j s t p).flatMap (prepareWord z)) d
          (MultilinearMap.alternatization
            (T.compLinearMap fun i => printedColorMap (printedChargeRow (α i)))) = 0) :
    (printedPreparedSampledChildKernel D a j s w z (.inr τ)).value
      (2 * (d + 1)) (fun i => (α i, JetMultiIndex.zero)) x =
      ∑ π : Equiv.Perm (Fin (2 * (d + 1))), (Equiv.Perm.sign π : ℂ) *
        ∑' v : PrintedPreparedChildSector a j s w z (.inr τ) (2 * d + 1) × Position,
          printedPreparedUnpinnedPointRow D (j + 1)
            (fun i => branchPointLeg v.1.val (Fin.cast v.1.property.symm i))
            (α ∘ π) v.1.val.2.coefficient v.2 (x ∘ π) := by
  classical
  by_cases hα : InfraredBalancedLabels α
  · exact printedPreparedSampledChildKernel_value_inherited D a j s hZ hD w z τ
      (2 * d + 1) α hα (by omega) x
  · rw [(printedPreparedSampledChildKernel D a j s w z (.inr τ)).support
      _ _ (fun h => hα h.2.2) _]
    symm
    let F (p : τ.Positions j) := (τ.words a j s 0 p).flatMap (prepareWord z)
    let I (p : τ.Positions j) := {v : TreeWordPointIndex (F p) // ((F p).get v.1).1 = d}
    let P := PrintedPreparedChildSector a j s w z (.inr τ) (2 * d + 1)
    let J := Σ pt : τ.Positions j × Position, I pt.1
    let e : J ≃ P × Position :=
      { toFun := fun ⟨⟨p,t⟩,v⟩ => (⟨⟨p,v.val⟩, by
          change 2 * (((F p).get v.val.1).1 + 1) = (2 * d + 1) + 1
          rw [v.property]
          rfl⟩, t)
        invFun := fun ⟨⟨⟨p,v⟩,hv⟩,t⟩ => ⟨(p,t),v, by
          change 2 * (((F p).get v.1).1 + 1) = (2 * d + 1) + 1 at hv
          change ((F p).get v.1).1 = d
          omega⟩
        left_inv := by rintro ⟨⟨p,t⟩,v⟩; rfl
        right_inv := by rintro ⟨⟨⟨p,v⟩,hv⟩,t⟩; rfl }
    let row (π : Equiv.Perm (Fin (2 * (d + 1)))) (v : P × Position) :=
      printedPreparedUnpinnedPointRow D (j + 1)
        (fun i => branchPointLeg v.1.val (Fin.cast v.1.property.symm i))
        (α ∘ π) v.1.val.2.coefficient v.2 (x ∘ π)
    let g (π : Equiv.Perm (Fin (2 * (d + 1)))) (v : J) :=
      (Equiv.Perm.sign π : ℂ) * row π (e v)
    have hs (π : Equiv.Perm (Fin (2 * (d + 1)))) : Summable (g π) :=
      (((printedPreparedInheritedChildCoefficient_hasSum_physical D a j s hZ hD
        w z τ (2 * d + 1) (α ∘ π) (x ∘ π)).summable.comp_injective e.injective).mul_left _)
    have hrow (pt : τ.Positions j × Position) :
        (∑ v : I pt.1, ∑ π, g π ⟨pt, v⟩) = 0 := by
      let L (i : Fin (2 * (d + 1))) : PlaneField →ₗ[ℂ] ℂ :=
        Finsupp.linearCombination ℂ fun b : Leg =>
          preparedParentCellSample (chartCellSamplingRadius D (j + 1))
            (preparedParentChargeCellSite (α i) b.1) ![(x i).1, (x i).2]
      let T := (MultilinearMap.mkPiAlgebra ℂ (Fin (2 * (d + 1))) ℂ).compLinearMap L
      let A := MultilinearMap.alternatization
        (T.compLinearMap fun i => printedColorMap (printedChargeRow (α i)))
      let G := A.toMultilinearMap.compLinearMap (fun _ => printedFieldTranslate pt.2)
      have ht : TreeWords.response (F pt.1) d G = 0 := by
        have he := printedPreparedTreeWords_translate_response a j s τ pt.1 pt.2 z d A.toMultilinearMap
        change TreeWords.response ((τ.words a j s pt.2 pt.1).flatMap (prepareWord z)) d
          A.toMultilinearMap = TreeWords.response
            ((F pt.1).map (translatePrintedWord pt.2)) d A.toMultilinearMap at he
        rw [response_map_translatePrintedWord] at he
        exact he.symm.trans (hZero hα pt.1 pt.2 T)
      rw [TreeWords.response_eq_sum_pointSector] at ht
      refine (Finset.sum_congr rfl fun v _ => ?_).trans ht
      let leg (i : Fin (2 * (d + 1))) :=
        (v.val.2 (Fin.cast (congrArg (fun k => 2 * (k + 1)) v.property.symm) i)).val
      change (∑ π, g π ⟨pt, v⟩) = v.val.coefficient * G (fun i => planeFieldAt (leg i))
      simp only [G, A, MultilinearMap.compLinearMap_apply, AlternatingMap.coe_multilinearMap,
        MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply, T,
        MultilinearMap.mkPiAlgebra_apply, Units.smul_def,
        ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul, Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin (2 * (d + 1))))) _ _ ?_
      intro π
      simp only [Equiv.inv_apply, Equiv.Perm.inv_def]
      have hp : (∏ i, L i (printedColorMap (printedChargeRow (α i))
          (printedFieldTranslate pt.2 (planeFieldAt (leg (π.symm i)))))) =
          ∏ i, preparedParentSampledFastField D (j + 1) ((α ∘ π) i)
            (printedFieldTranslate pt.2 (planeFieldAt (leg i)))
            ![((x ∘ π) i).1, ((x ∘ π) i).2] := by
        apply Fintype.prod_equiv π.symm
        intro i
        simp only [Function.comp_apply, Equiv.apply_symm_apply]
        exact sampledInheritedPoint_chargeLinearTest D j (α i)
          ![(x i).1, (x i).2] pt.2 (leg (π.symm i))
      rw [hp]
      change (Equiv.Perm.sign π : ℂ) * (v.val.coefficient * _) =
        v.val.coefficient * ((Equiv.Perm.sign π.symm : ℂ) * _)
      rw [Equiv.Perm.sign_symm]
      ac_rfl
    change (∑ π, (Equiv.Perm.sign π : ℂ) * ∑' v, row π v) = 0
    calc
      _ = ∑ π, ∑' v : J, g π v := by
        apply Finset.sum_congr rfl
        intro π _
        rw [← tsum_mul_left]
        exact (e.tsum_eq (fun v => (Equiv.Perm.sign π : ℂ) * row π v)).symm
      _ = ∑' v : J, ∑ π, g π v := (Summable.tsum_finsetSum fun π _ => hs π).symm
      _ = 0 := by
        have h := summable_sum (s := Finset.univ) fun π _ => hs π
        rw [h.tsum_sigma]
        simp only [tsum_fintype, hrow, tsum_zero]

/-- The prepared first positive-shell branch has the full sampled
coefficient in every sector with at least four legs, including when
the branch contains fresh prescribed quartics. -/
theorem printedPreparedSampledShellOneBranch_value_eq_all_charges_of_pos
    (D : InfraredShellData) (a w₁ z₁ w₂ z₂ : ℝ) (hz₁ : ‖(z₁ : ℂ)‖ < 1)
    (hZ : ∀ i : Fin 2, 1 + (![(bareCoordinate a, 0), (w₁, z₁)] i).2 ≠ 0)
    (hD : ∀ i : Fin 2, dressingDefined i.val (![(bareCoordinate a, 0), (w₁, z₁)] i).2)
    {k : ℕ} (trees : Fin (k + 2) → Unit ⊕ ShellTree 0)
    (d : ℕ) (hd : 0 < d) (α : Fin (2 * (d + 1)) → Fin 4)
    (x : Fin (2 * (d + 1)) → Position) :
    let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w₁, z₁)]
    let τ : ShellTree 1 := .inr ⟨k, trees⟩
    (printedPreparedSampledChildKernel D a 1 s w₂ z₂ (.inr τ)).value
      (2 * (d + 1)) (fun i => (α i, JetMultiIndex.zero)) x =
      ∑ π : Equiv.Perm (Fin (2 * (d + 1))), (Equiv.Perm.sign π : ℂ) *
        ∑' v : PrintedPreparedChildSector a 1 s w₂ z₂ (.inr τ) (2 * d + 1) × Position,
          printedPreparedUnpinnedPointRow D 2
            (fun i => branchPointLeg v.1.val (Fin.cast v.1.property.symm i))
            (α ∘ π) v.1.val.2.coefficient v.2 (x ∘ π) := by
  intro s τ
  apply printedPreparedSampledInheritedChild_value_eq_all_charges_of_alternating
    D a w₂ z₂ 1 s τ hZ hD d α x
  intro hα p t T
  apply printedPreparedMixedBranch_response_eq_zero_of_pos a s trees
    (fun i => by cases trees i <;> trivial) rfl ?_ p t z₂ d hd α hα T
  intro i
  fin_cases i
  · simp [s]
  · exact hz₁

end TiltedIsing.Impl.Reference.GMT17Printed
