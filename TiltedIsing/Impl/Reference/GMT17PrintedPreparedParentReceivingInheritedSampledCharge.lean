-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedTreeCharge
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildValue
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTreeTranslation
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopChargeTest
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedPreparedResponse
import Mathlib.Tactic

/-! # Charge cancellation of sampled inherited words before projection -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

private theorem sampledInheritedPoint_chargeLinearTest (D : InfraredShellData) (j : ℕ) (α : Fin 4)
    (u : Fin 2 → ℤ) (t : Position) (v : Leg) :
    let L : PlaneField →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ fun b : Leg =>
      preparedParentCellSample (chartCellSamplingRadius D (j + 1)) (preparedParentChargeCellSite α b.1) u
    L (printedColorMap (printedChargeRow α) (printedFieldTranslate t (planeFieldAt v))) =
      preparedParentSampledFastField D (j + 1) α (printedFieldTranslate t (planeFieldAt v)) u := by
  classical
  intro L
  have hc (b : Leg) :
      printedColorMap (printedChargeRow α) (planeFieldAt b) =
        chartMajoranaInverseEntry b.2 α • planeFieldAt (b.1, 0) := by
    rw [printedColorMap_at, Finset.sum_eq_single 0]
    · simp [printedChargeRow]
    · intro γ _ hγ
      simp [printedChargeRow, hγ]
    · simp
  rw [printedFieldTranslate_at, map_smul, hc, map_smul]
  simp only [smul_eq_mul, L, planeFieldAt, Finsupp.linearCombination_single,
    preparedParentSampledFastField, Finsupp.smul_single', mul_one,
    Finsupp.sum_single_index, zero_mul, mul_assoc]

private theorem printedPreparedInheritedChild_sampledPoints_eq_zero
    (D : InfraredShellData) (a z : ℝ) (j : ℕ) (s : ShellHistory j) (τ : ShellTree j)
    (hτ : τ.OnlyInherited j) (hzero : (s 0).2 = 0)
    (hguard : ∀ i, ‖((s i).2 : ℂ)‖ < 1) (p : τ.Positions j) (t : Position)
    (d : ℕ) (α : Fin (2 * (d + 1)) → Fin 4) (hα : ¬ InfraredBalancedLabels α)
    (x : Fin (2 * (d + 1)) → Position) :
    let F := (τ.words a j s 0 p).flatMap (prepareWord z)
    let I := {v : TreeWordPointIndex F // (F.get v.1).1 = d}
    let leg (v : I) (i : Fin (2 * (d + 1))) :=
      (v.val.2 (Fin.cast (congrArg (fun k => 2 * (k + 1)) v.property.symm) i)).val
    (∑ v : I, printedPreparedUnpinnedPointRow D (j + 1) (leg v) α v.val.coefficient t x) = 0 := by
  classical
  intro F I leg
  let L (i : Fin (2 * (d + 1))) : PlaneField →ₗ[ℂ] ℂ :=
    Finsupp.linearCombination ℂ fun b : Leg =>
      preparedParentCellSample (chartCellSamplingRadius D (j + 1))
        (preparedParentChargeCellSite (α i) b.1) ![(x i).1, (x i).2]
  let T := (MultilinearMap.mkPiAlgebra ℂ (Fin (2 * (d + 1))) ℂ).compLinearMap L
  let H := T.compLinearMap (fun i => printedColorMap (printedChargeRow (α i)))
  let G := H.compLinearMap (fun _ => printedFieldTranslate t)
  have htest : TreeWords.response F d G = 0 := by
    have h := printedPreparedTreeWords_translate_response a j s τ p t z d H
    change TreeWords.response ((τ.words a j s t p).flatMap (prepareWord z)) d H =
      TreeWords.response (F.map (translatePrintedWord t)) d H at h
    rw [response_map_translatePrintedWord] at h
    rw [← h]
    exact printedPreparedTree_orderedChargeBalanced_of_onlyInherited a j s τ hτ hzero
      hguard p t z d α hα T
  rw [TreeWords.response_eq_sum_pointSector] at htest
  refine (Finset.sum_congr rfl fun v _ => congrArg (v.val.coefficient * ·) ?_).trans htest
  simp only [G, H, T, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
  exact Finset.prod_congr rfl fun i _ =>
    (sampledInheritedPoint_chargeLinearTest D j (α i) ![(x i).1, (x i).2] t (leg v i)).symm

/-- An unbalanced sampled inherited coefficient vanishes separately at
each coset of every guarded tree whose positive-shell children are
inherited. The finite ordered response cancels at each original
placement before spatial summation or exterior projection. -/
theorem printedPreparedInheritedChild_coefficient_eq_zero_of_onlyInherited
    (D : InfraredShellData) (a w z : ℝ) (j : ℕ) (s : ShellHistory j) (τ : ShellTree j)
    (hτ : τ.OnlyInherited j) (hzero : (s 0).2 = 0)
    (hguard : ∀ i, ‖((s i).2 : ℂ)‖ < 1)
    (hZ : ∀ i, 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (d : ℕ) (start : Position) (α : Fin (2 * (d + 1)) → Fin 4)
    (hα : ¬ InfraredBalancedLabels α) (x : Fin (2 * d + 1) → Position) :
    printedPreparedChildCoefficient D a j s w z (.inr τ)
      (2 * d + 1) start α x = 0 := by
  classical
  let P := PrintedPreparedChildSector a j s w z (.inr τ) (2 * d + 1)
  let F (p : τ.Positions j) := (τ.words a j s 0 p).flatMap (prepareWord z)
  let I (p : τ.Positions j) := {v : TreeWordPointIndex (F p) // ((F p).get v.1).1 = d}
  let e : (Σ p : τ.Positions j, I p) ≃ P :=
    { toFun := fun ⟨p,v⟩ => ⟨⟨p,v.val⟩, by
        change 2 * (((F p).get v.val.1).1 + 1) = (2 * d + 1) + 1
        rw [v.property]
        rfl⟩
      invFun := fun ⟨⟨p,v⟩,hv⟩ => ⟨p, v, by
        change 2 * (((F p).get v.1).1 + 1) = (2 * d + 1) + 1 at hv
        change ((F p).get v.1).1 = d
        omega⟩
      left_inv := by rintro ⟨p,v⟩; rfl
      right_inv := by rintro ⟨⟨p,v⟩,hv⟩; rfl }
  let f (v : P) (t : Position) :=
    printedPreparedChildCoefficientRow D a j s w z (.inr τ) (2 * d + 1) start α (v, (t, x))
  have hs :=
    (printedPreparedChildCoefficient_summable D a j s hZ hD w z (.inr τ) (2 * d + 1) start α).1
  let embed (v : Position × P) : P × (Position × (Fin (2 * d + 1) → Position)) :=
    (v.2, (v.1, x))
  have hembed : Function.Injective embed := fun _ _ h =>
    Prod.ext (congrArg (fun p => p.2.1) h) (congrArg Prod.fst h)
  have hsum : Summable (fun v : Position × P => f v.2 v.1) :=
    (hs.comp_injective hembed).of_norm
  have hz (t : Position) : (∑' v : P, f v t) = 0 := by
    rw [← e.tsum_eq (fun v => f v t)]
    have hsigma : Summable (fun v : Σ p, I p => f (e v) t) :=
      ((hsum.prod_factor t).comp_injective e.injective)
    rw [hsigma.tsum_sigma]
    have h (p : τ.Positions j) : (∑' v : I p, f (e ⟨p, v⟩) t) = 0 := by
      rw [tsum_fintype]
      exact printedPreparedInheritedChild_sampledPoints_eq_zero D a z j s τ hτ hzero hguard p
        (start + chartCellDisplacement t) d α hα (Fin.cons (α := fun _ => Position) 0 x)
    simp only [h, tsum_zero]
  change (∑' v : P × Position, f v.1 v.2) = _
  calc
    _ = ∑' v : Position × P, f v.2 v.1 :=
      (Equiv.prodComm P Position).tsum_eq (fun v => f v.2 v.1)
    _ = 0 := by rw [hsum.tsum_prod]; simp only [hz, tsum_zero]

/-- For an inherited-only tree, the sampled child coefficient is the
complete signed sum over the two physical starts in every charge sector,
including the zero supplied by charge conservation in unbalanced sectors. -/
theorem printedPreparedSampledInheritedChild_value_eq_all_charges_of_onlyInherited
    (D : InfraredShellData) (a w z : ℝ) (j : ℕ) (s : ShellHistory j) (τ : ShellTree j)
    (hτ : τ.OnlyInherited j) (hzero : (s 0).2 = 0)
    (hguard : ∀ i, ‖((s i).2 : ℂ)‖ < 1)
    (hZ : ∀ i, 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (d : ℕ) (α : Fin (2 * (d + 1)) → Fin 4) (x : Fin (2 * (d + 1)) → Position) :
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
    apply Finset.sum_eq_zero
    intro π _
    have hβ : ¬ InfraredBalancedLabels (α ∘ π) :=
      fun h => hα ((jetBalanced_comp (fun i => (α i, JetMultiIndex.zero)) π).mp h)
    let y (i : Fin (2 * d + 1)) := (x ∘ π) i.succ - (x ∘ π) 0
    have he (t : Position) := printedPreparedInheritedChild_coefficient_eq_zero_of_onlyInherited
      D a w z j s τ hτ hzero hguard hZ hD d t (α ∘ π) hβ y
    have h := printedPreparedInheritedChildCoefficient_hasSum_physical
      D a j s hZ hD w z τ (2 * d + 1) (α ∘ π) (x ∘ π)
    rw [h.tsum_eq, he 0, he (1, 0), add_zero, zero_mul, mul_zero]

end TiltedIsing.Impl.Reference.GMT17Printed
