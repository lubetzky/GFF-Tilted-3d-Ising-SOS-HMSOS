-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedSampledCharge
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingSampledCoefficientPacket
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedRawCharge
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedQuadraticCharge
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopMixedPointProduct
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopChargeFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredMass
import Mathlib.Tactic

/-! # Balance of the signed two-leg sampled stencil -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- The signed original point series at arbitrary sample positions is
the printed prepared fibre on preceding-shell sampler packets. Both
physical starts are included before the Fourier pairing. -/
theorem printedPreparedInheritedChild_pointSeries_eq_coefficientPacket
    (D : InfraredShellData) (a w z : ℝ) {j : ℕ} (hj : 1 ≤ j)
    (s : ShellHistory j) (τ : ShellTree j) (hZ : ∀ i, 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (d : ℕ) (α : Fin (2 * (d + 1)) → Fin 4) (x : Fin (2 * (d + 1)) → Position) :
    let q : Probe j (2 * (d + 1)) := ⟨α, fun i => printedPreparedCoefficientPacket D hj (x i)⟩
    (∑ π : Equiv.Perm (Fin (2 * (d + 1))), (Equiv.Perm.sign π : ℂ) *
        ∑' v : PrintedPreparedChildSector a j s w z (.inr τ) (2 * d + 1) × Position,
          printedPreparedUnpinnedPointRow D (j + 1)
            (fun i => branchPointLeg v.1.val (Fin.cast v.1.property.symm i))
            (α ∘ π) v.1.val.2.coefficient v.2 (x ∘ π)) =
      ∑ γ : Fin (2 * (d + 1)) → Fin 4, ∑' p : τ.Positions j,
        torusPairing (preparedParentChargeProbe q γ)
          (TreeWords.symbol ((τ.words a j s 0 p).flatMap (prepareWord z)) d γ) := by
  classical
  intro q
  let F (p : τ.Positions j) := (τ.words a j s 0 p).flatMap (prepareWord z)
  let I (p : τ.Positions j) := {v : TreeWordPointIndex (F p) // ((F p).get v.1).1 = d}
  let P := PrintedPreparedChildSector a j s w z (.inr τ) (2 * d + 1) × Position
  let J := Σ pt : τ.Positions j × Position, I pt.1
  let e : J ≃ P :=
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
  let row (π : Equiv.Perm (Fin (2 * (d + 1)))) (v : P) :=
    printedPreparedUnpinnedPointRow D (j + 1)
      (fun i => branchPointLeg v.1.val (Fin.cast v.1.property.symm i))
      (α ∘ π) v.1.val.2.coefficient v.2 (x ∘ π)
  let g (π : Equiv.Perm (Fin (2 * (d + 1)))) (v : J) := (π.sign : ℂ) * row π (e v)
  let G (γ : Fin (2 * (d + 1)) → Fin 4) (pt : τ.Positions j × Position) :=
    TreeWords.anchorTest (F pt.1) (preparedParentChargeProbe q γ) pt.2
  have hs (π : Equiv.Perm (Fin (2 * (d + 1)))) : Summable (g π) :=
    ((printedPreparedInheritedChildCoefficient_hasSum_physical D a j s hZ hD
      w z τ (2 * d + 1) (α ∘ π) (x ∘ π)).summable.comp_injective e.injective).mul_left _
  have hG (γ : Fin (2 * (d + 1)) → Fin 4) : Summable (G γ) := by
    have hm : Summable fun p => TreeWords.symbolMass (F p) d :=
      ((τ.preparedPointMass_summable a j s hZ hD z 0).mul_left
        ((2 * (d + 1)).factorial : ℝ)).of_nonneg_of_le
        (fun p => TreeWords.symbolMass_nonneg (F p) d) fun p =>
          pointMass_mul_factorial_ge_symbolMass (F p) d
    exact (TreeWords.summable_joint_anchorTest_of_symbolMass F (preparedParentChargeProbe q γ) hm).of_norm
  have hrow (pt : τ.Positions j × Position) :
      (∑ v : I pt.1, ∑ π, g π ⟨pt, v⟩) = ∑ γ, G γ pt := by
    change _ = ∑ γ, TreeWords.anchorTest (F pt.1) (preparedParentChargeProbe q γ) pt.2
    rw [TreeWords.anchorTest_chargeSum_eq_pointSector D (F pt.1) hj q pt.2, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro π _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    let leg (i : Fin (2 * (d + 1))) :=
      (v.val.2 (Fin.cast (congrArg (fun k => 2 * (k + 1)) v.property.symm) i)).val
    change (π.sign : ℂ) * (v.val.coefficient * _) = _
    apply congrArg ((π.sign : ℂ) * ·)
    apply congrArg (v.val.coefficient * ·)
    symm
    refine Fintype.prod_equiv π.symm _ _ fun i => ?_
    change preparedParentRestoredCellFieldTest D q pt.2 i (planeFieldAt (leg (π.symm i))) =
      preparedParentSampledFastField D (j + 1) ((α ∘ π) (π.symm i))
        (printedFieldTranslate pt.2 (planeFieldAt (leg (π.symm i))))
        ![((x ∘ π) (π.symm i)).1, ((x ∘ π) (π.symm i)).2]
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    exact printedPreparedCoefficientPacket_restoredTest D hj α x pt.2 i _
  change (∑ π, (π.sign : ℂ) * ∑' v, row π v) = _
  calc
    _ = ∑ π, ∑' v : J, g π v := by
      apply Finset.sum_congr rfl
      intro π _
      rw [← tsum_mul_left]
      exact (e.tsum_eq (fun v => (π.sign : ℂ) * row π v)).symm
    _ = ∑' v : J, ∑ π, g π v := (Summable.tsum_finsetSum fun π _ => hs π).symm
    _ = ∑' pt : τ.Positions j × Position, ∑ γ, G γ pt := by
      have h := summable_sum (s := Finset.univ) fun π _ => hs π
      rw [h.tsum_sigma]
      exact tsum_congr fun pt => (tsum_fintype _).trans (hrow pt)
    _ = _ := by
      rw [Summable.tsum_finsetSum (fun γ _ => hG γ)]
      apply Finset.sum_congr rfl
      intro γ _
      rw [(hG γ).tsum_prod]
      exact tsum_congr fun p =>
        (TreeWords.hasSum_anchorTest (F p) (preparedParentChargeProbe q γ)).tsum_eq

/-- The signed two-leg point series has the same charge support as the
sampled kernel after subtracting the sine stencil. The test uses the
sampler's entire support, which is the preceding shell's packet ball. -/
theorem printedPreparedSampledMixedBranch_value_eq_all_charges_quadratic {j k : ℕ}
    (D : InfraredShellData) (a w z : ℝ) (s : ShellHistory (j + 1))
    (trees : Fin (k + 2) → Unit ⊕ ShellTree j)
    (htrees : ∀ i, match trees i with | .inl _ => True | .inr τ => τ.OnlyInherited j)
    (hzero : (s 0).2 = 0) (hguard : ∀ i, ‖((s i).2 : ℂ)‖ < 1)
    (hZ : ∀ i, 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 2), dressingDefined i.val (s i).2)
    (α : Fin 2 → Fin 4) (x : Fin 2 → Position) :
    let τ : ShellTree (j + 1) := .inr ⟨k, trees⟩
    (printedPreparedSampledChildKernel D a (j + 1) s w z (.inr τ)).value
      2 (fun i => (α i, JetMultiIndex.zero)) x =
      ∑ π : Equiv.Perm (Fin 2), (π.sign : ℂ) *
        ∑' v : PrintedPreparedChildSector a (j + 1) s w z (.inr τ) 1 × Position,
          printedPreparedUnpinnedPointRow D (j + 2)
            (fun i => branchPointLeg v.1.val (Fin.cast v.1.property.symm i))
            (α ∘ π) v.1.val.2.coefficient v.2 (x ∘ π) := by
  intro τ
  by_cases hα : InfraredBalancedLabels α
  · exact printedPreparedSampledChildKernel_value_inherited D a (j + 1) s hZ hD
      w z τ 1 α hα le_rfl x
  · rw [(printedPreparedSampledChildKernel D a (j + 1) s w z (.inr τ)).support
      _ _ (fun h => hα h.2.2) _]
    symm
    rw [printedPreparedInheritedChild_pointSeries_eq_coefficientPacket D a w z
      (d := 0) (by omega : 1 ≤ j + 1) s τ hZ hD  α x]
    apply printedPreparedTree_preparedQuadratic_eq_zero_on_positiveProbe_of_raw a z (j + 1) s τ hZ hD
    intro Q hQ
    exact printedPreparedMixedBranch_rawQuadratic_eq_zero D a s trees htrees hzero hguard
      hZ hD Q (hQ.symm ▸ hα)

/-- Every receiver-two sampled child has its complete signed point
coefficient. The branching case allows both fresh positive-shell
endpoints and inherited bare trees. -/
theorem printedPreparedSampledShellOneChild_fullCoefficient (D : InfraredShellData)
    (a w₁ z₁ w₂ z₂ : ℝ) (hz₁ : ‖(z₁ : ℂ)‖ < 1)
    (hZ : ∀ i : Fin 2, 1 + (![(bareCoordinate a, 0), (w₁, z₁)] i).2 ≠ 0)
    (hD : ∀ i : Fin 2, dressingDefined i.val (![(bareCoordinate a, 0), (w₁, z₁)] i).2)
    (t : Unit ⊕ ShellTree 1) :
    PrintedPreparedSampledChildFullCoefficient D a 1 ![(bareCoordinate a, 0), (w₁, z₁)] w₂ z₂ t := by
  intro d α x P
  let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w₁, z₁)]
  have hg (i : Fin 2) : ‖((s i).2 : ℂ)‖ < 1 := by
    fin_cases i
    · simp [s]
    · exact hz₁
  rcases t with ⟨⟩ | (τ | ⟨k, trees⟩)
  · exact printedPreparedSampledFresh_value_eq_signed_points D a 1 s w₂ z₂ hZ hD d α x
  · simpa only [P, s, Sum.isLeft, Bool.false_eq_true, ite_false, one_mul] using
      printedPreparedSampledInheritedChild_value_eq_all_charges_of_onlyInherited
        D a w₂ z₂ 1 s (.inl τ) trivial rfl hg hZ hD d α x
  · cases d with
    | zero =>
      simpa only [P, s, Sum.isLeft, Bool.false_eq_true, ite_false, one_mul] using
        printedPreparedSampledMixedBranch_value_eq_all_charges_quadratic D a w₂ z₂ s trees
          (fun i => by cases trees i <;> trivial) rfl hg hZ hD α x
    | succ d =>
      simpa only [P, s, Sum.isLeft, Bool.false_eq_true, ite_false, one_mul] using
        printedPreparedSampledShellOneBranch_value_eq_all_charges_of_pos D a w₁ z₁ w₂ z₂
          hz₁ hZ hD trees (d + 1) (Nat.succ_pos d) α x

end TiltedIsing.Impl.Reference.GMT17Printed
