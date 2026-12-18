-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowRetainedPriceSeries
import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedProperUnary
import TiltedIsing.Impl.Reference.PositionUndividedRowBudget

/-! # The common price of the grouped proper unary cuts -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The proper unary part of the grouped retained-cut price pays
the inverse-square reserve on the actual incoming word index. -/
theorem finiteWindowGroupedRetainedPrice_properUnary_le
    {m : ℕ} (j : ℕ) (a A B Γ : ℝ)
    (ha : 0 ≤ a) (hA : 0 < A) (hΓ : 0 ≤ Γ)
    (hReserve : a + A/4 ≤ A) (hGram : Γ ≤ (A/4)^2)
    (M : PlaneInputIndex → ℝ≥0∞) (col : Fin m → Fin 3) (alloc : Fin m → Fin 1) :
    let R := ((2 : ℝ)^j)⁻¹
    (∑' k : FiniteWindowGroupedCutIndex 0,
      if 0 < (finiteWindowGroupedCut k.1 k.2).pairs then
        finiteWindowGroupedRetainedPrice j a B Γ M col alloc k.1 k.2 else 0) ≤
      ENNReal.ofReal (16*Γ/A^2) * ∑' v : SelectedScalarInputWord,
        ENNReal.ofReal (A^v.1.val * (Real.sqrt R)^v.1.val *
          R^(ordinaryJetOrder (selectedPlaneDirections ∘ v.2) + m) / R^2) *
            M (finiteWindowAllocatedInputIndex col alloc 0 v) := by
  classical
  intro R
  let raw (p : Fin 1 → SelectedScalarInputWord) (S : FiniteWindowPositiveCut p) :=
    if 0 < (finiteWindowGroupedCut p S).pairs then
      finiteWindowGroupedRetainedPrice j a B Γ M col alloc p S else 0
  let e : (Fin 1 → SelectedScalarInputWord) ≃ SelectedScalarInputWord :=
    { toFun := fun p => p 0
      invFun := fun v _ => v
      left_inv := fun p => funext fun k => congrArg p (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }
  rw [← e.tsum_eq, ← ENNReal.tsum_mul_left]
  change (∑' k : FiniteWindowGroupedCutIndex 0, raw k.1 k.2) ≤ _
  rw [ENNReal.tsum_sigma']
  apply ENNReal.tsum_le_tsum
  intro p
  have hp : p = fun _ => p 0 := e.left_inv p |>.symm
  generalize hv : p 0 = v at hp ⊢
  subst p
  let β := Prod.fst ∘ v.2
  let dirs := selectedPlaneDirections ∘ v.2
  let K (S : FiniteWindowPositiveCut (r := 0) (fun _ => v)) :=
    finiteWindowGroupedCut (r := 0) (fun _ => v) S
  let I := {S : FiniteWindowPositiveCut (r := 0) (fun _ => v) // 0 < (K S).pairs}
  let J := NativePositionProperUnarySubset β
  let F (x : I) : J := ⟨K x.val,x.property⟩
  have hF : Function.Injective F := fun _ _ h => Subtype.ext
    (nativePositionRetainedSubsetOfSlots_injective (fun _ : Fin 1 => v.1.property.1)
      (fun _ => β) (congrArg Subtype.val h))
  let n := M (finiteWindowAllocatedInputIndex col alloc 0 v)
  let cost (s : J) :=
    finiteWindowRetainedCutPrice (m := m) s.val (fun _ => dirs) a B Γ R 1 (fun _ => n)
  have hRestrict : (∑' S, raw (fun _ => v) S) = ∑' S : I, raw (fun _ => v) S.val := by
    symm
    apply tsum_subtype_eq_of_support_subset
    intro S hS
    change 0 < (K S).pairs
    by_contra hn
    exact hS (if_neg hn)
  rw [hRestrict]
  have hCost (S : I) : raw (fun _ => v) S.val = cost (F S) := by
    unfold raw
    rw [if_pos S.property]
    unfold finiteWindowGroupedRetainedPrice cost
    simp only [Nat.cast_zero, zero_add, inv_one]
    congr 1
    exact funext fun k => congrArg (fun k => M (finiteWindowAllocatedInputIndex col alloc k v))
      (Subsingleton.elim (α := Fin 1) k 0)
  simp_rw [hCost]
  exact (ENNReal.tsum_comp_le_tsum_of_injective hF cost).trans
    (finiteWindowRetainedCutPrice_tsum_le_of_properUnary v.1.property.1 β dirs a A B Γ R
      ha hA hΓ (by dsimp [R]; positivity) hReserve hGram n)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
