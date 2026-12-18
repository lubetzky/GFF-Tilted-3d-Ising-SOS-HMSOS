-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceGroupedOwnerPrice
import all TiltedIsing.Impl.RG.SelectedPlaneInputTupleMajorant

/-! # The connected retained-cut series at bounded source order -/

public section

open MeasureTheory
open scoped ENNReal BigOperators
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The full connected cut price, summed over incoming words, retained
cuts and allocations, is quadratic in the incoming activity. The
smallness condition is the same at every source order. -/
theorem packet9RouteB_groupedRetainedPrice_series_le
    {m M : ℕ} (hm : m ≤ M) (j : ℕ) (κ a A B Γ δ : ℝ)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hΓ : 1 ≤ Γ) (hδ : 0 ≤ δ)
    (hRes : a + 4*Real.sqrt Γ ≤ A) (U : SelectedPlaneWords)
    (col : Fin m → Fin 3) :
    let mass : PlaneInputIndex → ℝ≥0∞ := fun ⟨f,l,β,c⟩ =>
      ∫⁻ x, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • x) ∂(U f l β c).variation
    let t := ENNReal.ofReal (2*(B/Γ))
    let E := ∑' p, boundedSourceInputActivity M κ A δ j U p
    t * E ≤ (2 : ℝ≥0∞)⁻¹ →
    ((ENNReal.ofReal δ)^m / (m.factorial : ℝ≥0∞)) *
      (∑' (n : ℕ) (alloc : Fin m → Fin (n+2))
          (p : Fin (n+2) → SelectedScalarInputWord) (S : FiniteWindowPositiveCut p),
        finiteWindowGroupedRetainedPrice j a B Γ mass col alloc p S) ≤
      32 * (2 : ℝ≥0∞)^(m+2) * (t * E^2) := by
  intro mass t E hSmall
  let e := boundedSourceInputActivity M κ A δ j U
  let ownerFactor {n : ℕ} (alloc : Fin m → Fin (n+2)) :=
    ((∏ k, (Fintype.card {l : Fin m // alloc l = k}).factorial : ℕ) : ℝ≥0∞) /
      (m.factorial : ℝ≥0∞)
  have hAlloc (n : ℕ) (alloc : Fin m → Fin (n+2)) :
      (∑' p : Fin (n+2) → SelectedScalarInputWord,
        ((ENNReal.ofReal δ)^m / (m.factorial : ℝ≥0∞)) *
          (∑' S : FiniteWindowPositiveCut p, finiteWindowGroupedRetainedPrice j a B Γ mass col alloc p S)) ≤
        32 * (ownerFactor alloc * (t^(n+1) * E^(n+2))) := by
    let I (p : Fin (n+2) → SelectedScalarInputWord) (k : Fin (n+2)) :=
      finiteWindowAllocatedInputIndex col alloc k (p k)
    have hI : Function.Injective I := fun _ _ h => funext fun k =>
      finiteWindowAllocatedInputIndex_injective col alloc k (congrFun h k)
    calc
      _ ≤ ∑' p : Fin (n+2) → SelectedScalarInputWord,
          (32 * (ownerFactor alloc * t^(n+1))) * ∏ k, e (I p k) := by
        refine ENNReal.tsum_le_tsum fun p => ?_
        have h := packet9RouteB_groupedRetainedPrice_le hm j κ a A B Γ δ ha hB hΓ hδ hRes U col alloc p
        unfold ownerFactor
        rw [Nat.cast_prod]
        calc
          _ = ((ENNReal.ofReal δ)^m *
              (∑' S : FiniteWindowPositiveCut p, finiteWindowGroupedRetainedPrice j a B Γ mass col alloc p S)) *
              (m.factorial : ℝ≥0∞)⁻¹ := by rw [div_eq_mul_inv]; ac_rfl
          _ ≤ _ := by
            refine (mul_le_mul' h le_rfl).trans_eq ?_
            rw [Finset.prod_mul_distrib]
            simp only [div_eq_mul_inv]
            change 32 * t^(n+1) *
                ((∏ k, ((finiteWindowAllocationDegree alloc k).factorial : ℝ≥0∞)) *
                  ∏ k, e (I p k)) * (m.factorial : ℝ≥0∞)⁻¹ = _
            simp only [finiteWindowAllocationDegree]
            ac_rfl
      _ ≤ ∑' p : Fin (n+2) → PlaneInputIndex,
          (32 * (ownerFactor alloc * t^(n+1))) * ∏ k, e (p k) :=
        ENNReal.tsum_comp_le_tsum_of_injective hI
          (fun p => (32 * (ownerFactor alloc * t^(n+1))) * ∏ k, e (p k))
      _ = _ := by
        rw [ENNReal.tsum_mul_left, tsum_inputProduct_eq_prod_tsum]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        change (32 * (ownerFactor alloc * t^(n+1))) * E^(n+2) = _
        ac_rfl
  calc
    _ = ∑' (n : ℕ) (alloc : Fin m → Fin (n+2)) (p : Fin (n+2) → SelectedScalarInputWord),
        ((ENNReal.ofReal δ)^m / (m.factorial : ℝ≥0∞)) *
          ∑' S : FiniteWindowPositiveCut p, finiteWindowGroupedRetainedPrice j a B Γ mass col alloc p S := by
      simp only [ENNReal.tsum_mul_left]
    _ ≤ ∑' (n : ℕ) (alloc : Fin m → Fin (n+2)), 32 * (ownerFactor alloc * (t^(n+1) * E^(n+2))) :=
      ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum (hAlloc n)
    _ ≤ _ := by
      simp only [tsum_fintype, ← Finset.mul_sum, ENNReal.tsum_mul_left]
      rw [mul_assoc]
      exact mul_le_mul' le_rfl (packet9RouteB_connectedOwnerPrice_tsum_le m t E hSmall)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
