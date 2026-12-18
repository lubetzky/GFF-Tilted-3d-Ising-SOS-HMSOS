-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedRetainedPrice
public import TiltedIsing.Impl.RG.RouteBReferenceBoundedSourceActivity
public import TiltedIsing.Impl.RG.RouteBReferenceOwnerPrice
import TiltedIsing.Impl.Reference.PositionUndividedRowBudget

/-! # All-order prices on the grouped plane cuts -/

public section

open MeasureTheory
open scoped ENNReal BigOperators
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Summing the retained cuts at a fixed allocation pays the exact
source factorial of each incoming word at the same field price. -/
theorem packet9RouteB_groupedRetainedPrice_le
    {n m M : ℕ} (hm : m ≤ M) (j : ℕ) (κ a A B Γ δ : ℝ)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hΓ : 1 ≤ Γ) (hδ : 0 ≤ δ)
    (hRes : a + 4*Real.sqrt Γ ≤ A) (U : SelectedPlaneWords)
    (col : Fin m → Fin 3) (alloc : Fin m → Fin (n+2))
    (p : Fin (n+2) → SelectedScalarInputWord) :
    let mass : PlaneInputIndex → ℝ≥0∞ := fun ⟨f,l,β,c⟩ =>
      ∫⁻ x, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • x) ∂(U f l β c).variation
    (ENNReal.ofReal δ)^m *
      (∑' S : FiniteWindowPositiveCut p, finiteWindowGroupedRetainedPrice j a B Γ mass col alloc p S) ≤
      32 * ENNReal.ofReal (2*(B/Γ))^(n+1) *
        ∏ k, ((finiteWindowAllocationDegree alloc k).factorial : ℝ≥0∞) *
          boundedSourceInputActivity M κ A δ j U (finiteWindowAllocatedInputIndex col alloc k (p k)) := by
  intro mass
  let R := ((2 : ℝ)^j)⁻¹
  let src k := finiteWindowAllocationDegree alloc k
  let f (k : Fin (n+2)) := (p k).1.val
  let dirs k := selectedPlaneDirections ∘ (p k).2
  let E k := finiteWindowAllocatedInputIndex col alloc k (p k)
  let factor : ℂ := ((↑(n+1 : ℕ) : ℂ) + 1)⁻¹
  have hR : 0 < R := by dsimp only [R]; positivity
  have hSrc : m = ∑ k, src k := by
    simpa only [Fintype.card_fin, Fintype.card_sigma] using
      Fintype.card_congr (finiteWindowAllocationSlots alloc)
  have hCut :=
    finiteWindowRetainedCutPrice_tsum_le_of_connected (β := fun k => Prod.fst ∘ (p k).2)
      (Nat.succ_pos n) hSrc dirs a A B Γ R ha hB hΓ hR hRes factor (fun k => mass (E k))
  let K (S : FiniteWindowPositiveCut p) := finiteWindowGroupedCut p S
  have hK : Function.Injective K :=
    nativePositionRetainedSubsetOfSlots_injective (fun k => (p k).1.property.1) _
  refine (mul_le_mul' le_rfl ((ENNReal.summable.tsum_le_tsum_of_inj K hK
    (fun _ _ => zero_le) (fun _ => le_rfl) ENNReal.summable).trans hCut)).trans ?_
  have hFactor : ‖factor‖ₑ ≤ 1 := by
    rw [← ofReal_norm, show factor = ((↑(n+2 : ℕ) : ℂ))⁻¹ by simp [factor, Nat.cast_add] <;> ring,
      norm_inv, Complex.norm_natCast]
    apply ENNReal.ofReal_le_one.mpr
    apply inv_le_one_of_one_le₀
    exact_mod_cast (show 1 ≤ n+2 by omega)
  let J k := ENNReal.ofReal (A^(f k) * (Real.sqrt R)^(f k) *
    R^(ordinaryJetOrder (dirs k)+src k) / R^2) * mass (E k)
  let d := ENNReal.ofReal δ
  have hA : 0 ≤ A := (add_nonneg ha (by positivity)).trans hRes
  have hInput (k : Fin (n+2)) :
      d^(src k) * J k =
        ((src k).factorial : ℝ≥0∞) * boundedSourceInputActivity M κ A δ j U (E k) := by
    have hMk : src k ≤ m := by
      simpa only [src, finiteWindowAllocationDegree, Fintype.card_fin] using
        (Fintype.card_le_of_injective Subtype.val Subtype.val_injective :
          Fintype.card {l : Fin m // alloc l = k} ≤ Fintype.card (Fin m))
    have hGood : Even (f k) ∧ 0 < f k ∧ src k ≤ M :=
      ⟨(p k).1.property.1, (p k).1.property.2, hMk.trans hm⟩
    let c := A^(f k) * (Real.sqrt R)^(f k) * R^(ordinaryJetOrder (dirs k)+src k) / R^2
    have hEq : ENNReal.ofReal ((src k).factorial : ℝ) *
        ENNReal.ofReal (c * δ^(src k) / (src k).factorial) =
        ENNReal.ofReal (δ^(src k)) * ENNReal.ofReal c := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    have hActivity : boundedSourceInputActivity M κ A δ j U (E k) =
        ENNReal.ofReal (c * δ^(src k) / (src k).factorial) * mass (E k) := by
      simp only [boundedSourceInputActivity, E, finiteWindowAllocatedInputIndex, ite_eq_left hGood,
        c, f, dirs, src, R, ordinaryJetOrder, Function.comp_apply, mul_pow] <;> rfl
    rw [hActivity, show J k = ENNReal.ofReal c * mass (E k) by rfl, ← mul_assoc,
      ← ENNReal.ofReal_pow hδ, ← hEq, ENNReal.ofReal_natCast, mul_assoc]
  change d^m * (32 * ‖factor‖ₑ * ENNReal.ofReal (2*(B/Γ))^(n+1) * ∏ k, J k) ≤ _
  calc
    _ = (32 * ‖factor‖ₑ * ENNReal.ofReal (2*(B/Γ))^(n+1)) * ∏ k, d^(src k) * J k := by
      rw [Finset.prod_mul_distrib (f := fun k => d^(src k)) (g := J),
        Finset.prod_pow_eq_pow_sum, ← hSrc]
      ac_rfl
    _ ≤ _ := by
      simp_rw [hInput]
      simpa only [E, src, mul_one] using
        mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hFactor) le_rfl)
          (le_refl (∏ k, (↑(src k).factorial : ℝ≥0∞) *
            boundedSourceInputActivity M κ A δ j U (E k)))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
