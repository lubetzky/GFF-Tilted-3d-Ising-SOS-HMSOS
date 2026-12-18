-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowRetainedPriceSeries
public import TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrenceEnvelope
import all TiltedIsing.Impl.RG.SelectedPlaneInputTupleMajorant
import Mathlib.Data.Nat.Factorial.BigOperators

public section

open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- For a fixed ordered allocation, the connected retained cuts spend the source factorial
once across the entire input tuple. -/
theorem packet9MarkedRetainedPrice_tsum_le_of_wordPrice
    {n m : ℕ} (j : ℕ) (a A B Γ δ : ℝ)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hΓ : 1 ≤ Γ) (hδ : 0 ≤ δ) (hRes : a + 4*Real.sqrt Γ ≤ A)
    (M : PlaneInputIndex → ℝ≥0∞)
    (col : Fin m → Fin 3) (alloc : Fin m → Fin (n+2))
    (p : Fin (n+2) → SelectedScalarInputWord) :
    (ENNReal.ofReal δ)^m *
      (∑' S : FiniteWindowPositiveCut p, finiteWindowGroupedRetainedPrice j a B Γ M col alloc p S) ≤
      32 * ENNReal.ofReal (m.factorial : ℝ) * (ENNReal.ofReal (2*(B/Γ))^(n+1) *
        ∏ k, packet9MarkedEnvelopeActivity m A δ j M (finiteWindowAllocatedInputIndex col alloc k (p k))) := by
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
      (Nat.succ_pos n) hSrc dirs a A B Γ R ha hB hΓ hR hRes factor (fun k => M (E k))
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
    R^(ordinaryJetOrder (dirs k)+src k) / R^2) * M (E k)
  let d := ENNReal.ofReal δ
  have hA : 0 ≤ A := (add_nonneg ha (by positivity)).trans hRes
  have hInput (k : Fin (n+2)) : d^(src k) * J k = ENNReal.ofReal ((src k).factorial : ℝ) *
      packet9MarkedEnvelopeActivity m A δ j M (E k) := by
    have hMk : src k ≤ m := by
      simpa only [src, finiteWindowAllocationDegree, Fintype.card_fin] using
        (Fintype.card_le_of_injective Subtype.val Subtype.val_injective :
          Fintype.card {l : Fin m // alloc l = k} ≤ Fintype.card (Fin m))
    have hGood : Even (f k) ∧ 0 < f k ∧ src k ≤ m :=
      ⟨(p k).1.property.1, (p k).1.property.2, hMk⟩
    let c := A^(f k) * (Real.sqrt R)^(f k) * R^(ordinaryJetOrder (dirs k)+src k) / R^2
    have hEq : ENNReal.ofReal ((src k).factorial : ℝ) *
        ENNReal.ofReal (c * δ^(src k) / (src k).factorial) =
        ENNReal.ofReal (δ^(src k)) * ENNReal.ofReal c := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    have hActivity : packet9MarkedEnvelopeActivity m A δ j M (E k) =
        ENNReal.ofReal (c * δ^(src k) / (src k).factorial) * M (E k) := by
      simp only [packet9MarkedEnvelopeActivity, E, finiteWindowAllocatedInputIndex, ite_eq_left hGood,
        c, f, dirs, src, R, ordinaryJetOrder, Function.comp_apply, mul_pow] <;> rfl
    rw [hActivity, show J k = ENNReal.ofReal c * M (E k) by rfl, ← mul_assoc,
      ← ENNReal.ofReal_pow hδ, ← hEq, mul_assoc]
  have hfactors : (∏ k, ENNReal.ofReal ((src k).factorial : ℝ)) ≤
      ENNReal.ofReal (m.factorial : ℝ) := by
    have h : (∏ k, (src k).factorial) ≤ m.factorial := by
      rw [hSrc]
      exact Nat.le_of_dvd (Nat.factorial_pos _) (Nat.prod_factorial_dvd_factorial_sum _ _)
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    exact_mod_cast h
  change d^m * (32 * ‖factor‖ₑ * ENNReal.ofReal (2*(B/Γ))^(n+1) * ∏ k, J k) ≤ _
  calc
    _ = (32 * ‖factor‖ₑ * ENNReal.ofReal (2*(B/Γ))^(n+1)) * ∏ k, d^(src k) * J k := by
      rw [Finset.prod_mul_distrib (f := fun k => d^(src k)) (g := J),
        Finset.prod_pow_eq_pow_sum, ← hSrc]
      ac_rfl
    _ ≤ (32 * 1 * ENNReal.ofReal (2*(B/Γ))^(n+1)) *
        ((ENNReal.ofReal (m.factorial : ℝ)) *
          ∏ k, packet9MarkedEnvelopeActivity m A δ j M (E k)) := by
      simp_rw [hInput, Finset.prod_mul_distrib]
      exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hFactor) le_rfl)
        (mul_le_mul' hfactors le_rfl)
    _ = _ := by simp only [E, mul_one]; ac_rfl

/-- The signed connected cut prices are summable over allocations of a fixed arbitrary
number of marks. The coupling smallness is independent of that number. -/
theorem packet9MarkedRetainedPrice_connected_series_le (m : ℕ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ (j : ℕ) (a A B Γ δ : ℝ)
      (ha : 0 ≤ a) (hB : 0 ≤ B) (hΓ : 1 ≤ Γ) (hδ : 0 ≤ δ)
      (hRes : a + 4*Real.sqrt Γ ≤ A) (M : PlaneInputIndex → ℝ≥0∞) (col : Fin m → Fin 3),
      let t := ENNReal.ofReal (2*(B/Γ))
      let e := packet9MarkedEnvelopeActivity m A δ j M
      let E := ∑' p, e p
      t * E ≤ (2 : ℝ≥0∞)⁻¹ →
      (ENNReal.ofReal δ)^m *
        (∑' n : ℕ, ∑' alloc : Fin m → Fin (n+2),
          ∑' p : Fin (n+2) → SelectedScalarInputWord,
            ∑' S : FiniteWindowPositiveCut p,
              finiteWindowGroupedRetainedPrice j a B Γ M col alloc p S) ≤ C * ENNReal.ofReal (m.factorial : ℝ) * t * E^2 := by
  let value (n : ℕ) : ℝ := ((n : ℝ)+2)^m * (1/2)^n
  have hShift := (summable_nat_add_iff 2).mpr
    (summable_pow_mul_geometric_of_norm_lt_one m (r := (1/2 : ℝ)) (by norm_num))
  have hValue : Summable value := by
    refine (hShift.mul_right 4).congr fun n => ?_
    dsimp [value, Function.comp_def]
    push_cast
    rw [show n+2 = (n+1)+1 by omega, pow_succ (1/2 : ℝ), pow_succ (1/2 : ℝ)]
    ring
  let C := 32 * ∑' n, ENNReal.ofReal (value n)
  refine ⟨C, ENNReal.mul_lt_top (by norm_num) hValue.tsum_ofReal_lt_top, ?_⟩
  intro j a A B Γ δ ha hB hΓ hδ hRes M col t e E hSmall
  have hTuple (n : ℕ) (alloc : Fin m → Fin (n+2)) :
      (∑' p : Fin (n+2) → SelectedScalarInputWord,
        (ENNReal.ofReal δ)^m * ∑' S : FiniteWindowPositiveCut p,
          finiteWindowGroupedRetainedPrice j a B Γ M col alloc p S) ≤ 32 * ENNReal.ofReal (m.factorial : ℝ) * (t^(n+1) * E^(n+2)) := by
    let I (p : Fin (n+2) → SelectedScalarInputWord) (k : Fin (n+2)) :=
      finiteWindowAllocatedInputIndex col alloc k (p k)
    have hI : Function.Injective I := fun p p' h => funext fun k =>
      finiteWindowAllocatedInputIndex_injective col alloc k (congrFun h k)
    let V (p : Fin (n+2) → PlaneInputIndex) := 32 * ENNReal.ofReal (m.factorial : ℝ) * (t^(n+1) * ∏ k, e (p k))
    refine ((ENNReal.tsum_le_tsum fun p =>
      packet9MarkedRetainedPrice_tsum_le_of_wordPrice j a A B Γ δ ha hB hΓ hδ hRes M col alloc p).trans
      (ENNReal.tsum_comp_le_tsum_of_injective hI V)).trans_eq ?_
    unfold V
    simp_rw [← mul_assoc, ENNReal.tsum_mul_left]
    rw [tsum_inputProduct_eq_prod_tsum (fun _ : Fin (n+2) => e)]
    simp [E, mul_assoc]
  have hAlloc (n : ℕ) :
      (∑' _ : Fin m → Fin (n+2), 32 * ENNReal.ofReal (m.factorial : ℝ) * (t^(n+1) * E^(n+2))) ≤
        (32 * ENNReal.ofReal (m.factorial : ℝ) * t * E^2) * ENNReal.ofReal (value n) := by
    have hCard : (Fintype.card (Fin m → Fin (n+2)) : ℝ≥0∞) = ((n : ℝ≥0∞)+2)^m := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
    have hStep : t^(n+1)*E^(n+2) ≤ (t*E^2)*((2 : ℝ≥0∞)⁻¹)^n := by
      rw [show t^(n+1)*E^(n+2) = (t*E^2)*(t*E)^n by
        rw [pow_succ t, pow_add E, mul_pow]
        ac_rfl]
      exact mul_le_mul' le_rfl (pow_le_pow_left' hSmall _)
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine (mul_le_mul' hCard.le (mul_le_mul' le_rfl hStep)).trans_eq ?_
    dsimp [value]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by norm_num : 0 ≤ (1/2:ℝ)),
      ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_natCast,
      ENNReal.ofReal_ofNat, ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2),
      ENNReal.ofReal_one, one_div]
    simp only [ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
    ac_rfl
  calc
    _ = ∑' (n : ℕ) (alloc : Fin m → Fin (n+2)) (p : Fin (n+2) → SelectedScalarInputWord),
        (ENNReal.ofReal δ)^m * ∑' S : FiniteWindowPositiveCut p,
          finiteWindowGroupedRetainedPrice j a B Γ M col alloc p S := by
      simp only [ENNReal.tsum_mul_left]
    _ ≤ ∑' n, (32 * ENNReal.ofReal (m.factorial : ℝ) * t * E^2) * ENNReal.ofReal (value n) :=
      (ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum (hTuple n)).trans
        (ENNReal.tsum_le_tsum hAlloc)
    _ = _ := by rw [ENNReal.tsum_mul_left]; dsimp only [C]; ac_rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
