-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedRetainedPrice
public import TiltedIsing.Impl.Reference.PositionPlaneUnaryBudget
import all TiltedIsing.Impl.Reference.PositionPlaneUnaryBudget
import all TiltedIsing.Impl.RG.SelectedPlaneInputTupleMajorant

/-! # Summing the common retained-cut prices -/

public section

open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- Proper contractions of a singleton word have the inverse-square
degree reserve even when the incoming weighted variation is replaced
by a common bound on that word. -/
theorem finiteWindowRetainedCutPrice_tsum_le_of_properUnary
    {f m : ℕ} (hf : Even f) (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (a A B Γ R : ℝ) (ha : 0 ≤ a) (hA : 0 < A) (hΓ : 0 ≤ Γ) (hR : 0 < R)
    (hReserve : a + A/4 ≤ A) (hGram : Γ ≤ (A/4)^2) (M : ℝ≥0∞) :
    (∑' K : NativePositionProperUnarySubset β,
      finiteWindowRetainedCutPrice (m := m) K.val (fun _ => dirs) a B Γ R 1 (fun _ => M)) ≤
      ENNReal.ofReal (16*Γ/A^2) *
        (ENNReal.ofReal (A^f * (Real.sqrt R)^f * R^(ordinaryJetOrder dirs+m) / R^2) * M) := by
  let Q := ENNReal.ofReal (R^m/R^2)
  let J := ENNReal.ofReal ((Real.sqrt R)^f * R^(ordinaryJetOrder dirs))
  let C (K : NativePositionProperUnarySubset β) := finiteWindowRetainedCutFactor K.val a B Γ
  have hC : (∑' K, C K) ≤ ENNReal.ofReal ((16*Γ/A^2)*A^f) := by
    simpa only [C, finiteWindowRetainedCutFactor, pow_zero, mul_one, Nat.sub_zero] using
      planeUnary_reserve hf a A Γ hA ha hΓ hReserve hGram
  have hPrice (K : NativePositionProperUnarySubset β) :
      finiteWindowRetainedCutPrice (m := m) K.val (fun _ => dirs) a B Γ R 1 (fun _ => M) =
        Q * M * J * C K := by
    simp [finiteWindowRetainedCutPrice, Q, J, C, Fin.sum_univ_one, Fin.prod_univ_one]
  simp_rw [hPrice, ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl hC).trans_eq ?_
  let U := ENNReal.ofReal (A^f * (Real.sqrt R)^f * R^(ordinaryJetOrder dirs+m) / R^2)
  have hU : Q * J * ENNReal.ofReal (A^f) = U := by
    unfold Q J U
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [pow_add]
    ring
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 16*Γ/A^2)]
  change Q * M * J * (ENNReal.ofReal (16*Γ/A^2) * ENNReal.ofReal (A^f)) =
    ENNReal.ofReal (16*Γ/A^2) * (U * M)
  rw [← hU]
  ac_rfl

/-- The common connected prices are summable jointly over arity, ordered
allocations, incoming words and retained cuts. The bound is quadratic
in the priced incoming activity for each fixed ordered colour list. -/
theorem finiteWindowGroupedRetainedPrice_series_le :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ {m : ℕ}, m ≤ 2 → ∀ (j : ℕ) (a A B Γ δ : ℝ)
      (ha : 0 ≤ a) (hB : 0 ≤ B) (hΓ : 1 ≤ Γ) (hδ : 0 ≤ δ)
      (hRes : a + 4*Real.sqrt Γ ≤ A) (M : PlaneInputIndex → ℝ≥0∞) (col : Fin m → Fin 3),
      let t := ENNReal.ofReal (2*(B/Γ))
      let e (p : PlaneInputIndex) := 2 * envelopeActivity A δ j M p
      let E := ∑' p, e p
      t * E ≤ (2 : ℝ≥0∞)⁻¹ →
      (ENNReal.ofReal δ)^m *
        (∑' n : ℕ, ∑' alloc : Fin m → Fin (n+2),
          ∑' p : Fin (n+2) → SelectedScalarInputWord,
            ∑' S : FiniteWindowPositiveCut p,
              finiteWindowGroupedRetainedPrice j a B Γ M col alloc p S) ≤ C * t * E^2 := by
  let value (n : ℕ) : ℝ := ((n : ℝ)+2)^2 * (1/2)^n
  have hShift := (summable_nat_add_iff 2).mpr
    (summable_pow_mul_geometric_of_norm_lt_one 2 (r := (1/2 : ℝ)) (by norm_num))
  have hValue : Summable value := by
    refine (hShift.mul_right 4).congr fun n => ?_
    dsimp [value, Function.comp_def]
    push_cast
    rw [show n+2 = (n+1)+1 by omega, pow_succ (1/2 : ℝ), pow_succ (1/2 : ℝ)]
    ring
  let C := 32 * ∑' n, ENNReal.ofReal (value n)
  refine ⟨C, ENNReal.mul_lt_top (by norm_num) hValue.tsum_ofReal_lt_top, ?_⟩
  intro m hm j a A B Γ δ ha hB hΓ hδ hRes M col t e E hSmall
  have hTuple (n : ℕ) (alloc : Fin m → Fin (n+2)) :
      (∑' p : Fin (n+2) → SelectedScalarInputWord,
        (ENNReal.ofReal δ)^m * ∑' S : FiniteWindowPositiveCut p,
          finiteWindowGroupedRetainedPrice j a B Γ M col alloc p S) ≤ 32 * (t^(n+1) * E^(n+2)) := by
    let I (p : Fin (n+2) → SelectedScalarInputWord) (k : Fin (n+2)) :=
      finiteWindowAllocatedInputIndex col alloc k (p k)
    have hI : Function.Injective I := fun p p' h => funext fun k =>
      finiteWindowAllocatedInputIndex_injective col alloc k (congrFun h k)
    let V (p : Fin (n+2) → PlaneInputIndex) := 32 * (t^(n+1) * ∏ k, e (p k))
    refine ((ENNReal.tsum_le_tsum fun p =>
      finiteWindowGroupedRetainedPrice_tsum_le_of_wordPrice hm j a A B Γ δ ha hB hΓ hδ hRes M col alloc p).trans
      (ENNReal.tsum_comp_le_tsum_of_injective hI V)).trans_eq ?_
    unfold V
    simp_rw [← mul_assoc, ENNReal.tsum_mul_left]
    rw [tsum_inputProduct_eq_prod_tsum (fun _ : Fin (n+2) => e)]
    simp [E, mul_assoc]
  have hAlloc (n : ℕ) :
      (∑' _ : Fin m → Fin (n+2), 32 * (t^(n+1) * E^(n+2))) ≤
        (32 * t * E^2) * ENNReal.ofReal (value n) := by
    have hCard : (Fintype.card (Fin m → Fin (n+2)) : ℝ≥0∞) ≤ ((n : ℝ≥0∞)+2)^2 := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_add]
      exact pow_le_pow_right₀ ((by norm_num : (1 : ℝ≥0∞) ≤ 2).trans (le_add_left le_rfl)) hm
    have hStep : t^(n+1)*E^(n+2) ≤ (t*E^2)*((2 : ℝ≥0∞)⁻¹)^n := by
      rw [show t^(n+1)*E^(n+2) = (t*E^2)*(t*E)^n by
        rw [pow_succ t, pow_add E, mul_pow]
        ac_rfl]
      exact mul_le_mul' le_rfl (pow_le_pow_left' hSmall _)
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine (mul_le_mul' hCard (mul_le_mul' le_rfl hStep)).trans_eq ?_
    dsimp [value]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by norm_num : 0 ≤ (1/2:ℝ)),
      ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_natCast,
      ENNReal.ofReal_ofNat, ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2),
      ENNReal.ofReal_one, one_div]
    simp only [ENNReal.ofReal_ofNat]
    ac_rfl
  calc
    _ = ∑' (n : ℕ) (alloc : Fin m → Fin (n+2)) (p : Fin (n+2) → SelectedScalarInputWord),
        (ENNReal.ofReal δ)^m * ∑' S : FiniteWindowPositiveCut p,
          finiteWindowGroupedRetainedPrice j a B Γ M col alloc p S := by
      simp only [ENNReal.tsum_mul_left]
    _ ≤ ∑' n, (32 * t * E^2) * ENNReal.ofReal (value n) :=
      (ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum (hTuple n)).trans
        (ENNReal.tsum_le_tsum hAlloc)
    _ = _ := by rw [ENNReal.tsum_mul_left]; dsimp only [C]; ac_rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
