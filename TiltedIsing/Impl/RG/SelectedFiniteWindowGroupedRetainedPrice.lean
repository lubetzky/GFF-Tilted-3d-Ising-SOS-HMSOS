-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowRetainedCutPrice
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedCutPrice
import all TiltedIsing.Impl.RG.SelectedFiniteWindowCommonPretrimPrice
import TiltedIsing.Impl.Reference.PositionUndividedRowBudget

/-! # A common price on the actual grouped retained-cut index -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The individual grouped cut price retains the full incoming words,
their ordered source allocation and the balanced retained subset. -/
@[expose] noncomputable def finiteWindowGroupedRetainedPrice {r m : ℕ}
    (j : ℕ) (a B Γ : ℝ) (M : PlaneInputIndex → ℝ≥0∞)
    (col : Fin m → Fin 3) (alloc : Fin m → Fin (r+1))
    (p : Fin (r+1) → SelectedScalarInputWord) (S : FiniteWindowPositiveCut p) : ℝ≥0∞ :=
  finiteWindowRetainedCutPrice (m := m) (finiteWindowGroupedCut p S)
    (fun i => selectedPlaneDirections ∘ (p i).2) a B Γ ((2 : ℝ)^j)⁻¹
    ((r+1 : ℂ)⁻¹) (fun i => M (finiteWindowAllocatedInputIndex col alloc i (p i)))

/-- The common price bounds each actual grouped cut. Its constants and
input bounds can be shared across finite cutoffs and physical periods.
The same bound at an arbitrary guarded ratio applies to the auxiliary
cut measure before taking the auxiliary-period limit. -/
theorem finiteWindowGroupedCut_mass_le_of_retainedPrice
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (κ a : ℝ) (j : ℕ)
      (L : ℝ) (hL : 0 < L),
      let D := packet7C3SelectedChart P i
      let T := packet7InitialRadius D / 2 * L
      let R := ((2 : ℝ)^j)⁻¹
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
      0 ≤ κ → κ ≤ κ₀ → ‖z‖ ≤ 1/2 → 1 ≤ R*L → 0 ≤ a →
      ∀ {r m : ℕ} (U : SelectedPlaneWords) (M : PlaneInputIndex → ℝ≥0∞)
        (col : Fin m → Fin 3) (alloc : Fin m → Fin (r+1))
        (p : Fin (r+1) → SelectedScalarInputWord) (S : FiniteWindowPositiveCut p),
        (∀ k, M (finiteWindowAllocatedInputIndex col alloc k (p k)) < ⊤) →
        (∀ k, let q := finiteWindowAllocatedInputIndex col alloc k (p k)
          torusReceivingWordMass T κ j U q ≤ M q) →
        let K := finiteWindowGroupedCut p S
        let keep := finiteWindowAllocationSlots alloc
        let dirs (k : Fin (r+1)) := selectedPlaneDirections ∘ (p k).2
        let ν := K.coefficient (selectedTorusGeometryAtRatio D z j L) 0 dirs keep
          (fun k => U (p k).1.val (finiteWindowAllocationDegree alloc k) (p k).2
            (fun l => col (keep.symm ⟨k,l⟩))) (fun _ => 1) ((r+1 : ℂ)⁻¹)
        IsFiniteMeasure ν.variation ∧ nativeJetMass T κ a R R (K.directions dirs) ν ≤
          finiteWindowGroupedRetainedPrice j a B Γ M col alloc p S := by
  obtain ⟨B,Γ,κ₀,hB,hΓ,hκ₀,H⟩ := selectedFiniteWindowRetainedCut_mass_le_of_variationPrice P
  refine ⟨B,Γ,κ₀,hB,hΓ,hκ₀,?_⟩
  intro i z κ a j L hL D T R hκ hcap hz hs ha r m U M col alloc p S hM hU K keep dirs ν
  exact H i z κ j L hL hκ hcap hz hs K 0 dirs
    (fun k l => selectedPlaneDirections_length_le_two ((p k).2 l)) keep
    (fun k => U (p k).1.val (finiteWindowAllocationDegree alloc k) (p k).2
      (fun l => col (keep.symm ⟨k,l⟩))) _ a ha
    (fun k => M (finiteWindowAllocatedInputIndex col alloc k (p k)))
    (fun k => (p k).1.property.2) hM hU

/-- At fixed ordered allocation, the prices on the actual retained
subsets sum to the same connected tuple budget as the raw masses. -/
theorem finiteWindowGroupedRetainedPrice_tsum_le_of_wordPrice
    {n m : ℕ} (hm : m ≤ 2) (j : ℕ) (a A B Γ δ : ℝ)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hΓ : 1 ≤ Γ) (hδ : 0 ≤ δ) (hRes : a + 4*Real.sqrt Γ ≤ A)
    (M : PlaneInputIndex → ℝ≥0∞)
    (col : Fin m → Fin 3) (alloc : Fin m → Fin (n+2))
    (p : Fin (n+2) → SelectedScalarInputWord) :
    (ENNReal.ofReal δ)^m *
      (∑' S : FiniteWindowPositiveCut p, finiteWindowGroupedRetainedPrice j a B Γ M col alloc p S) ≤
      32 * (ENNReal.ofReal (2*(B/Γ))^(n+1) *
        ∏ k, 2 * envelopeActivity A δ j M (finiteWindowAllocatedInputIndex col alloc k (p k))) := by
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
  have hInput (k : Fin (n+2)) : d^(src k) * J k ≤ 2 * envelopeActivity A δ j M (E k) := by
    have hMk : src k ≤ m := by
      simpa only [src, finiteWindowAllocationDegree, Fintype.card_fin] using
        (Fintype.card_le_of_injective Subtype.val Subtype.val_injective :
          Fintype.card {l : Fin m // alloc l = k} ≤ Fintype.card (Fin m))
    have hGood : Even (f k) ∧ 0 < f k ∧ src k ≤ 2 :=
      ⟨(p k).1.property.1,(p k).1.property.2,hMk.trans hm⟩
    have hFact : ENNReal.ofReal ((src k).factorial : ℝ) ≤ 2 := by
      rw [← ENNReal.ofReal_ofNat]
      apply ENNReal.ofReal_le_ofReal
      have hbound := hGood.2.2
      generalize src k = u at *
      interval_cases u <;> norm_num [Nat.factorial]
    let c := A^(f k) * (Real.sqrt R)^(f k) * R^(ordinaryJetOrder (dirs k)+src k) / R^2
    have hEq : ENNReal.ofReal ((src k).factorial : ℝ) *
        ENNReal.ofReal (c * δ^(src k) / (src k).factorial) =
        ENNReal.ofReal (δ^(src k)) * ENNReal.ofReal c := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    have hActivity : envelopeActivity A δ j M (E k) =
        ENNReal.ofReal (c * δ^(src k) / (src k).factorial) * M (E k) := by
      simp only [envelopeActivity, E, finiteWindowAllocatedInputIndex, ite_eq_left hGood,
        c, f, dirs, src, R, ordinaryJetOrder, Function.comp_apply, mul_pow] <;> rfl
    rw [hActivity, show J k = ENNReal.ofReal c * M (E k) by rfl, ← mul_assoc,
      ← ENNReal.ofReal_pow hδ, ← hEq, mul_assoc]
    exact mul_le_mul' hFact le_rfl
  change d^m * (32 * ‖factor‖ₑ * ENNReal.ofReal (2*(B/Γ))^(n+1) * ∏ k, J k) ≤ _
  calc
    _ = (32 * ‖factor‖ₑ * ENNReal.ofReal (2*(B/Γ))^(n+1)) * ∏ k, d^(src k) * J k := by
      rw [Finset.prod_mul_distrib (f := fun k => d^(src k)) (g := J),
        Finset.prod_pow_eq_pow_sum, ← hSrc]
      ac_rfl
    _ ≤ (32 * 1 * ENNReal.ofReal (2*(B/Γ))^(n+1)) * ∏ k, 2 * envelopeActivity A δ j M (E k) :=
      mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hFactor) le_rfl)
        (Finset.prod_le_prod fun k _ => hInput k)
    _ = _ := by simp only [E, mul_one, mul_assoc]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
