-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedRootTupleMass
import TiltedIsing.Impl.RG.FiniteWindowStagedSelectedTupleLists
import Mathlib.Tactic

/-! # Ordinary-order prices of the scalar root in word presentations -/

public section

open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

private theorem stagedCumulantTest_finCongr_scalar
    (w : Window) (cov : Fin (irDim (packet7InitialRadius w.D) w.L) → ℂ)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)))
    {m n : ℕ} (h : m = n) (Z : Fin m → PreparedCoords w) :
    stagedCumulantTestWithCovariance w cov u n (Z ∘ (finCongr h).symm) =
      stagedCumulantTestWithCovariance w cov u m Z := by
  subst n
  rfl

/-- For each connected order with at least two vertices, a root with at
least one direction has the binomial price on its ordinary slots. -/
theorem stagedRootOrder_scalar_le_of_presentations_atPrescribedRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (ζ : ℂ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ),
      let w : Window := ⟨packet7C3SelectedChart P i, L, hL, N⟩
      ‖ζ‖ ≤ 1 / 2 → 1 ≤ stagedScale j * L →
      ∀ H κ : ℝ, 16 * Real.sqrt (max 1 (384 / Real.pi ^ 2)) ≤ H → 0 ≤ κ →
      ∀ k p : ℕ, 0 < k → 2 ≤ k+p → ∀ lY lX : List (StagedTerm w),
        let z := Fin.append (fun _ : Fin k => stagedListValue lY)
          (fun _ : Fin p => stagedOrdinaryListValue lX)
        ‖(((k+p).factorial : ℂ) * (p.factorial : ℂ)⁻¹) *
          stagedCumulantTestWithCovariance w (stagedShellCov w j ζ) ∅ (k+p) z‖ₑ ≤
          ENNReal.ofReal ((k.factorial : ℝ) * ((p+k).choose k : ℝ) * A^p) *
            ((stagedListMass H j lY)^k *
              ((lX.map fun t => ‖t.coeff‖ₑ * stagedOrdinaryMass w H κ j t.dirs t.kernel).sum)^p) := by
  classical
  obtain ⟨B, hB, hPrice⟩ := stagedSelectedTuple_scalar_le_of_prescribedRatio P
  let A : ℝ := max 1 B
  refine ⟨A, le_max_left _ _, ?_⟩
  intro i ζ j L hL N w hz hs H κ hH hκ k p hk hkp lY lX z
  let r := k+p-1
  have hr : k+p = r+1 := by dsimp only [r]; omega
  have hr₀ : 0 < r := by dsimp only [r]; omega
  let e : Fin (k+p) ≃ Fin (r+1) := finCongr hr
  let root := e (Fin.castAdd p (⟨0, by omega⟩ : Fin k))
  have hNe (a : Fin p) (d : Fin k) : e (Fin.natAdd k a) ≠ e (Fin.castAdd p d) := by
    intro h
    have hval := congrArg Fin.val (e.injective h)
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
    omega
  let o : Fin p ↪ {u : Fin (r+1) // u ≠ root} :=
    ⟨fun a => ⟨e (Fin.natAdd k a), hNe a _⟩,
      fun a d h => (Fin.natAddEmb k).injective (e.injective (congrArg Subtype.val h))⟩
  let o' := o.trans (Function.Embedding.subtype _)
  let ord (l : Fin (r+1)) := @decide (l ∈ Set.range o') (Classical.propDecidable _)
  have hY (a : Fin k) : ord (e (Fin.castAdd p a)) = false := by
    simp only [ord, decide_eq_false_iff_not]
    rintro ⟨d, hd⟩
    exact hNe d a hd
  have hX (a : Fin p) : ord (e (Fin.natAdd k a)) = true := by
    simp only [ord, decide_eq_true_eq]
    exact ⟨a, rfl⟩
  let cX (t : StagedTerm w) := ‖t.coeff‖ₑ * stagedOrdinaryMass w H κ j t.dirs t.kernel
  let cost (l : Fin (r+1)) (t : StagedTerm w) :=
    if ord l then cX t else t.mass H j
  let l (a : Fin (r+1)) := if ord a then lX else lY
  let multiplier := ((k+p).factorial : ℂ) * (p.factorial : ℂ)⁻¹
  let C := ENNReal.ofReal ((‖multiplier‖ / (r+1).factorial) * (r-1).factorial * B^p)
  let T (i : Fin (r+1)) := Fin (l i).length
  let v (i : Fin (r+1)) (a : T i) :=
    if ord i then ((l i)[a]).ordinaryValue else ((l i)[a]).value
  have hValues (i : Fin (r+1)) :
      (if ord i then stagedOrdinaryListValue (l i) else stagedListValue (l i)) =
        ∑ a : T i, v i a := by
    cases hi : ord i
    · simpa only [hi, Bool.false_eq_true, ite_false, v, T, stagedListValue] using
        list_map_sum_eq_fin (l i) StagedTerm.value
    · simpa only [hi, ite_true, v, T, stagedOrdinaryListValue] using
        list_map_sum_eq_fin (l i) StagedTerm.ordinaryValue
  have hTuple :
      ‖multiplier * stagedCumulantTestWithCovariance w (stagedShellCov w j ζ) ∅ (r+1)
        (fun i => if ord i then stagedOrdinaryListValue (l i) else stagedListValue (l i))‖ₑ ≤
        C * ∏ i, ((l i).map (cost i)).sum := by
    simp_rw [hValues, MultilinearMap.map_sum, Finset.mul_sum]
    calc
      _ ≤ ∑ a : ∀ i, T i, ‖multiplier * stagedCumulantTestWithCovariance w (stagedShellCov w j ζ) ∅ (r+1) (fun i => v i (a i))‖ₑ :=
        enorm_sum_le _ _
      _ ≤ ∑ a : ∀ i, T i, C * ∏ i, cost i ((l i)[a i]) :=
        Finset.sum_le_sum fun a _ =>
          hPrice i ζ j L hL N hz hs H κ hH hκ hr₀ (fun i => (l i)[a i]) root o multiplier
      _ = _ := by
        rw [← Finset.mul_sum]
        apply congrArg (C * ·)
        refine (Fintype.prod_sum (fun i (a : T i) => cost i ((l i)[a]))).symm.trans ?_
        exact Finset.prod_congr rfl fun i _ => (list_map_sum_eq_fin (l i) (cost i)).symm
  have hInput :
      (fun a => if ord a then stagedOrdinaryListValue (l a) else stagedListValue (l a)) =
        z ∘ e.symm := by
    funext a
    obtain ⟨d, rfl⟩ := e.surjective a
    refine Fin.addCases (fun b => ?_) (fun b => ?_) d
    · simp only [l, hY, Bool.false_eq_true, ite_false, Function.comp_apply,
        Equiv.symm_apply_apply, z, Fin.append_left]
    · simp only [l, hX, ite_true, Function.comp_apply, Equiv.symm_apply_apply, z, Fin.append_right]
  have hProd : (∏ a, ((l a).map (cost a)).sum) =
      (stagedListMass H j lY)^k * ((lX.map cX).sum)^p := by
    rw [← e.prod_comp (fun a => ((l a).map (cost a)).sum), Fin.prod_univ_add]
    simp only [l, cost, hY, hX, Bool.false_eq_true, ite_false, ite_true, stagedListMass,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hInput, stagedCumulantTest_finCongr_scalar w (stagedShellCov w j ζ) ∅ hr z, hProd] at hTuple
  refine hTuple.trans (mul_le_mul' ?_ le_rfl)
  have hNorm : ‖multiplier‖ / (r+1).factorial = (p.factorial : ℝ)⁻¹ := by
    dsimp only [multiplier]
    rw [← hr, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_natCast]
    field_simp
  have hCount : ((r-1).factorial : ℝ) / p.factorial ≤ (k.factorial : ℝ) * ((p+k).choose k : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h : (r-1).factorial ≤ k.factorial * (p+k).choose k * p.factorial := by
      rw [Nat.mul_comm k.factorial, Nat.mul_right_comm, Nat.add_choose_mul_factorial_mul_factorial]
      exact Nat.factorial_le (by omega)
    exact_mod_cast h
  apply ENNReal.ofReal_le_ofReal
  rw [hNorm, ← div_eq_inv_mul]
  exact mul_le_mul hCount (pow_le_pow_left₀ hB.le (le_max_right _ _) _)
    (pow_nonneg hB.le _) (by positivity)

/-- For each connected order with at least two vertices, a root with at
least one direction has the binomial price on its ordinary slots. -/
theorem stagedRootOrder_scalar_le_of_presentations
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ),
      let w : Window := ⟨packet7C3SelectedChart P i, L, hL, N⟩
      ‖zAt w g j‖ ≤ 1 / 2 → 1 ≤ stagedScale j * L →
      ∀ H κ : ℝ, 16 * Real.sqrt (max 1 (384 / Real.pi ^ 2)) ≤ H → 0 ≤ κ →
      ∀ k p : ℕ, 0 < k → 2 ≤ k+p → ∀ lY lX : List (StagedTerm w),
        let z := Fin.append (fun _ : Fin k => stagedListValue lY)
          (fun _ : Fin p => stagedOrdinaryListValue lX)
        ‖(((k+p).factorial : ℂ) * (p.factorial : ℂ)⁻¹) *
          stagedCumulantTest w g j ∅ (k+p) z‖ₑ ≤
          ENNReal.ofReal ((k.factorial : ℝ) * ((p+k).choose k : ℝ) * A^p) *
            ((stagedListMass H j lY)^k *
              ((lX.map fun t => ‖t.coeff‖ₑ * stagedOrdinaryMass w H κ j t.dirs t.kernel).sum)^p) := by
  obtain ⟨A, hA, hPrice⟩ := stagedRootOrder_scalar_le_of_presentations_atPrescribedRatio P
  refine ⟨A, hA, ?_⟩
  intro i g j L hL N w
  exact hPrice i (zAt w g j) j L hL N

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
