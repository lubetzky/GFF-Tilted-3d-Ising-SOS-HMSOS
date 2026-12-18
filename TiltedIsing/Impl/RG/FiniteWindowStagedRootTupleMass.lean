-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedRootPlacedMass
public import TiltedIsing.Impl.RG.FiniteWindowStagedRootTuplePair
import TiltedIsing.Impl.RG.FiniteWindowStagedRootEngineering
import TiltedIsing.Impl.RG.FiniteWindowStagedBaseCost

/-! # Regular scalar price of a mixed tuple of words -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1
open TiltedIsing.Impl.Grassmann

/-- A connected regular-root tuple uses the ordinary staged norm on the
translated slots and the plain staged norm on the direction slots. -/
theorem stagedSelectedTuple_scalar_le_of_prescribedRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ),
      let w : Window := ⟨packet7C3SelectedChart P i, L, hL, N⟩
      ‖z‖ ≤ 1 / 2 → 1 ≤ stagedScale j * L →
      ∀ H κ : ℝ, 16 * Real.sqrt (max 1 (384 / Real.pi ^ 2)) ≤ H → 0 ≤ κ →
      ∀ {r p : ℕ}, 0 < r → ∀ (tt : Fin (r+1) → StagedTerm w)
        (root : Fin (r+1)) (o : Fin p ↪ {v : Fin (r+1) // v ≠ root}) (c : ℂ),
      let o' := o.trans (Function.Embedding.subtype _)
      let ord (k : Fin (r+1)) := @decide (k ∈ Set.range o') (Classical.propDecidable _)
      ‖c * stagedCumulantTestWithCovariance w (stagedShellCov w j z) ∅ (r+1)
        (fun k => if ord k then (tt k).ordinaryValue else (tt k).value)‖ₑ ≤
        ENNReal.ofReal ((‖c‖ / (r+1).factorial) * (r-1).factorial * B^p) *
          ∏ k, if ord k then ‖(tt k).coeff‖ₑ * stagedOrdinaryMass w H κ j (tt k).dirs (tt k).kernel
            else (tt k).mass H j := by
  classical
  obtain ⟨B, hB, hPrice⟩ := stagedFullCumulant_lintegral_le_of_prescribedRatio P
  refine ⟨B, hB, ?_⟩
  intro i z j L hL N w hz hs H κ hH hκ r p hr tt root o c o' ord
  let R := stagedScale j
  let f (k : Fin (r+1)) := (tt k).f
  let d (k : Fin (r+1)) := ordinaryJetOrder (tt k).dirs
  let G : ℝ := 384 / Real.pi ^ 2
  let Γ : ℝ := max 1 G
  let K := (Nat.card (JetKernelOneStepAssignedWickTrees f) : ℝ≥0∞) *
    ENNReal.ofReal ((B/R)^p * (G*R)^((∑ k, f k)/2-p) * (2*R)^(∑ k, d k))
  have hR := stagedScale_pos j
  have hH₀ : 0 ≤ H := (by positivity : 0 ≤ 16 * Real.sqrt Γ).trans hH
  have hp : p ≤ r := by
    have h := Fintype.card_le_of_injective o o.injective
    have hc : Fintype.card {v : Fin (r+1) // v ≠ root} = r := by
      rw [Fintype.card_subtype_compl (fun v => v = root), Fintype.card_subtype_eq, Fintype.card_fin]
      omega
    simpa only [hc, Fintype.card_fin] using h
  have hd (k : Fin (r+1)) : d k ≤ 2 * f k := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun l _ => (tt k).dirs_len l)
    simpa [d, f, ordinaryJetOrder, Nat.mul_comm] using h
  have hK := stagedFullCumulant_engineering_le hr hp f d (fun _ => StagedTerm.two_le _)
    (fun _ => StagedTerm.even_f _) hd hB.le (by dsimp [G]; positivity)
    (le_max_left (1 : ℝ) G) (le_max_right (1 : ℝ) G) hR hH
  have hC (y : ∀ k, Pos (tt k).f 0) := hPrice i z j L hL N hz hs tt root o y
  refine (stagedSelectedVertices_scalar_le_of_HaarMass_withCovariance w (stagedShellCov w j z) tt o' c K hC).trans ?_
  let weight (k : Fin (r+1)) := (H * Real.sqrt R)^f k * R^d k
  let charge (k : Fin (r+1)) : ℝ := if k ∈ Set.range o' then (R^2)⁻¹ else 1
  let m (k : Fin (r+1)) := ‖(tt k).coeff‖ₑ *
    (ENNReal.ofReal (weight k) * ENNReal.ofReal (charge k) * (tt k).kernel.variation Set.univ)
  let a : ℝ := ‖c‖ / (r+1).factorial
  let b : ℝ := (r-1).factorial * B^p
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hNorm : ‖c * ((r+1).factorial : ℂ)⁻¹‖ₑ = ENNReal.ofReal a := by
    rw [← ofReal_norm, norm_mul, norm_inv, Complex.norm_natCast]
    exact congrArg ENNReal.ofReal (div_eq_mul_inv _ _).symm
  have hCount : (Finset.univ.filter (fun k : Fin (r+1) => k ∈ Set.range o')).card = p := by
    rw [← Fintype.card_coe]
    let e : (↑(Finset.univ.filter (fun k : Fin (r+1) => k ∈ Set.range o')) : Type) ≃ Set.range o' :=
      Equiv.subtypeEquivRight (fun k => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    rw [Fintype.card_congr e, Fintype.card_range, Fintype.card_fin]
  have hCharge : (∏ k, charge k) = ((R^2)⁻¹)^p := by
    simp only [charge, Finset.prod_ite, Finset.prod_const, one_pow, mul_one, hCount]
  have hWeight : (∏ k, weight k) = (H * Real.sqrt R)^(∑ k, f k) * R^(∑ k, d k) := by
    simp only [weight, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hPack :
      (∏ k, ENNReal.ofReal (weight k)) * (∏ k, ENNReal.ofReal (charge k)) =
        ENNReal.ofReal ((H * Real.sqrt R)^(∑ k, f k) * R^(∑ k, d k) / R^(2*p)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => by unfold weight; positivity),
      ← ENNReal.ofReal_prod_of_nonneg (fun k _ => by unfold charge; split <;> positivity),
      ← ENNReal.ofReal_mul (Finset.prod_nonneg (fun k _ => by unfold weight; positivity)),
      hWeight, hCharge, inv_pow, ← pow_mul, div_eq_mul_inv]
  have hEach (k) : m k ≤ if ord k then ‖(tt k).coeff‖ₑ * stagedOrdinaryMass w H κ j
      (tt k).dirs (tt k).kernel else (tt k).mass H j := by
    by_cases hk : k ∈ Set.range o'
    · simp only [m, charge, ord, hk, decide_true, ite_true]
      exact mul_le_mul' le_rfl (stagedOrdinaryMass_ge w H hκ j (lt_of_lt_of_le (by decide : 0 < 2) (tt k).two_le) _ _)
    · simp only [m, charge, ord, hk, decide_false, Bool.false_eq_true, ite_false, ENNReal.ofReal_one,
        mul_one, StagedTerm.mass, weight, R, f, d, le_refl]
  rw [hNorm]
  refine (mul_le_mul' le_rfl (mul_le_mul' hK le_rfl)).trans ?_
  have hReassoc : b * (H * Real.sqrt R)^(∑ k, f k) * R^(∑ k, d k) / R^(2*p) =
      b * ((H * Real.sqrt R)^(∑ k, f k) * R^(∑ k, d k) / R^(2*p)) := by ring
  change ENNReal.ofReal a * (ENNReal.ofReal (b * (H * Real.sqrt R)^(∑ k, f k) *
    R^(∑ k, d k) / R^(2*p)) * (∏ k, ‖(tt k).coeff‖ₑ * (tt k).kernel.variation Set.univ)) ≤ _
  rw [hReassoc, ENNReal.ofReal_mul hb, ← hPack]
  calc
    _ = ENNReal.ofReal (a*b) * ∏ k, m k := by
      rw [ENNReal.ofReal_mul ha]
      simp only [m, Finset.prod_mul_distrib]
      ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl (Finset.prod_le_prod' (fun k _ => hEach k))
    _ ≤ _ := by unfold a b; rw [mul_assoc]

/-- A connected regular-root tuple uses the ordinary staged norm on the
translated slots and the plain staged norm on the direction slots. -/
theorem stagedSelectedTuple_scalar_le_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ),
      let w : Window := ⟨packet7C3SelectedChart P i, L, hL, N⟩
      ‖zAt w g j‖ ≤ 1 / 2 → 1 ≤ stagedScale j * L →
      ∀ H κ : ℝ, 16 * Real.sqrt (max 1 (384 / Real.pi ^ 2)) ≤ H → 0 ≤ κ →
      ∀ {r p : ℕ}, 0 < r → ∀ (tt : Fin (r+1) → StagedTerm w)
        (root : Fin (r+1)) (o : Fin p ↪ {v : Fin (r+1) // v ≠ root}) (c : ℂ),
      let o' := o.trans (Function.Embedding.subtype _)
      let ord (k : Fin (r+1)) := @decide (k ∈ Set.range o') (Classical.propDecidable _)
      ‖c * stagedCumulantTest w g j ∅ (r+1)
        (fun k => if ord k then (tt k).ordinaryValue else (tt k).value)‖ₑ ≤
        ENNReal.ofReal ((‖c‖ / (r+1).factorial) * (r-1).factorial * B^p) *
          ∏ k, if ord k then ‖(tt k).coeff‖ₑ * stagedOrdinaryMass w H κ j (tt k).dirs (tt k).kernel
            else (tt k).mass H j := by
  obtain ⟨B, hB, hPrice⟩ := stagedSelectedTuple_scalar_le_of_prescribedRatio P
  refine ⟨B, hB, ?_⟩
  intro i g j L hL N w
  exact hPrice i (zAt w g j) j L hL N

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
