-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedSelectedCoefficientRead
public import TiltedIsing.Impl.RG.FiniteWindowStagedMixedReadCost
public import TiltedIsing.Impl.RG.FiniteWindowStagedMixedTupleMass
import TiltedIsing.Impl.RG.FiniteWindowStagedBaseCost
import Mathlib.Tactic

/-! # Outgoing mass of one tuple of ordinary and direction words -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1

/-- The ordinary slots pay the integrated line price and the other slots
pay the plain staged mass. The connected order factorial is kept explicit. -/
theorem stagedSelectedTuple_outgoing_le_atPrescribedRatios
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ Γ ≤ 16 * (768 / Real.pi ^ 2) ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (ζ ζNext : ℂ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ),
        let w : Window := ⟨packet7C3SelectedChart P i, L, hL, N⟩
        ‖ζ‖ ≤ 1 / 2 → 1 ≤ stagedScale j * L →
        ‖ζNext‖ ≤ 1 / 201 →
        ∀ H κ : ℝ, 20 * Real.sqrt stagedWordConst ≤ H → 0 ≤ κ →
        ∀ {r p : ℕ}, 0 < r → ∀ (tt : Fin (r+1) → StagedTerm w)
          (root : Fin (r+1)) (o : Fin p ↪ {v : Fin (r+1) // v ≠ root})
          (multiplier : ℂ),
          let o' := o.trans (Function.Embedding.subtype _)
          let ord (k : Fin (r+1)) := @decide (k ∈ Set.range o') (Classical.propDecidable _)
          let v (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :=
            multiplier * stagedCumulantTestWithCovariance w (stagedShellCov w j ζ) u (r+1)
              (fun k => if ord k then (tt k).ordinaryValue else (tt k).value)
          stagedNuExt w H (j+1) (stagedLowModeProjection w (stagedFieldDivision w (1 + ζNext)⁻¹ v)) ≤
            ENNReal.ofReal
              ((‖multiplier‖ / (r+1).factorial) *
                ((r-1).factorial / 4^(r+1) * ((16*B)/Γ)^r) *
                (((384 / Real.pi^2) / B)^(r-p))) *
              ∏ k, if ord k then ‖(tt k).coeff‖ₑ * stagedOrdinaryMass w H κ j (tt k).dirs (tt k).kernel
                else (tt k).mass H j := by
  classical
  obtain ⟨B, Γ, hB, hΓ, hΓmax, hPrice⟩ := stagedMixedRetainedTuple_weightedMass_le_atPrescribedRatio P
  refine ⟨B, Γ, hB, hΓ, hΓmax, ?_⟩
  intro i ζ ζNext j L hL N w hz hs hZ H κ hH hκ r p hr tt root o multiplier o' ord v
  have hH₀ : 0 ≤ H := (by positivity : 0 ≤ 20 * Real.sqrt stagedWordConst).trans hH
  let R := stagedScale j
  have hR : 0 < R := stagedScale_pos j
  let f (k : Fin (r+1)) := (tt k).f
  let d (k : Fin (r+1)) := ordinaryJetOrder (tt k).dirs
  let weight (k : Fin (r+1)) := (H * Real.sqrt R) ^ f k * R ^ d k
  let charge (k : Fin (r+1)) : ℝ := if k ∈ Set.range o' then (R ^ 2)⁻¹ else 1
  let scaledMass (k : Fin (r+1)) : ℝ≥0∞ :=
    ‖(tt k).coeff‖ₑ * (ENNReal.ofReal (weight k) * ENNReal.ofReal (charge k) *
      (tt k).kernel.variation Set.univ)
  let factor := multiplier * ((r+1).factorial : ℂ)⁻¹ * ∏ k, (tt k).coeff
  refine (stagedMixedRetainedCoefficient_outgoing_le_atPrescribedRatios_of_read w ζ ζNext j H hZ tt o' factor v
    (fun u hu => stagedCumulantTestWithCovariance_selectedVertices_eq_retainedCoefficients_atPrescribedRatio
      w ζ j tt o' multiplier u hu.1)).trans ?_
  refine (hPrice i ζ j L hL N hz hs _ H (by positivity) (stagedReserve_le hΓmax hH)
    hr tt root o factor).trans ?_
  have hCount : (Finset.univ.filter (fun k : Fin (r+1) => k ∈ Set.range o')).card = p := by
    rw [← Fintype.card_coe]
    let e : (↑(Finset.univ.filter (fun k : Fin (r+1) => k ∈ Set.range o')) : Type) ≃ Set.range o' :=
      Equiv.subtypeEquivRight (fun k => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    rw [Fintype.card_congr e, Fintype.card_range, Fintype.card_fin]
  have hCharge : (∏ k, charge k) = ((R ^ 2)⁻¹) ^ p := by
    simp only [charge, Finset.prod_ite, Finset.prod_const, one_pow, mul_one, hCount]
  have hWeight : (∏ k, weight k) =
      H ^ (∑ k, f k) * (Real.sqrt R) ^ (∑ k, f k) * R ^ (∑ k, d k) := by
    simp only [weight, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_pow]
  have hWeightedProduct : (∏ k, ENNReal.ofReal (weight k)) * (∏ k, ENNReal.ofReal (charge k)) =
      ENNReal.ofReal
        ((Real.sqrt R) ^ (∑ k, f k) * R ^ (∑ k, d k) / R ^ (2*p) * H ^ (∑ k, f k)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => by unfold weight; positivity),
      ← ENNReal.ofReal_prod_of_nonneg (fun k _ => by unfold charge; split <;> positivity),
      ← ENNReal.ofReal_mul (by positivity), hWeight, hCharge, inv_pow, ← pow_mul]
    congr 1
    ring
  have hMass (k : Fin (r+1)) :
      scaledMass k ≤ if ord k then
        ‖(tt k).coeff‖ₑ * stagedOrdinaryMass w H κ j (tt k).dirs (tt k).kernel
      else (tt k).mass H j := by
    by_cases hk : k ∈ Set.range o'
    · simp only [scaledMass, charge, ord, hk, decide_true, ite_true]
      gcongr
      exact stagedOrdinaryMass_ge w H hκ j (lt_of_lt_of_le (by decide : 0 < 2) (tt k).two_le) _ _
    · simp only [scaledMass, charge, ord, hk, decide_false, Bool.false_eq_true, ite_false,
        ENNReal.ofReal_one, mul_one, StagedTerm.mass, weight, R, f, d, le_refl]
  let C : ℝ := (‖multiplier‖ / (r+1).factorial) *
    ((r-1).factorial / 4^(r+1) * ((16*B)/Γ)^r) * (((384 / Real.pi^2) / B)^(r-p))
  have hNorm : ‖factor‖ₑ = ENNReal.ofReal (‖multiplier‖ / (r+1).factorial) *
      ∏ k, ‖(tt k).coeff‖ₑ := by
    rw [← ofReal_norm, show ‖factor‖ =
      (‖multiplier‖ / (r+1).factorial) * ∏ k, ‖(tt k).coeff‖ by
        dsimp only [factor]
        rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_prod, div_eq_mul_inv],
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
    simp only [ofReal_norm]
  have hScalar : 0 ≤ ((r-1).factorial : ℝ) / 4^(r+1) * ((16*B)/Γ)^r :=
    by have : 0 < Γ := zero_lt_one.trans_le hΓ; positivity
  have hField : 0 ≤ (Real.sqrt R)^(∑ k, f k) * R^(∑ k, d k) / R^(2*p) := by positivity
  change (∏ k, (tt k).kernel.variation Set.univ) *
      (‖factor‖ₑ * ENNReal.ofReal
        ((Real.sqrt R)^(∑ k, f k) * R^(∑ k, d k) / R^(2*p) * (((384 / Real.pi^2) / B)^(r-p)))) *
      ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * ((16*B)/Γ)^r * H^(∑ k, f k))
        ≤ ENNReal.ofReal C * ∏ k, _
  have hPack : ENNReal.ofReal
      ((Real.sqrt R)^(∑ k, f k) * R^(∑ k, d k) / R^(2*p)) *
      ENNReal.ofReal (H^(∑ k, f k)) =
      (∏ k, ENNReal.ofReal (weight k)) * (∏ k, ENNReal.ofReal (charge k)) := by
    rw [← ENNReal.ofReal_mul hField, hWeightedProduct]
  calc
    _ = ENNReal.ofReal C * ∏ k, scaledMass k := by
      rw [hNorm, ENNReal.ofReal_mul hField, ENNReal.ofReal_mul hScalar]
      simp only [scaledMass, Finset.prod_mul_distrib]
      rw [show ENNReal.ofReal C =
        ENNReal.ofReal (‖multiplier‖ / (r+1).factorial) *
          ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * ((16*B)/Γ)^r) *
          ENNReal.ofReal (((384 / Real.pi^2) / B)^(r-p)) from by
            unfold C
            rw [ENNReal.ofReal_mul (mul_nonneg (by positivity) hScalar),
              ENNReal.ofReal_mul (by positivity)]]
      rw [← hPack]
      ring
    _ ≤ _ := mul_le_mul' le_rfl (Finset.prod_le_prod' fun k _ => hMass k)

/-- The connected outgoing tuple price at the selected pair of successive ratios. -/
theorem stagedSelectedTuple_outgoing_le_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ Γ ≤ 16 * (768 / Real.pi ^ 2) ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ),
        let w : Window := ⟨packet7C3SelectedChart P i, L, hL, N⟩
        ‖zAt w g j‖ ≤ 1 / 2 → 1 ≤ stagedScale j * L →
        ‖stagedStepZ w g j‖ ≤ 1 / 201 →
        ∀ H κ : ℝ, 20 * Real.sqrt stagedWordConst ≤ H → 0 ≤ κ →
        ∀ {r p : ℕ}, 0 < r → ∀ (tt : Fin (r+1) → StagedTerm w)
          (root : Fin (r+1)) (o : Fin p ↪ {v : Fin (r+1) // v ≠ root})
          (multiplier : ℂ),
          let o' := o.trans (Function.Embedding.subtype _)
          let ord (k : Fin (r+1)) := @decide (k ∈ Set.range o') (Classical.propDecidable _)
          let v (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :=
            multiplier * stagedCumulantTest w g j u (r+1)
              (fun k => if ord k then (tt k).ordinaryValue else (tt k).value)
          stagedNuExt w H (j+1) (stagedLowModeProjection w (stagedStepDivision w g j v)) ≤
            ENNReal.ofReal
              ((‖multiplier‖ / (r+1).factorial) *
                ((r-1).factorial / 4^(r+1) * ((16*B)/Γ)^r) *
                (((384 / Real.pi^2) / B)^(r-p))) *
              ∏ k, if ord k then ‖(tt k).coeff‖ₑ * stagedOrdinaryMass w H κ j (tt k).dirs (tt k).kernel
                else (tt k).mass H j := by
  obtain ⟨B,Γ,hB,hΓ,hΓmax,hPrice⟩ := stagedSelectedTuple_outgoing_le_atPrescribedRatios P
  refine ⟨B,Γ,hB,hΓ,hΓmax,?_⟩
  intro i g j L hL N w hz hs hZ H κ hH hκ r p hr tt root o multiplier
  exact hPrice i (zAt w g j) (stagedStepZ w g j) j L hL N hz hs hZ H κ hH hκ hr tt root o multiplier

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
