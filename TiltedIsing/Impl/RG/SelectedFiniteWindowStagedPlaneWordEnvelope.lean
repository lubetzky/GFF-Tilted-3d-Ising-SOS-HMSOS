-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedWindingInput
import all TiltedIsing.Impl.RG.RouteBReferenceReceivingNativeMass

/-! # A common word price for the moving grouped plane tables -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- A reserved plane degree weight supplies a common summable word
price before the cutoff, physical period and prepared table are
chosen. The source-free word price includes the positive fields used
by the cutoff-first kinetic ratio. -/
theorem ordinaryPlaneWordMass_commonEnvelope_of_degreeReserve
    (ρ : ℝ) (hρ : 0 < ρ) (j : ℕ) (cap : ℝ≥0∞) (hcap : cap < ⊤) :
    let n := Fintype.card SelectedPlaneLeg
    let a := (2 * (n : ℝ)) * ρ
    ∃ E : PlaneInputIndex → ℝ≥0∞, (∀ p, E p < ⊤) ∧
      (∑' p, envelopeActivity ρ 1 j E p) ≤ 2*cap ∧
      ∀ (κ a' : ℝ) (v : ∀ y : SectorWord 0, VM y.1 0), a ≤ a' →
        nativeJetPlaneFamilyMass (fun p : SectorWord 0 => p.1) κ a' (stagedScale j) (stagedScale j)
          (fun p => selectedPlaneDirections ∘ p.2.1) v ≤ cap →
        ∀ p, ordinaryPlaneWordMass κ j v p ≤ E p := by
  classical
  intro n a
  letI : Nonempty SelectedPlaneLeg := ⟨((false,false),JetMultiIndex.zero)⟩
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card SelectedPlaneLeg)
  have ha : 0 < a := by dsimp only [a]; positivity
  let R := ((2 : ℝ)^j)⁻¹
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let coeff (q : SectorWord 0) :=
    a^q.1 * (Real.sqrt R)^q.1 * R^(ordinaryJetOrder (selectedPlaneDirections ∘ q.2.1)) / R^2
  have hCoeff (q : SectorWord 0) : 0 < coeff q := by dsimp only [coeff]; positivity
  let price (q : SectorWord 0) := (ENNReal.ofReal (coeff q))⁻¹ * cap
  let E : PlaneInputIndex → ℝ≥0∞
    | ⟨f,0,β,χ⟩ => price ⟨f,β,χ⟩
    | ⟨_,_+1,_,_⟩ => 0
  refine ⟨E,?_,?_,?_⟩
  · rintro ⟨f,m,β,χ⟩
    cases m with
    | zero =>
      exact ENNReal.mul_lt_top
        (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (hCoeff ⟨f,β,χ⟩)).ne').lt_top hcap
    | succ m => exact ENNReal.zero_lt_top
  · have hfBound (q : SectorWord 0) :
        envelopeActivity ρ 1 j E ⟨q.1,0,q.2⟩ ≤
          ENNReal.ofReal (((2 * (n : ℝ))⁻¹)^q.1) * cap := by
      rcases q with ⟨f,β,χ⟩
      by_cases h : Even f ∧ 0 < f
      · have hGood : Even f ∧ 0 < f ∧ 0 ≤ 2 := ⟨h.1,h.2,Nat.zero_le _⟩
        simp only [envelopeActivity, ite_eq_left hGood, pow_zero, one_pow, mul_one, add_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, E, price, ordinaryJetOrder, Function.comp_apply]
        have hScale : (ρ * Real.sqrt R)^f * R^(∑ i, (selectedPlaneDirections (β i)).length) / R^2 =
            ((2 * (n : ℝ))⁻¹)^f * coeff ⟨f,β,χ⟩ := by
          dsimp only [coeff, a, ordinaryJetOrder, Function.comp_apply]
          rw [mul_pow, mul_pow]
          field_simp
          rw [← mul_pow]
          rw [div_mul_cancel₀ _ (by positivity : (2 * (n : ℝ)) ≠ 0), one_pow]
        change ENNReal.ofReal ((ρ * Real.sqrt R)^f *
          R^(∑ i, (selectedPlaneDirections (β i)).length) / R^2) * _ ≤ _
        rw [hScale, ENNReal.ofReal_mul (by positivity), ← mul_assoc, mul_assoc
          (ENNReal.ofReal (((2 * (n : ℝ))⁻¹)^f)),
          ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (hCoeff ⟨f,β,χ⟩)).ne'
            ENNReal.ofReal_ne_top, mul_one]
      · simp [envelopeActivity, h]
    rw [ENNReal.tsum_sigma']
    refine le_trans (b := ∑' f : ℕ, (2⁻¹ : ℝ≥0∞)^f * cap) (ENNReal.tsum_le_tsum fun f => ?_) ?_
    · rw [ENNReal.tsum_sigma',tsum_eq_zero_add' ENNReal.summable]
      have hSource (m : ℕ) (z : (Fin f → SelectedPlaneLeg) × (Fin (m+1) → Fin 3)) :
          envelopeActivity ρ 1 j E ⟨f,m+1,z⟩ = 0 := by simp [envelopeActivity,E]
      simp only [hSource, tsum_zero, add_zero]
      refine (ENNReal.tsum_le_tsum (fun z => hfBound ⟨f,z⟩)).trans ?_
      rw [tsum_fintype]
      change (∑ _ : (Fin f → SelectedPlaneLeg) × (Fin 0 → Fin 3),
        ENNReal.ofReal (((2 * (n : ℝ))⁻¹)^f) * cap) ≤ (2⁻¹ : ℝ≥0∞)^f * cap
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod]
      simp only [Fintype.card_fun,Fintype.card_fin,pow_zero,mul_one,nsmul_eq_mul]
      rw [← mul_assoc]
      have hCount : ((Fintype.card SelectedPlaneLeg ^ f : ℕ) : ℝ≥0∞) =
          ENNReal.ofReal ((n : ℝ)^f) := by simp [n]
      rw [hCount, ← ENNReal.ofReal_mul (by positivity)]
      have he : (n : ℝ)^f * ((2 * (n : ℝ))⁻¹)^f = (2⁻¹ : ℝ)^f := by
        rw [← mul_pow]
        congr 1
        field_simp
      rw [he, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2),
        ENNReal.ofReal_ofNat]
    · rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
  · intro κ a' v hWeight hMass
    have hMass' := (planeFamilyMass_mono_degreePrice (fun p : SectorWord 0 => p.1)
      (fun p => selectedPlaneDirections ∘ p.2.1) v ha.le hWeight hR).trans hMass
    rintro ⟨f,m,β,χ⟩
    cases m with
    | succ m =>
      simp only [ordinaryPlaneWordMass,finiteWindowOrdinaryAsPlaneWords,VectorMeasure.variation_zero,
        lintegral_zero_measure,E,le_refl]
    | zero =>
      let q : SectorWord 0 := ⟨f,β,χ⟩
      have hq := (ENNReal.le_tsum (f := fun p : SectorWord 0 => nativePositionPlaneLabelMass κ a R
        (selectedPlaneDirections ∘ p.2.1) (v p)) q).trans hMass'
      have hProd : ENNReal.ofReal (coeff q) * ordinaryPlaneWordMass κ j v ⟨f,0,β,χ⟩ ≤ cap := hq
      have h := mul_le_mul' (le_refl (ENNReal.ofReal (coeff q))⁻¹) hProd
      rwa [← mul_assoc,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (hCoeff q)).ne'
        ENNReal.ofReal_ne_top,one_mul] at h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
