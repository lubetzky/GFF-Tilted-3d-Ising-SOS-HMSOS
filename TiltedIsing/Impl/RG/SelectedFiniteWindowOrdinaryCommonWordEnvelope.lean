-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRowsAt
import TiltedIsing.Impl.RG.JetKernelSymbol
import TiltedIsing.Impl.Reference.W4DepthZeroRemaining
import Mathlib.Analysis.SpecificLimits.Basic

/-! # A period-independent word envelope from a stronger degree weight -/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- A uniform total row mass at a stronger degree weight pays an
envelope that can be chosen before the period or the prepared table.
The ratio of degree weights covers the number of ordered ordinary words. -/
theorem rowsAt_commonWordEnvelope_of_degreeReserve
    (ρ : ℝ) (hρ : 0 < ρ) (j : ℕ) (cap : ℝ≥0∞) (hcap : cap < ⊤) :
    let n := Fintype.card SelectedPlaneLeg
    let a := (2 * (n : ℝ)) * ρ
    ∃ E : PlaneInputIndex → ℝ≥0∞, (∀ p, E p < ⊤) ∧
      (∑' p, envelopeActivity ρ 1 j E p) ≤ 2*cap ∧
      ∀ (w : Window) (g κ S : ℝ) (hS : 0 < S) (A B : ℝ≥0∞)
        (v : ∀ y : SectorWord 0, VM y.1 0), B+A ≤ cap →
        RowsAt w g κ a j S hS B A v → ∀ p, WordMassAt w κ j S hS v p ≤ E p := by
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
  · intro w g κ S hS A B v hBA hv
    let T := packet7InitialRadius w.D/2*S
    have hRT : 0 < ((2 : ℝ)^j)⁻¹*(packet7InitialRadius w.D/2*S) := mul_pos hR (mul_pos (packet7InitialRadius_half_pos w.D) hS)
    letI : Fact (0 < R*T) := ⟨hRT⟩
    have hMass : nativeJetFamilyMass (fun q : SectorWord 0 => q.1) T κ a R R
        (fun q => selectedPlaneDirections ∘ q.2.1) v ≤ cap := by
      have h := hv.1.trans hBA
      simpa only [nativeJetFamilyMassAt, dite_eq_left hRT] using h
    rintro ⟨f,m,β,χ⟩
    cases m with
    | succ m =>
      simp only [WordMassAt,torusReceivingWordMass,finiteWindowOrdinaryAsPlaneWords,
        VectorMeasure.variation_zero,lintegral_zero_measure,E,le_refl]
    | zero =>
      let q : SectorWord 0 := ⟨f,β,χ⟩
      have hq := (ENNReal.le_tsum (f := fun q : SectorWord 0 => nativeJetMass T κ a R R
        (selectedPlaneDirections ∘ q.2.1) (v q)) q).trans hMass
      have hSmul (x : Pos f 0) : (fun i => R • x i) = R • x := by
        funext i
        rfl
      have hProd : ENNReal.ofReal (coeff q) * WordMassAt w κ j S hS v ⟨f,0,β,χ⟩ ≤ cap := by
        change ENNReal.ofReal (coeff q) *
          (∫⁻ x : Pos f 0, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(v q).variation) ≤ cap
        simpa only [nativeJetMass, coeff, add_zero, hSmul, q] using hq
      have h := mul_le_mul' (le_refl (ENNReal.ofReal (coeff q))⁻¹) hProd
      rwa [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (hCoeff q)).ne'
        ENNReal.ofReal_ne_top, one_mul] at h

/-- Enlarging the caps and lowering the degree weight preserves the
same signed receiving table at its evaluation period. -/
theorem rowsAt_mono_of_degree_and_caps
    (w : Window) (g κ ρ a S : ℝ) (hS : 0 < S) (j : ℕ) (hρ : 0 ≤ ρ) (ha : ρ ≤ a)
    {B A B' A' : ℝ≥0∞} (hB : B ≤ B') (hA : A ≤ A') (v : ∀ y : SectorWord 0, VM y.1 0)
    (h : RowsAt w g κ a j S hS B A v) : RowsAt w g κ ρ j S hS B' A' v := by
  classical
  let T := packet7InitialRadius w.D/2*S
  let R := ((2 : ℝ)^j)⁻¹
  have hR : 0 ≤ R := by positivity
  have hMono := nativeJetFamilyMassAt_mono_degreeWeight (m := 0) (fun y : SectorWord 0 => y.1)
    T κ ρ a R R hρ ha hR (fun y => selectedPlaneDirections ∘ y.2.1)
  exact ⟨(hMono _).trans (h.1.trans (add_le_add hB hA)), (hMono _).trans (h.2.1.trans hB),
    (hMono _).trans (h.2.2.1.trans hA), h.2.2.2⟩

/-- Stronger degree weights on the physical and auxiliary rows give the
joint-stop interface with one auxiliary word envelope chosen before the
evaluation period. -/
theorem finiteWindowJointStopOrdinaryRows_of_degreeReserve
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    {P : VacuumPacketOneMember W support s b}
    (hRows : ∃ κ₀ > 0, ∀ κ ∈ Ioc 0 κ₀, ∀ amin > 0,
      ∃ a ≥ amin, ∃ C > 0, ∃ d > 0,
        ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
          let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
          ∀ j, 0 < j → j < jointStop w →
            let t := ENNReal.ofReal (C*|g|)
            (∃ v, RowsAt w g κ a j L hL t t v) ∧
            ∀ᶠ B : ℝ in atTop, ∃ hB : 0 < B, ∃ v, RowsAt w g κ a j B hB t t v) :
    FiniteWindowJointStopOrdinaryRows P := by
  letI : Nonempty SelectedPlaneLeg := ⟨((false,false),JetMultiIndex.zero)⟩
  let n : ℝ := Fintype.card SelectedPlaneLeg
  have hnN : 1 ≤ Fintype.card SelectedPlaneLeg := Fintype.card_pos
  have hn : 1 ≤ n := by
    change (1 : ℝ) ≤ (Fintype.card SelectedPlaneLeg : ℝ)
    exact_mod_cast hnN
  have hn₂ : 0 < 2*n := by positivity
  obtain ⟨κ₀,hκ₀,H⟩ := hRows
  refine ⟨κ₀,hκ₀,?_⟩
  intro κ hκ ρmin hρmin
  obtain ⟨a,ha,C,hC,d,hd,haRows⟩ := H κ hκ (2*n*ρmin) (by positivity)
  let ρ := a/(2*n)
  have hρmin' : ρmin ≤ ρ := (le_div_iff₀ hn₂).mpr (by simpa only [mul_comm] using ha)
  have hρ : 0 < ρ := hρmin.trans_le hρmin'
  have ha' : a = 2*n*ρ := by
    dsimp only [ρ]
    field_simp
  have hρa : ρ ≤ a := by
    rw [ha']
    exact le_mul_of_one_le_left hρ.le (by linarith)
  refine ⟨ρ,hρmin',4*C,by positivity,d,hd,?_⟩
  intro i g hg
  refine (haRows i g hg).mono fun L hL hLp => (hL hLp).mono fun M hM j hj hjStop => ?_
  obtain ⟨hPhysical,hAux⟩ := hM j hj hjStop
  let w : Window := ⟨packet7C3SelectedChart P i,L,hLp,M⟩
  let t := ENNReal.ofReal (C*|g|)
  let t' := ENNReal.ofReal ((4*C)*|g|)
  have hcap : t+t < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,ENNReal.ofReal_lt_top⟩
  obtain ⟨E,hE,hActivity,hPrice⟩ := rowsAt_commonWordEnvelope_of_degreeReserve ρ hρ j (t+t) hcap
  have hPrice' (S : ℝ) (hS : 0 < S) (v : ∀ y : SectorWord 0, VM y.1 0)
      (hv : RowsAt w g κ a j S hS t t v) : ∀ p, WordMassAt w κ j S hS v p ≤ E p :=
    hPrice w g κ S hS t t v le_rfl (ha' ▸ hv)
  have hSmall : 2*(t+t) = t' := by
    dsimp only [t,t']
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have ht : t ≤ t' := ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg g))
  refine ⟨?_,E,hE,hActivity.trans_eq hSmall,?_⟩
  · obtain ⟨v,hv⟩ := hPhysical
    exact ⟨v,rowsAt_mono_of_degree_and_caps w g κ ρ a L hLp j hρ.le hρa ht ht v hv⟩
  · refine hAux.mono fun B ⟨hB,v,hv⟩ => ⟨hB,v,?_,hPrice' B hB v hv⟩
    exact rowsAt_mono_of_degree_and_caps w g κ ρ a B hB j hρ.le hρa ht ht v hv

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
