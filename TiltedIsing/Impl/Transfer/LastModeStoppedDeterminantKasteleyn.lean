-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeStoppedDeterminantJets
import TiltedIsing.Impl.RG.FirstIntegrationSymbolGevrey
import Mathlib.Tactic

/-! # Uniform shifted-grid comparison on the matched Kasteleyn family -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge
open scoped ContDiff

/-- All derivatives of the normalized Kasteleyn symbol admit one bound
over the liquid weights, by the two coordinate phases (Step 1 of the proof of Proposition 5.12 [`st:first-external`]). -/
theorem lastMode_kasteleynSymbol_iteratedFDeriv_le_three (w : LiquidHoneycombWeights)
    (n : ℕ) (k : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ n (kasteleynSymbol w) k‖ ≤ 3 := by
  let L₁ : (ℝ × ℝ) →L[ℝ] ℂ := Complex.I •
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
  let L₂ : (ℝ × ℝ) →L[ℝ] ℂ := Complex.I •
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hL₁ : ‖L₁‖ ≤ 1 := by
    apply L₁.opNorm_le_bound (by norm_num)
    intro q
    simpa [L₁, smul_apply, smul_eq_mul, norm_mul, Complex.norm_real]
      using norm_fst_le q
  have hL₂ : ‖L₂‖ ≤ 1 := by
    apply L₂.opNorm_le_bound (by norm_num)
    intro q
    simpa [L₂, smul_apply, smul_eq_mul, norm_mul, Complex.norm_real]
      using norm_snd_le q
  let g₀ := fun _ : ℝ × ℝ => (w.a : ℂ)
  let g₁ := fun q => (w.b : ℂ) • Complex.exp (L₁ q)
  let g₂ := fun q => (w.c : ℂ) • Complex.exp (L₂ q)
  have hg₀ : ContDiff ℝ ∞ g₀ := contDiff_const
  have hphase (L : (ℝ × ℝ) →L[ℝ] ℂ) : ContDiff ℝ ∞ (fun q => Complex.exp (L q)) :=
    ((Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ).comp L.contDiff
  have hg₁ : ContDiff ℝ ∞ g₁ := (hphase L₁).const_smul _
  have hg₂ : ContDiff ℝ ∞ g₂ := (hphase L₂).const_smul _
  have hphaseBound (L : (ℝ × ℝ) →L[ℝ] ℂ) (hL : ‖L‖ ≤ 1)
      (hIm : ∀ q, (L q).re = 0) (a : ℝ) (ha : 0 < a) :
      ‖iteratedFDeriv ℝ n (fun q => (a : ℂ) • Complex.exp (L q)) k‖ ≤ a := by
    rw [iteratedFDeriv_const_smul_apply' ((hphase L).contDiffAt.of_le (by simp)), norm_smul,
      Complex.norm_real, Real.norm_of_nonneg ha.le]
    have h := (firstIntegration_phase_iteratedFDeriv_bound L hIm n k).trans
      (by simpa using pow_le_pow_left₀ (norm_nonneg L) hL n)
    simpa using mul_le_mul_of_nonneg_left h ha.le
  have h₀ : ‖iteratedFDeriv ℝ n g₀ k‖ ≤ w.a := by
    cases n with
    | zero => simp [g₀, norm_iteratedFDeriv_zero, abs_of_pos w.a_pos]
    | succ n => simpa [g₀, iteratedFDeriv_succ_const] using w.a_pos.le
  have h₁ := hphaseBound L₁ hL₁ (by intro q; simp [L₁]) w.b w.b_pos
  have h₂ := hphaseBound L₂ hL₂ (by intro q; simp [L₂]) w.c w.c_pos
  have ha : w.a ≤ 1 := (le_max_left _ _).trans_eq w.max_eq_one
  have hb : w.b ≤ 1 := ((le_max_left w.b w.c).trans (le_max_right _ _)).trans_eq w.max_eq_one
  have hc : w.c ≤ 1 := ((le_max_right w.b w.c).trans (le_max_right _ _)).trans_eq w.max_eq_one
  have hsym : kasteleynSymbol w = (g₀ + g₁) + g₂ := rfl
  have hd₀ := (hg₀.of_le (show (n : ℕ∞ω) ≤ ∞ by simp)).contDiffAt (x := k)
  have hd₁ := (hg₁.of_le (show (n : ℕ∞ω) ≤ ∞ by simp)).contDiffAt (x := k)
  have hd₂ := (hg₂.of_le (show (n : ℕ∞ω) ≤ ∞ by simp)).contDiffAt (x := k)
  rw [hsym, iteratedFDeriv_add_apply (f := g₀ + g₁) (g := g₂) (hd₀.add hd₁) hd₂,
    iteratedFDeriv_add_apply (f := g₀) (g := g₁) hd₀ hd₁]
  exact (norm_add_le _ _).trans
    ((add_le_add ((norm_add_le _ _).trans (add_le_add h₀ h₁)) h₂).trans (by linarith))

/-- For the selected Kasteleyn matches, the common scale and cutoff profile
suffice for the uniform derivative inputs of deleted-determinant comparison.
The bound is for the two modes of the actual matching and stopping history
(Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem lastMode_stoppedDeletedDeterminant_comparison_of_selectedKasteleynFamilies
    {I : Type*} (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (w : I → K) (β δ : I → ℝ) (Dk : I → FourierTorus → ℂ)
    (F : I → DressedDispersionSourceExactZeroFamily)
    (z : ∀ i, DressedSourceParameter (F i).s₀.1 (F i).bStar)
    (matched : ∀ i, LastModeMatchedDispersion (β i) (w i).val.toLiquidHoneycombWeights (Dk i) (δ i))
    (hmatch : ∀ i, (matched i).physical = (F i).physicalSetup (z i))
    (s H : ℝ) (hs : 0 < s) (hH : 0 < H) (hscale : ∀ i, s ≤ (F i).s₀.1)
    (χ : ℝ × ℝ → ℝ) (hχ : IsGevreyTwo χ) (hprofile : ∀ i, (F i).source.chart.chi = χ) :
    ∃ b > 0, ∃ C > 0, ∃ N₀ : ℕ,
      ∀ i, ‖(matched i).bulk.pPlus - (matched i).bulk.freeFermiPoint‖ ≤ b →
        physicalChartParameterNorm (matched i).physical.y ≤ b →
      ∀ {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y),
        rgTorusShapeNorm T ≤ H → N₀ ≤ T.scale →
        (∀ flavor, IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
          (rgFourierProjection ((matched i).infrared.shell.p flavor)) (S.mode flavor)) →
        let Dt := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
          (Dk i) (S.mode 0) (S.mode 1)
        let W := (T.scale : ℝ) ^ 2 * Real.exp (rgTorusVolume T * dispersionPressure (Dk i))
        C⁻¹ * W ≤ ‖Dt‖ ∧ ‖Dt‖ ≤ C * W := by
  have hbare i (u : DressedSourceParameter (F i).s₀.1 (F i).bStar) :
      ((F i).physicalSetup u).mu = kasteleynSymbol (w i).val.toLiquidHoneycombWeights := by
    have hmu : ((F i).physicalSetup u).mu = ((F i).physicalSetup (z i)).mu := rfl
    rw [hmu, ← hmatch i]
    exact (matched i).bare_eq
  obtain ⟨J, hJ, hjet⟩ := rgDressedFourierDispersion_jets_of_scaleFloor_and_bareJets
    F s hs hscale χ hχ hprofile 3 (by norm_num) (fun i u n k _ => by
      rw [hbare i u]
      exact lastMode_kasteleynSymbol_iteratedFDeriv_le_three (w i).val.toLiquidHoneycombWeights n k)
  exact lastMode_stoppedDeletedDeterminant_comparison_of_selectedChartBounds
    K hK w β δ Dk F z matched hmatch s J H hs hJ hH hscale hjet

end TiltedIsing.Impl.Transfer
