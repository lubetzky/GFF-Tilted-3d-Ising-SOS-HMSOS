-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingRootedGram
import TiltedIsing.Impl.RG.CorrectGramTradeoff
import TiltedIsing.Impl.RG.FirstStepFamilyMoving
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeShellGram

/-! # Corrected Gram factors on the actual moving grid

Both factorizations use the actual quotient-character grid. The
interior multiplier has norm at most one, allowing the source's
white/black norm tradeoff (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]).
-/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped InnerProductSpace

private theorem movingPeriodicRow_gram (T : RGTorusShape) (y : Fin 3 → ℂ)
    (m : ℝ × ℝ → ℂ) (c : ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hc : ‖c‖ ≤ 1) (hm : ∀ k, ‖m k‖ ≤ B) :
    let Q := HexCoord ⧸ torusFirstStepModePeriodLattice T
    let E := EuclideanSpace ℂ (AddChar Q ℂ)
    ∃ U W : Q → E,
      (∀ x z, c * torusFirstStepMovingPeriodicRow T y m (x - z) = ⟪U x, W z⟫_ℂ) ∧
      (∀ x, ‖U x‖ ≤ Real.sqrt B) ∧ ∀ z, ‖W z‖ ≤ Real.sqrt B := by
  classical
  intro Q E
  let N := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let g (χ : AddChar Q ℂ) := m (torusFirstStepActualModeMomentum y χ)
  let a (x : Q) (χ : AddChar Q ℂ) := c * χ (-x)
  let b (z : Q) (χ : AddChar Q ℂ) := χ z
  have ha x (χ : AddChar Q ℂ) : ‖a x χ‖ ≤ 1 := by
    change ‖c * χ (-x)‖ ≤ 1
    rw [norm_mul, χ.norm_apply, mul_one]
    exact hc
  have hb z (χ : AddChar Q ℂ) : ‖b z χ‖ ≤ 1 := (χ.norm_apply _).le
  have hN : (0 : ℝ) < N := by
    exact_mod_cast Fintype.card_pos (α := HexCoord ⧸ rgPeriodLattice T.basis)
  have hcard : Fintype.card (AddChar Q ℂ) = N := by
    rw [AddChar.card_eq]
    exact Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv.symm
  have hmass : (N : ℝ)⁻¹ * ∑ χ : AddChar Q ℂ, ‖g χ‖ ≤ B := calc
    _ ≤ (N : ℝ)⁻¹ * ∑ _χ : AddChar Q ℂ, B :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ => hm _) (inv_nonneg.mpr hN.le)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hN.ne', one_mul]
  obtain ⟨U, W, hUW, hU, hW⟩ := finiteSpectral_gram_of_mass
    (N : ℝ)⁻¹ B (inv_nonneg.mpr hN.le) hB g a b (fun _ => 1) (fun _ => 1)
    (fun _ => zero_le_one) (fun _ => zero_le_one)
    (fun x χ _ => ha x χ) (fun z χ _ => hb z χ) hmass
  refine ⟨U, W, fun x z => ?_, fun x => by simpa using hU x, fun z => by simpa using hW z⟩
  rw [← hUW]
  change c * ((N : ℂ)⁻¹ * ∑ χ : AddChar Q ℂ, g χ * χ (-(x - z))) =
    (((N : ℝ)⁻¹ : ℝ) : ℂ) * ∑ χ : AddChar Q ℂ, a x χ * b z χ * g χ
  rw [Complex.ofReal_inv, Complex.ofReal_natCast, mul_left_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro χ _
  rw [neg_sub, sub_eq_neg_add, AddChar.map_add_eq_mul]
  simp only [a, b]
  ring

/-- A single white Gram factor works for both ordinary and interior
black displacements. The small parameter (u) affects the ordinary
black bound and the white bound, leaving the interior bound at one. -/
theorem torusFirstTrees_movingCorrectGram_of_class
    (T : RGTorusShape) (y : Fin 3 → ℂ)
    {C : FirstStepFamilyConstants} (F : DressedDispersionSourceFastFamily)
    (K : FirstStepFamilyData (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) C)
    (q : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hfast : ∀ x, K.covariance.kernel q x = dressedSourceFastSpatialMatrixElement F q x)
    (u : ℝ) (hu : 0 < u) :
    let Q := HexCoord ⧸ torusFirstStepModePeriodLattice T
    let E := EuclideanSpace ℂ (AddChar Q ℂ)
    let P := sourceFastSetup F q
    let mf := movingFastCovarianceSymbol P
    let mi := fun k => 1 - (physicalDispersionCutoff P k : ℂ)
    ∃ W O I : Q → WithLp 2 (E × E),
      (∀ x z, torusFirstStepModeGauge y *
        torusFirstStepMovingPeriodicRow T y mf (x - z) = ⟪W x, O z⟫_ℂ) ∧
      (∀ x z, torusFirstStepMovingPeriodicRow T y mi (x - z) = ⟪W x, I z⟫_ℂ) ∧
      (∀ x, ‖W x‖ ≤ Real.sqrt (1 + u ^ 2)) ∧
      (∀ z, ‖I z‖ ≤ 1) ∧ ∀ z, ‖O z‖ ≤ C.rowMass / u := by
  intro Q E P mf mi
  have hgauge : ‖torusFirstStepModeGauge y‖ ≤ 1 := by
    unfold torusFirstStepModeGauge
    simpa only [Complex.ofReal_neg] using (Complex.norm_exp_I_mul_ofReal (-(y 2).arg)).le
  obtain ⟨a, b, ho, ha, hb⟩ := movingPeriodicRow_gram T y mf (torusFirstStepModeGauge y)
    C.rowMass_pos.le hgauge (movingFastCovarianceSymbol_norm_le_of_class F K q hfast)
  obtain ⟨δ, v, hi, hδ, hv⟩ := movingPeriodicRow_gram T y mi 1 (B := 1)
    zero_le_one (by simp) (firstStepFamilyMoving_interiorBound F q)
  obtain ⟨W, O, I, hOrd, hInt, hW, hI, hO⟩ :=
    correctGram_directSum_tradeoff δ v a b C.rowMass C.rowMass_pos u hu
      (fun x => by simpa using hδ x) (fun z => by simpa using hv z) ha hb
  exact ⟨W, O, I, fun x z => (ho x z).trans (hOrd z x).symm,
    fun x z => (by simpa only [one_mul] using (hi x z).trans (hInt z x).symm),
    hW, hI, hO⟩

end TiltedIsing.Impl.RG
