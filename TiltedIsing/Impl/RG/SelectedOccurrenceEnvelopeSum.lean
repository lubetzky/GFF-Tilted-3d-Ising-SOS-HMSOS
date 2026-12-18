-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowActivityFibre
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedMeasure
import Mathlib.Tactic

/-! # Summing one occurrence envelope for both geometries -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The engineering, field-degree and source-degree price of one
receiving word, applied to a bound common to both geometries. -/
@[expose] noncomputable def envelopeActivity (A δ : ℝ) (j : ℕ)
    (M : PlaneInputIndex → ℝ≥0∞) : PlaneInputIndex → ℝ≥0∞ :=
  fun ⟨f,m,β,c⟩ =>
    let R := ((2 : ℝ)^j)⁻¹
    let K := ∑ i, (selectedPlaneDirections (β i)).length
    if Even f ∧ 0 < f ∧ m ≤ 2 then
      ENNReal.ofReal ((A * Real.sqrt R)^f * R^(K+m) / R^2 * δ^m / m.factorial) *
        M ⟨f,m,β,c⟩
    else 0

/-- Each compatible Wick history has this bound when its incoming word
masses are bounded by (M). The count of histories is charged only when
summing over their labels. -/
@[expose] noncomputable def occurrenceEnvelope (B : ℝ) (j : ℕ)
    (M : PlaneInputIndex → ℝ≥0∞) (col : Colour) (d : SelectedP180ScalarShape) : ℝ≥0∞ :=
  let R := ((2 : ℝ)^j)⁻¹
  let ord (p : Σ i, Fin (d.fields i)) := (selectedPlaneDirections (d.legs p.1 p.2)).length
  let K := (∑ k, ord (d.pick (.inl k))) + ∑ k, ord (d.pick (.inr (.inl k)))
  (∏ i, M (inputTuple col d.r ⟨d,rfl⟩ i)) *
    (‖selectedPlaneOccurrenceFactor d‖ₑ *
      ENNReal.ofReal ((B/R)^d.r * ((384/Real.pi^2)*R)^(d.q-d.r) * (2*R)^K))

/-- A single small activity envelope over receiving words gives a
summable envelope over the actual two-source occurrence labels. This
counting step uses the same (M) at every position of an input tuple. -/
theorem occurrenceEnvelope_tsum_lt_top
    (B A δ : ℝ) (j : ℕ) (M : PlaneInputIndex → ℝ≥0∞)
    (hB : 0 ≤ B) (hA : 0 < A) (hδ : 0 < δ)
    (hA' : 32 * Real.sqrt (384 / Real.pi^2) ≤ A)
    (hM : ∀ p, M p ≠ ⊤)
    (hE : (∑' p, envelopeActivity A δ j M p) < ⊤)
    (hSmall : ENNReal.ofReal B * (∑' p, envelopeActivity A δ j M p) < 1) :
    (∑' o : SelectedP180ScalarOccurrence, occurrenceEnvelope B j M o.1 o.2.1) < ⊤ := by
  classical
  -- A Dirac measure with the given mass evaluates the existing counting
  -- inequality on the numerical weights of this envelope.
  let V : SelectedPlaneWords := fun f m β c =>
    VectorMeasure.dirac 0 (M ⟨f,m,β,c⟩).toReal
  let R := ((2 : ℝ)^j)⁻¹
  have hmass (f m : ℕ) (β : Fin f → SelectedPlaneLeg) (c : Fin m → Fin 3) (hf : 0 < f) :
      (∫⁻ y, referencePlanar_steinerWeight 0 (R • y) ∂(V f m β c).variation) =
        M ⟨f,m,β,c⟩ := by
    letI : Nonempty (Fin f ⊕ Fin m) := ⟨.inl ⟨0,hf⟩⟩
    change (∫⁻ y, referencePlanar_steinerWeight 0 (R • y) ∂
      (VectorMeasure.dirac (0 : Pos f m) ((M ⟨f,m,β,c⟩).toReal : ℂ)).variation) = _
    rw [VectorMeasure.variation_dirac, lintegral_smul_measure, lintegral_dirac, smul_zero]
    have hW : referencePlanar_steinerWeight 0 (0 : Pos f m) = 1 :=
      steinerWeight_zero_positions 0
    rw [hW, smul_eq_mul, mul_one, ← ofReal_norm,
      Complex.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hM _)]
  have hAct (p : PlaneInputIndex) : inputActivity 0 A δ j V p = envelopeActivity A δ j M p := by
    rcases p with ⟨f,m,β,c⟩
    unfold inputActivity envelopeActivity
    dsimp only
    split_ifs with h
    · rw [hmass f m β c h.2.1]
    · rfl
  have hShape (col : Colour) (d : SelectedP180ScalarShape) :
      (∑' _ : SelectedP180WickOccurrence d, occurrenceEnvelope B j M col d) =
        shapeMajorant B 0 j V col d := by
    rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      ← Nat.card_eq_fintype_card]
    have hp : (∏ i, M (inputTuple col d.r ⟨d,rfl⟩ i)) =
        ∏ i, ∫⁻ y, referencePlanar_steinerWeight 0 (R • y)
          ∂(selectedPlaneVertexInput d V col i).variation := by
      apply Finset.prod_congr rfl
      intro i _
      exact (hmass (d.fields i) (d.sources i) (d.legs i)
        (fun a => col (d.sourceSlots.symm ⟨i,a⟩)) (d.fields_positive i)).symm
    unfold occurrenceEnvelope shapeMajorant
    dsimp only
    rw [hp]
  have hColour (col : Colour) :
      (∑' o : SelectedP180ShapeHistory, occurrenceEnvelope B j M col o.1) < ⊤ := by
    obtain ⟨C,hC,hF⟩ := inputTuple_fibre_le B 0 A δ j V (fun i : Fin 0 => i.elim0)
      col (by omega) hB hA hδ hA'
    obtain ⟨Q,t,hQ,ht,hGeo⟩ := geometric_of_inputTuples B 0 j V (fun i : Fin 0 => i.elim0)
      col hA hδ hC (by simpa only [hAct] using hE) (by simpa only [hAct] using hSmall) hF
    rw [ENNReal.tsum_sigma']
    simp_rw [hShape]
    rw [← ENNReal.tsum_fiberwise _ fun d => d.r]
    refine (ENNReal.tsum_le_tsum hGeo).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top hQ (tsum_geometric_lt_top.mpr ht)
  rw [ENNReal.tsum_sigma', tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun col _ => hColour col

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
