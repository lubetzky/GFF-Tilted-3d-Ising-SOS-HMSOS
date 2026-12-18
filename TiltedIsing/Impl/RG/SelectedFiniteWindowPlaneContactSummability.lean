-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedQuarticContact
public import TiltedIsing.Impl.Reference.PositionPlaneComparison
import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedContactRead
import TiltedIsing.Impl.RG.SelectedFiniteWindowPlaneContactFibreSum
import TiltedIsing.Impl.Reference.PositionContactAmplitudeLimit

/-! # Absolute summability of staged plane contacts -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The undivided grouped contacts have a uniform absolute price in the
pretrim engineering mass. The inverse square scale from the Taylor
test cancels the scale in the unweighted integral bound. -/
theorem finiteWindowGroupedPlaneOrdinaryContact_enorm_tsum_le_of_pretrimMass
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (κ a : ℝ)
    (hκ : 0 < κ) (ha : 0 < a) (U : SelectedPlaneWords) :
    let R := ((2 : ℝ)^j)⁻¹
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
    let dirs (p : I) := (K p).directions (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
    let Y (p : I) := finiteWindowGroupedOrdinaryCutAt
      (nativePositionShellGeometryPAtRatio D j z) U p.2
    nativeJetPlaneFamilyMass (fun p => (K p).degree) κ a R R dirs Y < ⊤ →
    ∀ l : NativePositionLocalLabel 0,
      (∑' p, ‖finiteWindowGroupedPlaneOrdinaryContact D z 1 j U l p‖ₑ) ≤
        (24 * ENNReal.ofReal ((a^4)⁻¹) + 72 * ENNReal.ofReal ((a^2)⁻¹)) *
          nativeJetPlaneFamilyMass (fun p => (K p).degree) κ a R R dirs Y := by
  classical
  intro R I K dirs Y hMass l
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two j)
  have hR₁ : R ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num) (n := j))
  let P (p : I) := ENNReal.ofReal ((a*Real.sqrt R)^(K p).degree *
      R^(ordinaryJetOrder (dirs p))) *
    (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(Y p).variation)
  have hPEq : (∑' p, P p) = ENNReal.ofReal (R^2) *
      nativeJetPlaneFamilyMass (fun p => (K p).degree) κ a R R dirs Y := by
    have hEq (p : I) : P p = ENNReal.ofReal (R^2) *
        (ENNReal.ofReal (a^(K p).degree * (Real.sqrt R)^(K p).degree *
        R^(ordinaryJetOrder (dirs p) + (0 : Fin 2).val) / R^2) *
        (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(Y p).variation)) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg R)]
      have hWeight : (a*Real.sqrt R)^(K p).degree * R^(ordinaryJetOrder (dirs p)) =
          R^2 * (a^(K p).degree * (Real.sqrt R)^(K p).degree *
            R^(ordinaryJetOrder (dirs p) + (0 : Fin 2).val) / R^2) := by
        simp only [mul_pow, Fin.val_zero, Nat.add_zero, mul_div_cancel₀ _ (pow_ne_zero 2 hR.ne')]
      exact congrArg (fun b : ℝ => ENNReal.ofReal b *
        (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(Y p).variation)) hWeight
    simp_rw [hEq, ENNReal.tsum_mul_left]
    rfl
  have hP : (∑' p, P p) < ⊤ := hPEq.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMass)
  have hRead (hl : l = .inr nativePositionLocalQuarticColors ∨
      nativePositionLocalWordLabels.degree 0 l = 2) :
      (∑' p, ‖finiteWindowGroupedPlaneOrdinaryContact D z 1 j U l p‖ₑ) ≤
        (24 * ENNReal.ofReal ((a^4)⁻¹) + 72 * ENNReal.ofReal ((a^2)⁻¹)) *
          nativeJetPlaneFamilyMass (fun p => (K p).degree) κ a R R dirs Y := by
    let Cq := 24 * ENNReal.ofReal ((a^4 * R^2)⁻¹)
    let C₂ := 72 * ENNReal.ofReal ((a^2 * R^2)⁻¹)
    have hFactor (n : ℕ) :
        ENNReal.ofReal ((a^n * R^2)⁻¹) * ENNReal.ofReal (R^2) = ENNReal.ofReal ((a^n)⁻¹) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp [hR.ne', ha.ne']
    have hScale :
        (Cq + C₂) * (∑' p, P p) =
          (24 * ENNReal.ofReal ((a^4)⁻¹) + 72 * ENNReal.ofReal ((a^2)⁻¹)) *
            nativeJetPlaneFamilyMass (fun p => (K p).degree) κ a R R dirs Y := by
      rw [hPEq, ← mul_assoc, add_mul]
      dsimp only [Cq, C₂]
      rw [mul_assoc, hFactor, mul_assoc, hFactor]
    rw [← hScale, ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro p
    let trim := (K p).trim (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
      (nativePositionSourceDegree_le 0)
    let w (y : Pos (K p).degree 0) := referencePlanar_steinerWeight κ (R • y)
    let : Nonempty (Slots (K p).degree 0) := ⟨.inl ⟨0,(K p).degree_pos⟩⟩
    have hY : (∫⁻ y, w y ∂(Y p).variation) < ⊤ := by
      have hp : P p < ⊤ := (ENNReal.le_tsum p).trans_lt hP
      exact ENNReal.lt_top_of_mul_ne_top_right hp.ne
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    let : IsFiniteMeasure (Y p).variation := ⟨by
      rw [← lintegral_one]
      exact (lintegral_mono (fun y => referencePlanar_steinerWeight_one_le κ hκ.le (R • y))).trans_lt hY⟩
    have hZero : nativePositionContactAmplitude trim nativePositionTrimGeometryP (K p).colors 1 0 l = 0 := by
      have h := nativePositionOrdinaryPlaneContact_hasSum_of_setwiseFibre (I := Fin 0)
        trim R κ hR hR₁ hκ (K p).degree_pos (K p).colors Fin.elim0 0
        (by simp) (by intro E hE; simp) l hl
      simpa using h.tsum_eq.symm
    let : IsFiniteMeasure (0 : VM (K p).degree 0).variation := ⟨by simp⟩
    have hBound := nativePositionOrdinaryContactAmplitudeP_sub_enorm_le_engineeringMass
      trim R κ a hR hR₁ hκ ha (K p).degree_pos (K p).colors (Y p) 0 hY (by simp)
    change ‖nativePositionContactAmplitude trim nativePositionTrimGeometryP (K p).colors 1
      (Y p) l‖ₑ ≤ (Cq + C₂) * P p
    rcases hl with rfl | hl
    · exact (show _ ≤ Cq * P p by
        simpa only [hZero, sub_zero] using hBound.1).trans (mul_le_mul' le_self_add le_rfl)
    · exact (show _ ≤ C₂ * P p by
        simpa only [hZero, sub_zero] using hBound.2 l hl).trans (mul_le_mul' le_add_self le_rfl)
  cases l with
  | inl l => exact hRead (Or.inr rfl)
  | inr β =>
      by_cases hβ : β = nativePositionLocalQuarticColors
      · exact hRead (Or.inl (congrArg Sum.inr hβ))
      · have hZero : finiteWindowGroupedPlaneOrdinaryContact D z 1 j U (.inr β) =
              (fun _ : I => 0) :=
              funext (fun p => finiteWindowGroupedPlaneOrdinaryContact_quartic_eq_zero_of_ne D z 1 j U p β hβ)
        rw [hZero]
        simp

/-- The seed comparison can use the absolute pretrim prices of both
tracks, since their depth-zero relevant words can differ. -/
theorem finiteWindowGroupedPlaneContact_difference_le_of_pretrimMass
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (κ a : ℝ)
    (hκ : 0 < κ) (ha : 0 < a) (U V : SelectedPlaneWords) :
    let R := ((2 : ℝ)^j)⁻¹
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
    let dirs (p : I) := (K p).directions (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
    let row (Y : SelectedPlaneWords) (p : I) := finiteWindowGroupedOrdinaryCutAt
      (nativePositionShellGeometryPAtRatio D j z) Y p.2
    let mass (Y : SelectedPlaneWords) :=
      nativeJetPlaneFamilyMass (fun p => (K p).degree) κ a R R dirs (row Y)
    mass U < ⊤ → mass V < ⊤ →
    ∀ l : NativePositionLocalLabel 0,
      let cut (Y : SelectedPlaneWords) := finiteWindowGroupedPlaneOrdinaryContact D z 1 j Y l
      ‖(∑' p, cut U p) - (∑' p, cut V p)‖ₑ ≤
        (24 * ENNReal.ofReal ((a^4)⁻¹) + 72 * ENNReal.ofReal ((a^2)⁻¹)) * (mass U + mass V) := by
  intro R I K dirs row mass hU hV l cut
  have hU' := finiteWindowGroupedPlaneOrdinaryContact_enorm_tsum_le_of_pretrimMass
    D z j κ a hκ ha U hU l
  have hV' := finiteWindowGroupedPlaneOrdinaryContact_enorm_tsum_le_of_pretrimMass
    D z j κ a hκ ha V hV l
  rw [mul_add]
  exact enorm_sub_le.trans
    (add_le_add (enorm_tsum_le_tsum_enorm.trans hU') (enorm_tsum_le_tsum_enorm.trans hV'))

/-- Finite pretrim mass on the ordered plane cuts gives absolute summability
of each signed Taylor contact at the same depth and outgoing divisor. -/
theorem finiteWindowGroupedPlaneOrdinaryContact_summable_of_pretrimMass
    (D : AdaptedInfraredCutoffData) (z ζ : ℂ) (j : ℕ) (κ a : ℝ)
    (hκ : 0 < κ) (ha : 0 < a) (U : SelectedPlaneWords) :
    let R := ((2 : ℝ)^j)⁻¹
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
    let dirs (p : I) := (K p).directions (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
    let Y (p : I) := finiteWindowGroupedOrdinaryCutAt
      (nativePositionShellGeometryPAtRatio D j z) U p.2
    nativeJetPlaneFamilyMass (fun p => (K p).degree) κ a R R dirs Y < ⊤ →
    ∀ l : NativePositionLocalLabel 0,
      Summable (finiteWindowGroupedPlaneOrdinaryContact D z ζ j U l) := by
  intro R I K dirs Y hMass l
  have hBound := finiteWindowGroupedPlaneOrdinaryContact_enorm_tsum_le_of_pretrimMass
    D z j κ a hκ ha U hMass l
  have hAll : Summable (finiteWindowGroupedPlaneOrdinaryContact D z 1 j U l) := by
    apply Summable.of_enorm
    exact (hBound.trans_lt (by finiteness)).ne
  have hScale : finiteWindowGroupedPlaneOrdinaryContact D z ζ j U l =
      fun p => ζ⁻¹ ^ (nativePositionLocalWordLabels.degree 0 l / 2) *
        finiteWindowGroupedPlaneOrdinaryContact D z 1 j U l p := by
    funext p
    exact nativePositionContactAmplitude_eq_rescale _ _ _ ζ _ l
  rw [hScale]
  exact hAll.mul_left _

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
