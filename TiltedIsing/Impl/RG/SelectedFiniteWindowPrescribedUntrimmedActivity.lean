-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedUntrimmedSymbol
import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedWickMass
public import TiltedIsing.Impl.Reference.PlaneSlotConstSelected
import TiltedIsing.Impl.Reference.PlaneTrimMassFromSource
import Mathlib.Tactic

/-! # Size and flavour data for the untrimmed ordinary shell at the prescribed incoming ratio -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters
  TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- Finite ordinary activity supplies the signed integration theorem with the incoming
and Wick size data and the placed history integrability at the same prescribed ratio. -/
theorem selectedPositionOrdinaryUntrimmedAtRatio_sizeData_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z : ℕ → ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let r := 2 * infraredScale D.shell j
      ‖nativeStepRatio D g j‖ ≤ 1 / 4 → ‖z j‖ ≤ 1 / 4 →
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {I : Type*} (f : I → ℕ) (col : ∀ l, Fin (f l) → Bool × Bool)
        (dirs : ∀ l, Fin (f l) → List (Fin 2))
        (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ),
      (∀ l, 0 < f l) → (∀ l, Even (f l)) → (∀ l k, (dirs l k).length ≤ 2) →
      ∀ a A : ℝ, planeRhoFloor support ≤ a → a + 4 * Real.sqrt Γ ≤ A →
        a + A/4 ≤ A → Γ ≤ (A/4)^2 →
      let E := nativeJetPlaneFamilyMass f κ A R R dirs U
      E < ⊤ → ENNReal.ofReal θ * E ≤ 1 / 2 →
      PlaneLabelSizeData D f dirs U r ∧
      PlaneLabelSizeData D (fun x : NativePositionOrdinaryWickIndex f col => x.2.val.degree)
        (fun x => x.2.val.directions (fun v => dirs (x.1.2 v)))
        (nativePositionOrdinaryWickCoefficientAtRatio D (z j) j dirs U) r ∧
      ∀ m order (root : Fin (order+1)) (factor : ℂ),
        PlaneHintAtRatio P i z j f col dirs U m order root factor := by
  obtain ⟨θ, Γ, κm, hθ, hΓ, hκm, hMass⟩ := selectedPositionOrdinaryWickCoefficientAtRatio_mass_lt_top P
  obtain ⟨κh, hκh, hHint⟩ := selectedPositionPlaneHistoryAtRatio_integrable P
  refine ⟨θ, Γ, min κm κh, hθ, hΓ, lt_min hκm hκh, ?_⟩
  intro i g j z D R r hg hz κ hκ hcap I f col dirs U hpos heven hdirs a A ha hA hu hGram E hE hsmall
  have ha' : 0 < a := (planeRhoFloor_pos support).trans_le ha
  have haA : a ≤ A := le_trans (le_add_of_nonneg_right (by positivity)) hA
  have hA' : 0 < A := ha'.trans_le haA
  have hR : 0 < R := by dsimp [R]; positivity
  have hIncoming := planeLabelSizeData_of_inputMass D f dirs U j hκ hA' hpos hdirs hE.ne
    (planeSlotConst_selected_sq_le P i (ha.trans haA))
  have hOutgoing := hMass i g j (z j) hg hz κ hκ (hcap.trans (min_le_left ..)) f col dirs U
    hpos heven hdirs a A ha' hA' hA hu hGram hE hsmall
  have hWick := planeLabelSizeData_of_inputMass D _ _ _ j hκ ha'
    (fun x : NativePositionOrdinaryWickIndex f col => x.2.val.degree_pos)
    (fun x k => hdirs _ _) hOutgoing.ne (planeSlotConst_selected_sq_le P i ha)
  let : ∀ l, IsFiniteMeasure (U l).variation := hIncoming.1
  refine ⟨hIncoming, hWick, ?_⟩
  intro m order root factor tuple _ K _ H
  exact hHint i g j (z j) hg hz κ hκ (hcap.trans (min_le_right ..)) K
    (fun v => dirs (tuple v)) (fun v => hdirs (tuple v)) (fun v => hpos (tuple v)) root
    (fun v => U (tuple v)) factor
    (fun v => scaledSteinerMass_lt_top_of_planeFamilyMass f dirs U κ A R R
      hκ hA' hR hpos hE.ne (tuple v)) H

/-- Each untrimmed row at the prescribed ratio is flavour neutral or vanishes.
A vanishing incoming block gives a zero Wick coefficient at every retained subset. -/
theorem nativePositionOrdinaryUntrimmedAtRatio_neutral_of_historyMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights × DressedSourceParameter s.val b)
    (z : ℕ → ℂ) (j : ℕ) {I : Fin 2 → Type*}
    (labels : NativePositionWordLabels I) (U : NativePositionWords labels)
    [hfin : ∀ l, IsFiniteMeasure (U 0 l).variation] :
    let D := packet7C3SelectedChart P i
    let F := nativePositionOrdinaryUntrimmedRowsAtGeometry labels
      (nativePositionShellGeometryPAtRatio D j (z j)) U
    let col := labels.colors 0
    ‖z j‖ ≤ 1/2 →
    (∀ l, PlaneFlavourNeutral D (col l) ∨ U 0 l = 0) →
    (∀ m r factor, PlaneHintAtRatio P i z j (labels.degree 0) col
      (labels.directions 0) (U 0) m r (0 : Fin (r+1)) factor) →
    ∀ l, PlaneFlavourNeutral D (nativePositionOrdinaryUntrimmedColors (labels.degree 0) col l) ∨
      F l = 0 := by
  classical
  intro D F col hz hNeutral hint l
  cases l with
  | inl l => exact hNeutral l
  | inr x =>
    rcases x with ⟨⟨r, p⟩, ⟨K, hK⟩⟩
    let dirs (v : Fin (r+1)) := labels.directions 0 (p v)
    let row (v : Fin (r+1)) := U 0 (p v)
    let : ∀ v : Fin (r+1), IsFiniteMeasure (row v).variation := fun v => hfin (p v)
    change PlaneFlavourNeutral D K.colors ∨
      K.coefficient (nativePositionShellGeometryPAtRatio D j (z j)) 0 dirs (noSource r) row
        (fun _ => 1) ((r+1 : ℕ) : ℂ)⁻¹ = 0
    rw [nativePositionOrdinaryCoefficient_eq_historyRowSum_atRatio]
    by_cases hBlocks : ∀ v, PlaneFlavourNeutral D (col (p v))
    · by_cases hOut : PlaneFlavourNeutral D K.colors
      · exact Or.inl hOut
      · right
        have hd := K.degree_pos
        obtain ⟨k, hk⟩ := K.degree_even
        have hDegree : K.degree = K.degree - 2 + 2 := by omega
        rw [K.planeHistoryRowSumAtRatio_eq_zero_of_not_neutral D (z j) j hz hBlocks hOut 0 dirs
          (noSource r) (.inl ⟨0, hd⟩) row 1 (hint (K.degree-2) r 1 p hBlocks K hDegree),
          smul_zero]
    · push Not at hBlocks
      obtain ⟨v, hv⟩ := hBlocks
      right
      rw [planeHistoryRowSumAtRatio_eq_zero_of_exists_zero _ _ _ _ _ _ _ _ _ _ _ _ _ v
        ((hNeutral (p v)).resolve_left hv), smul_zero]

end TiltedIsing.Impl.Reference.Packet7R1
