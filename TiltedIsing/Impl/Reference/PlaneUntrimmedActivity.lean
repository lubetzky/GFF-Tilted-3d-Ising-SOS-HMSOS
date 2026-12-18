-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneUntrimmedIntegration
public import TiltedIsing.Impl.Reference.PlaneSlotConstSelected
import TiltedIsing.Impl.Reference.PlaneTrimMassFromSource
import Mathlib.Tactic

/-! # Size and flavour data for the untrimmed ordinary shell at a selected chart -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters
  TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The ordinary activity guard supplies the two size inputs and the history integrability
required for the canonical symbol identity at the selected chart. -/
theorem selectedPositionOrdinaryUntrimmed_sizeData_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let r := 2 * infraredScale D.shell j
      ‖nativeStepRatio D g j‖ ≤ 1 / 2 →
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
        (nativePositionOrdinaryWickCoefficient D g j dirs U) r ∧
      ∀ m order (root : Fin (order+1)) (factor : ℂ),
        PlaneHintAt P i j f col dirs U g m order root factor := by
  obtain ⟨θ, Γ, κm, hθ, hΓ, hκm, hMass⟩ := selectedPositionOrdinaryWickCoefficient_mass_lt_top P
  obtain ⟨κh, hκh, hHint⟩ := planeHintAt_of_spatialMass P
  refine ⟨θ, Γ, min κm κh, hθ, hΓ, lt_min hκm hκh, ?_⟩
  intro i g j D R r hz κ hκ hcap I f col dirs U hpos heven hdirs a A ha hA hu hGram E hE hsmall
  have ha' : 0 < a := (planeRhoFloor_pos support).trans_le ha
  have haA : a ≤ A := le_trans (le_add_of_nonneg_right (by positivity)) hA
  have hA' : 0 < A := ha'.trans_le haA
  have hR : 0 < R := by dsimp [R]; positivity
  have hIncoming := planeLabelSizeData_of_inputMass D f dirs U j hκ hA' hpos hdirs hE.ne
    (planeSlotConst_selected_sq_le P i (ha.trans haA))
  have hOutgoing := hMass i g j hz κ hκ (hcap.trans (min_le_left ..)) f col dirs U
    hpos heven hdirs a A ha' hA' hA hu hGram hE hsmall
  have hWick := planeLabelSizeData_of_inputMass D _ _ _ j hκ ha'
    (fun x : NativePositionOrdinaryWickIndex f col => x.2.val.degree_pos)
    (fun x k => hdirs _ _) hOutgoing.ne (planeSlotConst_selected_sq_le P i ha)
  letI : ∀ l, IsFiniteMeasure (U l).variation := hIncoming.1
  exact ⟨hIncoming, hWick,
    hHint i g j hz κ hκ (hcap.trans (min_le_right ..)) f col dirs U hpos hdirs
      (scaledSteinerMass_lt_top_of_planeFamilyMass f dirs U κ A R R hκ hA' hR hpos hE.ne)⟩

/-- The untrimmed ordinary Wick expansion preserves flavour neutrality. A tuple with
a vanishing block gives the zero measure, and a neutral tuple has no charged output. -/
theorem nativePositionOrdinaryUntrimmed_neutral_of_historyMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights × DressedSourceParameter s.val b)
    (g : ℂ) (j : ℕ) {I : Type*} (f : I → ℕ) (col : ∀ l, Fin (f l) → Bool × Bool)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [hfin : ∀ l, IsFiniteMeasure (U l).variation] :
    let D := packet7C3SelectedChart P i
    ‖nativeStepRatio D g j‖ ≤ 1 / 2 →
    (∀ l, PlaneFlavourNeutral D (col l) ∨ U l = 0) →
    (∀ m r factor, PlaneHintAt P i j f col dirs U g m r (0 : Fin (r+1)) factor) →
    ∀ l, PlaneFlavourNeutral D (nativePositionOrdinaryUntrimmedColors f col l) ∨
      nativePositionOrdinaryUntrimmedRows f col D g j dirs U l = 0 := by
  classical
  intro D hz hNeutral hint l
  cases l with
  | inl l => exact hNeutral l
  | inr x =>
    rcases x with ⟨⟨r, p⟩, ⟨K, hK⟩⟩
    letI (v : Fin (r+1)) : IsFiniteMeasure (U (p v)).variation := hfin (p v)
    change PlaneFlavourNeutral D K.colors ∨
      K.coefficient (nativePositionShellGeometryP D g j) 0 (fun v => dirs (p v))
        (noSource r) (fun v => U (p v)) (fun _ => 1) ((r+1 : ℕ) : ℂ)⁻¹ = 0
    by_cases hBlocks : ∀ v, PlaneFlavourNeutral D (col (p v))
    · by_cases hOut : PlaneFlavourNeutral D K.colors
      · exact Or.inl hOut
      · right
        refine K.coefficient_eq_zero_of_not_neutral D g j hz 0 (fun v => dirs (p v))
          (noSource r) (fun v => U (p v)) (fun _ => 1) ((r+1 : ℕ) : ℂ)⁻¹ hBlocks hOut ?_
        have hd := K.degree_pos
        obtain ⟨k, hk⟩ := K.degree_even
        have hDegree : K.degree = K.degree - 2 + 2 := by omega
        exact hint (K.degree-2) r _ p hBlocks K hDegree
    · push_neg at hBlocks
      obtain ⟨v, hv⟩ := hBlocks
      exact Or.inr (K.coefficient_eq_zero_of_exists_zero D g j 0 (fun v => dirs (p v))
        (noSource r) (fun v => U (p v)) (fun _ => 1) ((r+1 : ℕ) : ℂ)⁻¹ v
        ((hNeutral (p v)).resolve_left hv))

end TiltedIsing.Impl.Reference.Packet7R1
