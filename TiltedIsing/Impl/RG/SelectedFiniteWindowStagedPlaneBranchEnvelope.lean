-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneTrim
public import TiltedIsing.Impl.RG.FiniteWindowStagedSeminorm
import TiltedIsing.Impl.RG.SelectedFiniteWindowPlanePretrimPrice
import TiltedIsing.Impl.RG.SelectedFiniteWindowUncontractedPrice
import TiltedIsing.Impl.Reference.PlaneLabelMassPlane
import all TiltedIsing.Impl.RG.RouteBReferenceReceivingNativeMass
import all TiltedIsing.Impl.Reference.PositionPlaneTrimFamily

/-! # A common envelope for the moving grouped plane Taylor branches -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

private theorem planeTrimBranch_mass_le_of_pretrimPrice
    {f : ℕ} {dirs : Fin f → List (Fin 2)} (hf : 0 < f) (he : Even f)
    (trim : NativePositionTrim f 0 dirs) (b : trim.Branch)
    (κ ρ r a : ℝ) (hκ : 0 < κ) (hρ : 0 ≤ ρ) (hr : 0 < r) (ζ : ℂ)
    (ha : ρ*Real.sqrt (‖ζ⁻¹‖/2) ≤ a) (U : VM f 0) (hU : IsFiniteMeasure U.variation) :
    nativePositionPlaneLabelMass κ ρ (r/2) (trim.directions b)
      ((ζ⁻¹^(f/2)) • trim.measure nativePositionTrimGeometryP U b) ≤
        (32*ENNReal.ofReal (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2)) *
          nativePositionPlaneLabelMass κ a r dirs U := by
  let F : Unit → ℕ := fun _ => f
  let d : ∀ i : Unit, Fin (F i) → List (Fin 2) := fun _ => dirs
  let T : ∀ i : Unit, NativePositionTrim (F i) 0 (d i) := fun _ => trim
  let U' : ∀ i : Unit, VM (F i) 0 := fun _ => U
  let a₀ := ρ*Real.sqrt (‖ζ⁻¹‖/2)
  have ha₀ : 0 ≤ a₀ := mul_nonneg hρ (Real.sqrt_nonneg _)
  have hMass := nativePositionTrimFamily_plane_mass_le_of_pretrimWeight T (fun _ => hf)
    (fun _ => he) κ ρ r hκ hρ hr ζ U' (fun _ => hU)
  have hBound := hMass.trans (mul_le_mul' le_rfl (planeFamilyMass_mono_degreePrice F d U' ha₀ ha hr))
  have h₀ := ENNReal.le_tsum (f := fun c : NativePositionTrimFamilyLabel T =>
    nativePositionPlaneLabelMass κ ρ (r/2) ((T c.1).directions c.2)
      (nativePositionTrimFamily T nativePositionTrimGeometryP ζ U' c)) ⟨(),b⟩
  have hResult := h₀.trans hBound
  simpa only [F,d,T,U',nativePositionTrimFamily,nativeJetPlaneFamilyMass,tsum_fintype,Finset.univ_unique,Finset.sum_singleton,
    nativePositionPlaneLabelMass] using hResult

/-- One price on the incoming words pays a common summable price on all
grouped plane Taylor branches. The branch price precedes the incoming
and outgoing ratios, so it can dominate the UV sequence and its limit. -/
theorem selectedStagedPlaneBranchEnvelope_of_wordPrice
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (κ a A ρ : ℝ) (j : ℕ)
      (M : PlaneInputIndex → ℝ≥0∞),
      let D := packet7C3SelectedChart P i
      let R := stagedScale j
      let I := Σ r, FiniteWindowGroupedCutIndex r
      let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
      let d (p : I) := (K p).directions (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
      let trim (p : I) := (K p).trim (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
        (nativePositionSourceDegree_le 0)
      let x := ∑' q, envelopeActivity A 1 j M q
      0 < κ → κ ≤ κ₀ → 0 < a → 0 < A → 0 ≤ ρ → a+A/4 ≤ A →
      Γ ≤ (A/4)^2 → a+4*Real.sqrt Γ ≤ A → (∀ q, M q < ⊤) → x < ⊤ →
      ENNReal.ofReal (2*(B/Γ))*(2*x) ≤ (2 : ℝ≥0∞)⁻¹ →
      ∃ E : NativePositionTrimFamilyLabel trim → ℝ≥0∞, (∑' b, E b) < ⊤ ∧
        ∀ (z ζ : ℂ) (U : SelectedPlaneWords), ‖z‖ < 1/4 → ρ*Real.sqrt (‖ζ⁻¹‖/2) ≤ a →
        (∀ (r : ℕ) (p : FiniteWindowGroupedCutIndex r) k,
          (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U (p.1 k).1.val 0 (p.1 k).2 Fin.elim0).variation) ≤
            M (finiteWindowAllocatedInputIndex Fin.elim0 Fin.elim0 k (p.1 k))) →
        ∀ b : NativePositionTrimFamilyLabel trim,
          let Y (p : I) := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) U p.2
          nativePositionPlaneLabelMass κ ρ (R/2) ((trim b.1).directions b.2)
            (nativePositionTrimFamily trim nativePositionTrimGeometryP ζ Y b) ≤ E b := by
  obtain ⟨B,Γ,κ₀,hB,hΓ,hκ₀,H⟩ := finiteWindowGroupedOrdinaryCut_planeLabelMass_le_of_wordPrice P
  obtain ⟨C,hC,HS⟩ := finiteWindowGroupedOrdinaryCutPrice_series_le_of_quarterReserve
  refine ⟨B,Γ,κ₀,hB,hΓ,hκ₀,?_⟩
  intro i κ a A ρ j M D R I K d trim x hκ hκcap ha hA hρ hDegree hGram hConn hM hx hSmall
  let e (p : I) := finiteWindowGroupedRetainedPrice j a B Γ M Fin.elim0 Fin.elim0 p.2.1 p.2.2
  let c : ℝ≥0∞ := 32*ENNReal.ofReal (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2)
  let E (b : NativePositionTrimFamilyLabel trim) := c*e b.1
  have hc : c < ⊤ := ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top
  have hSum := HS j a A B Γ ha.le hA hB.le hΓ hDegree hGram hConn M hSmall
  have hSumFin : (∑' p, e p) < ⊤ := hSum.trans_lt (by finiteness)
  have hFinite (p : I) : e p < ⊤ := (ENNReal.le_tsum (f := e) p).trans_lt hSumFin
  refine ⟨E,?_,?_⟩
  · rw [ENNReal.tsum_sigma']
    refine (ENNReal.tsum_le_tsum fun p => ?_).trans_lt
      (show (∑' p, (8*c)*e p) < ⊤ by rw [ENNReal.tsum_mul_left]; finiteness)
    rw [tsum_fintype]
    simp only [E,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    have hCard : (Fintype.card (trim p).Branch : ℝ≥0∞) ≤ 8 := by
      exact_mod_cast positionTrim_branch_count (trim p)
    simp only [mul_assoc]
    exact mul_le_mul' hCard le_rfl
  · intro z ζ U hz hζ hWord b Y
    have hRow := H i z κ a j hκ.le hκcap hz ha U M hM hWord b.1
    have hr := stagedScale_pos j
    let Z := Y b.1
    change nativePositionPlaneLabelMass κ a R (d b.1) Z ≤ e b.1 at hRow
    have hFin : IsFiniteMeasure Z.variation := by
      have hFamily : nativeJetPlaneFamilyMass (fun _ : Unit => (K b.1).degree) κ a R R
          (fun _ => d b.1) (fun _ => Z) < ⊤ := by
        simpa only [nativeJetPlaneFamilyMass,tsum_fintype,Finset.univ_unique,Finset.sum_singleton,nativePositionPlaneLabelMass] using
          hRow.trans_lt (hFinite b.1)
      exact isFiniteMeasure_variation_of_planeFamilyMass_lt_top (fun _ : Unit => (K b.1).degree)
        (fun _ => (K b.1).degree_pos) κ a R R hκ.le ha hr (fun _ => d b.1)
        (fun _ => Z) hFamily ()
    exact (planeTrimBranch_mass_le_of_pretrimPrice (K b.1).degree_pos (K b.1).degree_even
      (trim b.1) b.2 κ ρ R a hκ hρ hr ζ hζ Z hFin).trans (mul_le_mul' le_rfl hRow)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
