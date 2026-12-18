-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryIncomingWordPrice
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryPreparedRawWeight
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRawSeriesBudget
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedOrdinaryBranchBound
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedVacuumGuard

/-! # The ordinary prepared successor at reserved degree weights -/

public section

open MeasureTheory
open scoped ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The raw cut series uses half the propagated degree weight. The
irrelevant bound is computed at the propagated weight, and absolute
ordinary vacuum orders give the outgoing vacuum guard on the same step. -/
theorem selectedFiniteWindowOrdinaryPreparedRows_succ_of_reservedInput_and_contacts
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ (θ Γ κ₀ : ℝ) (C : ℝ≥0∞), 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ C < ⊤ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
      (L : ℝ) (hL : 0 < L) (N : ℕ) (κ ρ : ℝ)
      (J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
      (B A B' A' : ℝ≥0∞) (v : ∀ y : SectorWord 0, VM y.1 0),
      let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
      let c := packet7InitialRadius w.D
      let R := ((2 : ℝ)^j)⁻¹
      let T := c/2*L
      let Q := packet7C3Parameters w.D
      let z := zAt w g j
      let z' := zAt w g (j+1)
      let V := packet9PilotAmplitudeHistory w g J 0
      let X := gmt20NativeShellInput Q c L z (logNormalized (V j))
      let labels := nativePositionLocalWordLabels
      0 < κ → κ ≤ κ₀ → 0 < ρ → 16 * Real.sqrt Γ ≤ ρ →
      ‖z‖ ≤ 1/2 → 1 ≤ R*L → 1 < R*T → ‖(1+z')⁻¹‖ ≤ 201/200 →
      B < ⊤ → A < ⊤ → B' < ⊤ → A' < ⊤ →
      irModes c L ⊆ irModes (gmt20NativeUVRadius N) L →
      FiniteWindowOrdinaryPreparedRows w g J κ ρ j B A v →
      scalarPart (V j) ≠ 0 →
      Summable (fun n => ‖scalarPart (stepLogCoefficient (Q.shellCovariance c L j z) (substitute X) n)‖) →
      ENNReal.ofReal θ * (2 * (B+A)) ≤ (2 : ℝ≥0∞)⁻¹ →
      (51/100 : ℝ≥0∞) * B + 32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) *
        (ENNReal.ofReal (16*Γ/ρ^2) * (B+A) + C * ENNReal.ofReal θ * (2 * (B+A))^2) ≤ B' →
      nativeJetFamilyMassAt (m := 0) (labels.degree 0) T κ ρ (R/2) (R/2) (labels.directions 0)
        (fun l => VectorMeasure.dirac 0
          (finiteWindowGroupedOrdinaryRestoredAmplitude w g j (finiteWindowOrdinaryAsPlaneWords v) l -
            finiteWindowKineticContacts z' 0 l)) ≤ A' →
      ∃ v', FiniteWindowOrdinaryPreparedRows w g J κ ρ (j+1) B' A' v' ∧
        scalarPart (V (j+1)) ≠ 0 := by
  classical
  obtain ⟨θr,Γr,κr,hθr,hΓr,hκr,hRaw⟩ :=
    selectedFiniteWindowOrdinaryRawSeries_mass_lt_top_of_preparedRows P
  obtain ⟨θb,Γb,κb,C,hθb,hΓb,hκb,hC,hBranch⟩ :=
    selectedFiniteWindowOrdinaryTrimBranchMass_le_of_preparedRows P
  let θ := max θr θb
  let Γ := max Γr Γb
  have hθ : 0 < θ := hθr.trans_le (le_max_left θr θb)
  have hΓ : 1 ≤ Γ := hΓr.trans (le_max_left Γr Γb)
  refine ⟨θ,Γ,min κr κb,C,hθ,hΓ,lt_min hκr hκb,hC,?_⟩
  intro i g j L hL N κ ρ J B A B' A' v w c R T Q z z' V X labels
    hκ hCap hρ hReserve hz hSize hRT hDiv hB hA hB' hA' hModes hv hVac hLog hSmall hBudget hContact
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) hL
  have hRT' : 0 < R*T := mul_pos hR hT
  have hHalf : 0 < (R/2)*T := mul_pos (half_pos hR) hT
  let : Fact (0 < T) := ⟨hT⟩
  let : Fact (0 < R*T) := ⟨hRT'⟩
  let : Fact (0 < (R/2)*T) := ⟨hHalf⟩
  let U := finiteWindowOrdinaryAsPlaneWords v
  have hρr : 16 * Real.sqrt Γr ≤ ρ := by
    have h := Real.sqrt_le_sqrt (le_max_left Γr Γb)
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans hReserve
  have hρb : 16 * Real.sqrt Γb ≤ ρ := by
    have h := Real.sqrt_le_sqrt (le_max_right Γr Γb)
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans hReserve
  have hθr' : ENNReal.ofReal θr ≤ ENNReal.ofReal θ := ENNReal.ofReal_le_ofReal (le_max_left ..)
  have hθb' : ENNReal.ofReal θb ≤ ENNReal.ofReal θ := ENNReal.ofReal_le_ofReal (le_max_right ..)
  have hRawMass := hRaw i g j L hL N κ ρ J B A v hκ.le (hCap.trans (min_le_left _ _)) hρ hρr
    hz hSize hB hA hv ((mul_le_mul' hθr' le_rfl).trans hSmall)
  let cutMass (r : ℕ) := finiteWindowGroupedCutMass (r := r) w g j κ (ρ/2) R R U Fin.elim0 Fin.elim0
  have hPer (r : ℕ) : cutMass r < ⊤ :=
    (ENNReal.le_tsum (f := cutMass) r).trans_lt hRawMass
  have hFin (r : ℕ) (p : FiniteWindowGroupedCutIndex r) :
      IsFiniteMeasure (finiteWindowGroupedCutMeasure w g j U Fin.elim0 Fin.elim0 p.1 p.2).variation := by
    apply isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ (ρ/2) R R hκ.le (half_pos hρ) hR
      (finiteWindowGroupedCut p.1 p.2).degree_pos _
    unfold cutMass finiteWindowGroupedCutMass nativeJetFamilyMass at hPer
    exact (ENNReal.le_tsum p).trans_lt (hPer r)
  have hBranchMass := hBranch i g j L hL N κ ρ J B A v hκ (hCap.trans (min_le_right _ _)) hρ hρb
    hz hSize hRT hDiv hB hA hv hFin ((mul_le_mul' hθb' le_rfl).trans hSmall)
  have hBranches : finiteWindowGroupedOrdinaryTrimBranchMass w g j κ ρ U ≤ B' := by
    refine hBranchMass.trans (le_trans ?_ hBudget)
    gcongr
    · exact le_max_right _ _
  have hNextVac : scalarPart (V (j+1)) ≠ 0 :=
    finiteWindowPreparedVacuum_ne_zero_succ_of_vacuumLog w g J 0 j hVac hLog
  have hHalfw : 0 < (R/2) * (packet7InitialRadius w.D/2*w.L) := hHalf
  have hMass : nativeJetFamilyMass (fun y : SectorWord 0 => y.1) T κ ρ R R
      (fun y => selectedPlaneDirections ∘ y.2.1) v < ⊤ := by
    have hBound := hv.1.trans_lt (ENNReal.add_lt_top.mpr ⟨hB,hA⟩)
    change nativeJetFamilyMassAt (fun y : SectorWord 0 => y.1) T κ ρ R R
      (fun y => selectedPlaneDirections ∘ y.2.1) v < ⊤ at hBound
    rw [nativeJetFamilyMassAt, dif_pos hRT'] at hBound
    exact hBound
  have hIncoming (f : ℕ) (β : Fin f → SelectedPlaneLeg) (_ : Even f) (hf : 0 < f) :
      IsFiniteMeasure (U f 0 β Fin.elim0).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ R R hκ.le hρ hR hf
      (selectedPlaneDirections ∘ β) (v ⟨f,β,Fin.elim0⟩)
      ((ENNReal.le_tsum (f := fun y : SectorWord 0 => nativeJetMass T κ ρ R R
        (selectedPlaneDirections ∘ y.2.1) (v y)) ⟨f,β,Fin.elim0⟩).trans_lt hMass)
  obtain ⟨v',hTotal,hIrr,hLocal,hAtomic,hRead⟩ :=
    finiteWindowGroupedOrdinaryPrepared_of_splitMass_and_rawWeight w g j κ ρ (ρ/2)
      hκ hρ (half_pos hρ) U J hModes B' A' hB' hA' hVac hNextVac hLog hIncoming hv.2.2.2.2
      hRawMass (hDiv.trans (by norm_num)) hBranches
      (by rw [nativeJetFamilyMassAt, dif_pos hHalf] at hContact; exact hContact)
  have hScale : ((2 : ℝ)^(j+1))⁻¹ = R/2 := by rw [pow_succ, mul_inv, div_eq_mul_inv]
  refine ⟨v', ?_, hNextVac⟩
  unfold FiniteWindowOrdinaryPreparedRows
  simp only [hScale, R, nativeJetFamilyMassAt, dite_eq_left hHalfw]
  exact ⟨hTotal,hIrr,hLocal,hAtomic,hRead⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
