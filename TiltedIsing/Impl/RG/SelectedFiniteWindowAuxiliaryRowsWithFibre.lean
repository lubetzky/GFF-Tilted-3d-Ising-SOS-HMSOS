-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryInductionStep
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRowsAtSuccessor
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRowsAtIrrelevant
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRowsAtRawPrice
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRowsAtVacuum

/-! # Prepared rows with their signed successor fibres -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The fixed-budget successor retains the signed grouping witness
returned by the prepared-row reconstruction. Consequently the auxiliary
winding comparison applies to the very same prepared table. -/
theorem rowsAt_succ_with_stagedFibre_of_fixedBudget_and_contacts
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ κ ρmin : ℝ, 0 < κ → κ ≤ κ₀ → ∃ ρ ε : ℝ, 0 < ρ ∧ ρmin ≤ ρ ∧ 0 < ε ∧
    ∀ (m : ℝ), 0 ≤ m → m ≤ ε →
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g L S : ℝ)
      (hL : 0 < L) (hS : 0 < S) (N j : ℕ) (v : ∀ y : SectorWord 0, VM y.1 0),
      let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
      let T := packet7InitialRadius w.D/2*S
      let R := ((2 : ℝ)^j)⁻¹
      let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
      let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) hS
      letI : Fact (0 < T) := ⟨hT⟩
      letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
      letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
      let z := zAt w g j
      let z' := zAt w g (j+1)
      let U := finiteWindowOrdinaryAsPlaneWords v
      let B := ENNReal.ofReal (m/2)
      let I := Σ r, FiniteWindowGroupedCutIndex r
      let K (k : I) := finiteWindowGroupedCut k.2.1 k.2.2
      let trim (k : I) := (K k).trim (fun l => selectedPlaneDirections ∘ (k.2.1 l).2)
        (nativePositionSourceDegree_le 0)
      let ν (k : I) := finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio w.D z j S) U k.2
      let A (l : NativePositionLocalLabel 0) :=
        (∑' k, nativePositionContactAmplitude (trim k) (nativePositionTrimGeometryT T R hR)
          (K k).colors (1+z') (ν k) l) - finiteWindowKineticContacts z' 0 l
      let labels := nativePositionLocalWordLabels
      1 ≤ L → ‖z‖ ≤ 1/2 → 1 ≤ R*S → 1 < R*T → ‖(1+z')⁻¹‖ ≤ 201/200 →
      RowsAt w g κ ρ j S hS B B v → scalarPart (ordinary w g j S) = 0 →
      nativeJetFamilyMass (m := 0) (labels.degree 0) T κ ρ (R/2) (R/2) (labels.directions 0)
        (fun l => VectorMeasure.dirac 0 (A l)) ≤ B →
      (∃ v', RowsAt w g κ ρ (j+1) S hS B B v' ∧ StagedOrdinaryAuxiliaryStep w g S hS j v v') ∧
        scalarPart (step w S j z (ordinary w g j S)) ≠ 0 ∧
        scalarPart (ordinary w g (j+1) S) = 0 := by
  obtain ⟨κi,hκi,hIrr⟩ := rowsAt_irrelevantBranches_le_of_fixedBudget P
  obtain ⟨br,Γr,κr,C,hbr,hΓr,hκr,hC,hRaw⟩ :=
    selectedFiniteWindowOrdinaryCutAt_mass_le_of_wordPrice P
  obtain ⟨Γv,θv,hΓv,hθv,hVac⟩ := rowsAt_vacuumLog_of_small_mass P
  let θr := 2*(br/Γr)
  have hθr : 0 ≤ θr := by dsimp only [θr]; positivity
  refine ⟨min κi κr,lt_min hκi hκr,?_⟩
  intro κ ρmin hκ hκCap
  let ρ₀ := max ρmin (max (16*Real.sqrt Γr) (16*Real.sqrt Γv))
  obtain ⟨ρ,e,hρ,hρ₀,he,hStep⟩ := hIrr κ ρ₀ hκ (hκCap.trans (min_le_left ..))
  let ε := min e (1/(4*(1+θr+θv)))
  have hε : 0 < ε := lt_min he (by positivity)
  refine ⟨ρ,ε,hρ,(le_max_left ..).trans hρ₀,hε,?_⟩
  intro m hm hmε i g L S hL hS N j v w T R hR hT z z' U B I K trim ν A labels
    hLarge hz hSide hSize hζ hv hScalar hLocal
  have hRT : 0 < ((2 : ℝ)^j)⁻¹*(packet7InitialRadius w.D/2*S) := mul_pos hR hT
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < R*T) := ⟨hRT⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  have hB : B < ⊤ := ENNReal.ofReal_lt_top
  have hBB : B+B < ⊤ := ENNReal.add_lt_top.mpr ⟨hB,hB⟩
  have hCap : B+B = ENNReal.ofReal m := by
    dsimp only [B]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  have hmSmall : m*(4*(1+θr+θv)) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 4*(1+θr+θv))).mp (hmε.trans (min_le_right ..))
  have hTwo : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have hHalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1/2) := by
    rw [hTwo, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, one_div]
  have hSmallV : ENNReal.ofReal θv*(B+B) ≤ 2⁻¹ := by
    rw [hCap,hHalf,← ENNReal.ofReal_mul hθv.le]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [hm,hmSmall,mul_nonneg hm hθr,mul_nonneg hm hθv.le]
  have hSmallR : ENNReal.ofReal θr*(2*(B+B)) ≤ 2⁻¹ := by
    rw [hCap,hHalf,hTwo,← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul hθr]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [hm,hmSmall,mul_nonneg hm hθr,mul_nonneg hm hθv.le]
  have hρr : 16*Real.sqrt Γr ≤ ρ := (le_max_left ..).trans ((le_max_right ..).trans hρ₀)
  have hρv : 16*Real.sqrt Γv ≤ ρ := (le_max_right ..).trans ((le_max_right ..).trans hρ₀)
  have hGram : Γr ≤ (ρ/2)^2 := by
    rw [← Real.sq_sqrt (zero_le_one.trans hΓr)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg Γr) (by linarith [Real.sqrt_nonneg Γr]) _
  obtain ⟨hM,hAct⟩ := rowsAt_wordMass_activity_le w g κ ρ S hρ hS j B B hBB v hv
  have hWord : ∀ q, torusReceivingWordMass T κ j U q ≤ WordMassAt w κ j S hS v q := fun _ => le_rfl
  have h := hRaw i g L hL N S hS κ (ρ/2) ρ j hκ.le (hκCap.trans (min_le_right ..))
    hz hSide (half_pos hρ).le hρ le_rfl hGram (by linarith [Real.sqrt_nonneg Γr])
    U (WordMassAt w κ j S hS v) hM hWord
    ((mul_le_mul' le_rfl (mul_le_mul' le_rfl hAct)).trans hSmallR)
  have hRawFin := h.2.trans_lt (ENNReal.add_lt_top.mpr ⟨hAct.trans_lt hBB,
    ENNReal.mul_lt_top (ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top)
      (ENNReal.pow_lt_top (ENNReal.mul_lt_top (by norm_num) (hAct.trans_lt hBB)))⟩)
  obtain ⟨hLog,hVac',hScalar'⟩ := hVac i g κ ρ L S hL hS N j B B v hκ.le hρv hSide hz
    hBB hSmallV hv hScalar
  have hBranch := hStep m hm (hmε.trans (min_le_left ..)) i g L S hL hS N j v hz hSide hSize hζ hv
  have hFin (p : SelectedScalarInputWord) : IsFiniteMeasure (U p.1.val 0 p.2 Fin.elim0).variation := by
    letI : Nonempty (Slots p.1.val 0) := ⟨.inl ⟨0,p.1.property.2⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le (R*T) κ hκ.le (R • x)).trans_lt
      ((hWord ⟨p.1.val,0,p.2,Fin.elim0⟩).trans_lt (hM _))
  obtain ⟨v',hRows,hFibre⟩ :=
    rowsAt_succ_of_cutMass_and_contacts w hLarge g S hS j κ ρ (ρ/2) hκ hρ (half_pos hρ)
      U hFin B B hB hB hv.2.2.2.2 hScalar hLog hRawFin hBranch hLocal
  exact ⟨⟨v',hRows,hFibre⟩,hVac',hScalar'⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
