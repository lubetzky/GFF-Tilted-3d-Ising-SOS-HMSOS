-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneContactSymmetry
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedPureSeed
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedWindingInput
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneContactForcing
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedQuarticForcing
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneSizeStep
import TiltedIsing.Impl.RG.SelectedFiniteWindowPlaneContactSummability
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryStateKinetic

/-! # The signed endpoint before the next stopped auxiliary step -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The actual reserved auxiliary rows determine the next ratio and the
single restored quartic before a price for that quartic is needed.
The ratio bound uses the incoming plane mass. -/
theorem selectedStagedSignedEndpoint_of_auxiliaryState
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, ∃ T : ℝ≥0∞, 1 ≤ Γ ∧ 0 < κ₀ ∧ T < ⊤ ∧
    ∀ κ ρ : ℝ, 0 < κ → κ < κ₀ → 16*Real.sqrt Γ ≤ ρ →
      ∃ ε > (0 : ℝ), ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ' ρplus L : ℝ)
        (hL : 0 < L) (M j : ℕ) (t x : ℝ≥0∞)
        (u : ℝ → ∀ p : SectorWord 0, VM p.1 0) (v : ∀ p : SectorWord 0, VM p.1 0),
        let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
        let z := zAt w g j
        let z' := zAt w g (j+1)
        let U := finiteWindowOrdinaryAsPlaneWords v
        let R := stagedScale j
        let B (lab : NativePositionLocalLabel 0) := ∑' p,
          finiteWindowGroupedPlaneOrdinaryContact w.D z (1+z') j U lab p
        let atom (lab : NativePositionLocalLabel 0) := B lab - finiteWindowKineticContacts z' 0 lab
        let q := ((packet7C3Parameters w.D).sqrtDisc : ℂ)^2 * atom (.inr nativePositionLocalQuarticColors)
        1 ≤ L → κ < κ' → κ' ≤ κ₀ → ρ ≤ ρplus → t ≤ ENNReal.ofReal ε →
        T*(2*t) ≤ 1/2 → x ≤ t → x ≤ 1 → ‖z‖ < 1/4 →
        StagedOrdinaryAuxiliaryState w g κ ρ ρplus j t u v →
        (∀ᶠ B : ℝ in atTop, scalarPart (ordinary w g j B) = 0) →
        nativeJetPlaneFamilyMass (fun p : SectorWord 0 => p.1) κ' ρ R R
          (fun p => selectedPlaneDirections ∘ p.2.1) v ≤ x →
        (∀ p : SectorWord 0, p.1 = 0 → v p = 0) →
        (∀ p : SectorWord 0, PlaneFlavourNeutral w.D (Prod.fst ∘ p.2.1) ∨ v p = 0) →
        VacLog w g j ∧ P267Step w g j ∧
        Tendsto (fun B : ℝ => nativeKineticTestTwo (packet7InitialRadius w.D) B (ordinary w g (j+1) B))
          atTop (𝓝 (∑' p, finiteWindowGroupedKineticPlaneRead w.D z j U p)) ∧
        ‖z'‖ ≤ 1/201 ∧ ‖(1+z')⁻¹‖ ≤ 201/200 ∧ ‖z'‖ₑ ≤ C*x ∧
        (∀ lab, Summable (finiteWindowGroupedPlaneOrdinaryContact w.D z (1+z') j U lab)) ∧
        (∀ lab, Summable (finiteWindowGroupedPlaneOrdinaryContact w.D z 1 j U lab)) ∧
        atom = nativePositionPrescribedQuarticContacts w.D q 0 := by
  obtain ⟨ΓK,κK,hΓK,hκK,HK⟩ := selectedAuxiliaryState_kineticStep_and_cutLimits_of_smallMass P
  obtain ⟨θS,ΓS,κS,_,hΓS,hκS,HS⟩ := selectedStagedPlaneContacts_symmetries_of_auxiliaryState P
  obtain ⟨BM,ΓM,κM,CM,_,hΓM,hκM,hCM,HM⟩ := finiteWindowStagedPlaneCut_mass_le_of_incomingMass P
  obtain ⟨κN,hκN,HN⟩ := selected_auxiliaryPlaneCuts_neutral_or_zero_of_weightedWords P
  let TM := ENNReal.ofReal (2*(BM/ΓM))
  let T := max (ENNReal.ofReal θS) TM
  let Γ := max ΓK (max ΓS ΓM)
  let κ₀ := min κK (min κS (min κM κN))
  refine ⟨Γ,κ₀,T,hΓK.trans (le_max_left ..),lt_min hκK (lt_min hκS (lt_min hκM hκN)),
    max_lt_iff.mpr ⟨ENNReal.ofReal_lt_top,ENNReal.ofReal_lt_top⟩,?_⟩
  intro κ ρ hκ hκ₀ hρ
  have hρΓ (G : ℝ) (hG : G ≤ Γ) : 16*Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hρ
  have hρpos := (mul_pos (by norm_num : (0 : ℝ) < 16)
    (Real.sqrt_pos.mpr (zero_lt_one.trans_le hΓK))).trans_le (hρΓ ΓK (le_max_left ..))
  obtain ⟨ε,hε,HK⟩ := HK κ hκ (hκ₀.le.trans (min_le_left ..))
  let a := ρ/2
  let C := (24 * ENNReal.ofReal ((a^4)⁻¹) + 72 * ENNReal.ofReal ((a^2)⁻¹)) * (2+4*CM*TM)
  have hTM : TM < ⊤ := ENNReal.ofReal_lt_top
  have hC : C < ⊤ := by dsimp only [C]; finiteness
  refine ⟨ε,hε,C,hC,?_⟩
  intro i g κ' ρplus L hL M j t x u v w z z' U R B atom q hLarge hκκ' hκ' hρplus ht hSmall hxt
    hx₁ hz hState hZero hMass hZeroPlane hCharge
  have hx := hx₁.trans_lt (by norm_num : (1 : ℝ≥0∞) < ⊤)
  have ht' := ht.trans_lt ENNReal.ofReal_lt_top
  have hMassWork : nativeJetPlaneFamilyMass (fun p : SectorWord 0 => p.1) κ ρ R R
      (fun p => selectedPlaneDirections ∘ p.2.1) v ≤ x := by
    refine (ENNReal.tsum_le_tsum fun p => ?_).trans hMass
    by_cases hp : p.1 = 0
    · simp [hZeroPlane p hp]
    · have : Nonempty (Fin p.1 ⊕ Fin 0) := ⟨.inl ⟨0,Nat.pos_of_ne_zero hp⟩⟩
      exact mul_le_mul' le_rfl (lintegral_mono fun y =>
        referencePlanar_steinerWeight_mono_parameter κ' κ hκκ'.le (R • y))
  obtain ⟨hVac,hLimit,hGuard,hDiv,hCanonical,hP267,_⟩ :=
    HK i g ρ ρplus L hL M j t u v (hρΓ ΓK (le_max_left ..)) hρplus ht hz hState hZero
      (hMassWork.trans hxt)
  have hRoot := hρΓ ΓM ((le_max_right ..).trans (le_max_right ..))
  have hGram : ΓM ≤ (ρ/4)^2 := by
    rw [← Real.sq_sqrt (zero_le_one.trans hΓM)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) _
  have hκM' := hκ'.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have ha : 0 < a := half_pos hρpos
  have hHalf : (1/2 : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by simp [one_div]
  have hSmallM : TM*(2*x) ≤ (2 : ℝ≥0∞)⁻¹ := by
    rw [← hHalf]
    exact (mul_le_mul' (le_max_right ..) (mul_le_mul' le_rfl hxt)).trans hSmall
  have hCut := HM i z κ' a ρ j v x (hκ.trans hκκ').le hκM' hz ha hρpos
    (by dsimp [a]; linarith) hGram (by dsimp [a]; linarith) hx hSmallM hMass
  have hxMul : x*x ≤ x := (mul_le_mul' (le_refl x) hx₁).trans_eq (mul_one x)
  have hCutLinear := hCut.trans (show 2*x+CM*TM*(2*x)^2 ≤ (2+4*CM*TM)*x by
    calc
      2*x+CM*TM*(2*x)^2 = 2*x+(4*CM*TM)*(x*x) := by ring
      _ ≤ 2*x+(4*CM*TM)*x := add_le_add le_rfl
        (mul_le_mul' le_rfl hxMul)
      _ = (2+4*CM*TM)*x := by ring)
  have hCutFin := hCutLinear.trans_lt
    (show (2+4*CM*TM)*x < ⊤ by finiteness)
  have hPrice := finiteWindowStagedRatio_enorm_le_of_pretrimMass_and_kineticLimit
    w g j κ' a (hκ.trans hκκ') ha U hCutFin hLimit
  have hRatio : ‖z'‖ₑ ≤ C*x :=
    hPrice.trans ((mul_le_mul' le_rfl hCutLinear).trans_eq (by dsimp [C]; ring))
  have hκS' := hκ'.trans ((min_le_right ..).trans (min_le_left ..))
  obtain ⟨hBare,hTurn,hReflect⟩ := HS i g κ κ' ρ ρplus L hL M j t u v hLarge hκ hκκ' hκS'
    (hρΓ ΓS ((le_max_left ..).trans (le_max_right ..))) hρplus hz ht'
    ((mul_le_mul' (le_max_left ..) le_rfl).trans hSmall) hState (hMass.trans hxt) hZero hVac
  have hκN' := hκ'.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
  obtain ⟨hWord,_⟩ := ordinaryPlaneWordMass_activity_le κ' ρ hρpos j v x hx hMass
  have hCutCharge := HN i g L hL M j κ' (hκ.trans hκκ').le hκN' U hz.le
    (fun p => hCharge ⟨p.1.val,p.2,Fin.elim0⟩) (fun p => hWord ⟨p.1.val,0,p.2,Fin.elim0⟩)
  exact ⟨hVac,hP267,hLimit,hGuard,hDiv,hRatio,
    finiteWindowGroupedPlaneOrdinaryContact_summable_of_pretrimMass w.D z (1+z') j κ' a
      (hκ.trans hκκ') ha U hCutFin,
    finiteWindowGroupedPlaneOrdinaryContact_summable_of_pretrimMass w.D z 1 j κ' a
      (hκ.trans hκκ') ha U hCutFin,
    finiteWindowStagedPlaneContacts_eq_quartic_of_cancellation w g j U q hCutCharge
      hBare hCanonical hTurn hReflect rfl⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
