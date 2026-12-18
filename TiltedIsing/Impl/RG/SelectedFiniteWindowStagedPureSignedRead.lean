-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCap
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPureCutSymbol
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedGroupedQuarticRead
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneSizeStep
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticCancellation
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedWindingInput
import TiltedIsing.Impl.RG.CriticalFlowReferenceCausalMarks
import TiltedIsing.Impl.Reference.PlaneSlotConstSelected
import TiltedIsing.Impl.Reference.PlaneLabelMassPlane
import TiltedIsing.Impl.Reference.PlaneLocalTestSize
import all TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedCanonicalBounds
import TiltedIsing.Impl.Reference.PositionStepRatioRun

/-! # Signed reads on the guarded pure grouped prefix -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- Both pure grouped contacts read the causal prefix the quartic
bootstrap uses. The two signed sums use output divisor one and depend
only on the prefix through the incoming depth. -/
theorem selectedStagedPure_hasSum_contacts_of_guardedPrefix
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ ε : ℝ, ∃ t : ℝ≥0∞, 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < ε ∧ t < ⊤ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g L : ℝ) (hL : 0 < L) (M j : ℕ)
      (q : ℕ → ℂ) (v : ∀ p : SectorWord 0, VM p.1 0) (κ ρ : ℝ) (x : ℝ≥0∞),
      let D := packet7C3SelectedChart P i
      let w : Window := ⟨D,L,hL,M⟩
      let z := zAt w g
      let U := finiteWindowOrdinaryAsPlaneWords v
      let p : Fin (j+1) → ℂ := fun k => q k
      let u : Fin (j+1) → ℂ := fun k => z k
      let cut (l : NativePositionLocalLabel 0) :=
        finiteWindowGroupedPlaneOrdinaryContact D (z j) 1 j U l
      (∀ k ≤ j, ‖q k‖ ≤ ε) → (∀ k ≤ j, ‖z k‖ ≤ 1/201) →
      0 < κ → κ ≤ κ₀ → 2*planeRhoFloor support ≤ ρ → 16*Real.sqrt Γ ≤ ρ →
      x < ⊤ → t*x ≤ 1/2 →
      nativeJetPlaneFamilyMass (fun a : SectorWord 0 => a.1) κ ρ (stagedScale j) (stagedScale j)
        (fun a => selectedPlaneDirections ∘ a.2.1) v ≤ x →
      StagedOrdinaryPurePlaneData D q z j v →
      HasSum (fun a => ((packet7C3Parameters D).sqrtDisc : ℂ)^2 *
        cut (.inr nativePositionLocalQuarticColors) a)
        (criticalComplexPrescribedQuartic D (criticalExtendComplexPrefix p) (criticalExtendComplexPrefix u) j) ∧
      HasSum (cut (nativePositionKineticLabel true 1)) (Complex.I * criticalComplexPrefixScalar D j (p,u)) := by
  obtain ⟨θ,ΓS,κS,εS,_,hΓS,hκS,hεS,HS⟩ := selectedStagedPure_groupedCutSymbol_of_mass P
  obtain ⟨B,ΓM,κM,C,_,hΓM,hκM,hC,HM⟩ := finiteWindowStagedPlaneCut_mass_le_of_incomingMass P
  obtain ⟨κN,hκN,HN⟩ := selected_auxiliaryPlaneCuts_neutral_or_zero_of_weightedWords P
  obtain ⟨κB,c₁,cΓ,hκB,hc₁,hcΓ,HB⟩ := selectedPrescribedPure_shellBounds_of_smallRatio P
  obtain ⟨κK,ρK,εK,hκK,hρK,_,hεK,_,HK⟩ :=
    prescribedPure_canonicalBounds_of_prefixGuards hκB hc₁ hcΓ 0 le_rfl
  let θM := ENNReal.ofReal (2*(B/ΓM))
  let θS := ENNReal.ofReal θ
  let t := 2*θM+θS
  let Γ := max ΓM ΓS
  let κ₀ := min κS (min κM κN)
  refine ⟨Γ,κ₀,min εS εK,t,hΓM.trans (le_max_left ..),lt_min hκS (lt_min hκM hκN),
    lt_min hεS hεK,by dsimp only [t,θM,θS]; finiteness,?_⟩
  intro i g L hL M j q v κ ρ x D w z U p u cut hq hz hκ hκ₀ hρa hρ hx hSmall hMass hData
  let a := ρ/2
  let R := stagedScale j
  have haFloor : planeRhoFloor support ≤ a := by dsimp [a]; linarith
  have ha : 0 < a := (planeRhoFloor_pos support).trans_le haFloor
  have hρ' : 0 < ρ := by dsimp [a] at ha; linarith
  have hRoot (G : ℝ) (hG : G ≤ Γ) : 16*Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hρ
  have hGram (G : ℝ) (hG₁ : 1 ≤ G) (hG : G ≤ Γ) : G ≤ (ρ/4)^2 := by
    rw [← Real.sq_sqrt (zero_le_one.trans hG₁)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith [hRoot G hG]) _
  have hDeg (G : ℝ) (hG : G ≤ Γ) : a+4*Real.sqrt G ≤ ρ := by
    dsimp [a]
    linarith [hRoot G hG]
  have hDeg' : a+ρ/4 ≤ ρ := by dsimp [a]; linarith
  have hz' (k : ℕ) (hk : k ≤ j) : ‖z k‖ ≤ 1/96 := (hz k hk).trans (by norm_num)
  have hzj : ‖z j‖ < 1/4 := (hz' j le_rfl).trans_lt (by norm_num)
  have hκM' := hκ₀.trans ((min_le_right ..).trans (min_le_left ..))
  have hκN' := hκ₀.trans ((min_le_right ..).trans (min_le_right ..))
  have hSmallM : θM*(2*x) ≤ (2 : ℝ≥0∞)⁻¹ := by
    rw [show θM*(2*x) = (2*θM)*x by ring, show (2 : ℝ≥0∞)⁻¹ = 1/2 by simp [one_div]]
    exact (mul_le_mul' le_self_add le_rfl).trans hSmall
  have hRaw := HS i j q z v κ a ρ x (fun k hk => (hq k hk).trans (min_le_left ..)) hz'
    hκ (hκ₀.trans (min_le_left ..)) hρ' haFloor
    (hDeg _ (le_max_right ..)) hDeg' (hGram _ hΓS (le_max_right ..)) hx
    ((mul_le_mul' le_add_self le_rfl).trans hSmall) hMass hData
  have hCutMass := HM i (z j) κ a ρ j v x hκ.le hκM' hzj ha hρ' hDeg'
    (hGram _ hΓM (le_max_left ..)) (hDeg _ (le_max_left ..)) hx hSmallM hMass
  have hFin := hCutMass.trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (by norm_num) hx,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top)
        (ENNReal.pow_lt_top (ENNReal.mul_lt_top (by norm_num) hx))⟩)
  obtain ⟨hWords,_⟩ := ordinaryPlaneWordMass_activity_le κ ρ hρ' j v x hx hMass
  have hNeutral := HN i g L hL M j κ hκ.le hκN' U hzj.le hData.2.2
    (fun w => hWords ⟨w.1.val,0,w.2,Fin.elim0⟩)
  let I := Σ r, FiniteWindowGroupedCutIndex r
  let K (l : I) := finiteWindowGroupedCut l.2.1 l.2.2
  let f (l : I) := (K l).degree
  let dirs (l : I) := (K l).directions (fun k => selectedPlaneDirections ∘ (l.2.1 k).2)
  let Y (l : I) := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j (z j)) U l.2
  let r := 2*infraredScale D.shell j
  let m := max r (momentumNorm (D.A ((packet7C3Parameters D).chart (0,1))))
  have hDir (l : I) (k : Fin (f l)) : (dirs l k).length ≤ 2 :=
    selectedPlaneDirections_length_le_two _
  have hPos (l : I) : 0 < f l := (K l).degree_pos
  have hMeasured : ∀ l, IsFiniteMeasure (Y l).variation :=
    isFiniteMeasure_variation_of_planeFamilyMass_lt_top f hPos κ a R R hκ.le ha
      (stagedScale_pos j) dirs Y hFin
  have hSize := planeLabelSizeData_of_inputMass D f dirs Y j hκ.le ha hPos hDir hFin.ne
    (planeSlotConst_selected_sq_le P i haFloor)
  have hr : 0 < r := mul_pos zero_lt_two (div_pos D.shell.dStar.property (by positivity))
  have hm : 0 ≤ m := hr.le.trans (le_max_left ..)
  have hSize' := PlaneLabelSizeData.of_radius_of_derivativeCap D f dirs Y hr hm hSize hDir
  let Q := criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory q)
    (JetKernel.zero D.shell.p) z true j
  have hQ :
      criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory (criticalExtendComplexPrefix p))
        (JetKernel.zero D.shell.p) (criticalExtendComplexPrefix u) true j = Q := by
    dsimp only [Q]
    rw [criticalComplexCanonicalUnrescaled_pure_congr_quartics D (criticalExtendComplexPrefix u) j
      (l' := q) (fun k hk => by simp [criticalExtendComplexPrefix, p, Nat.lt_succ_of_le hk])]
    exact criticalComplexCanonicalUnrescaled_congr_prefix D _ (JetKernel.zero D.shell.p) true j
      (fun k hk => by simp [criticalExtendComplexPrefix, u, Nat.lt_succ_of_le hk])
  have hGenerated := HK D q z j (fun k hk => (hq k hk).trans (min_le_right ..)) hz'
    (fun k hk => HB i z k (hz' k hk))
  have hKernel :
      let _ : JetSamplingKernel := jetF54SamplingKernel D
      let G := sourceRGIntegration D (criticalComplexShells D z true)
      let H : JetKernelPrescribedHistory := ⟨fun k => ⟨0,0,q k⟩, fun k => 1+z (k+1)⟩
      G.integration j (G.flowInput D.shell H (JetKernel.zero D.shell.p) j) = Q := by
    intro sampling G H
    let _ : JetSamplingKernel := sampling
    have hInput : G.flowInput D.shell H (JetKernel.zero D.shell.p) j =
        G.flowInput D.shell (criticalComplexCurvatureHistory q z j) (JetKernel.zero D.shell.p) j :=
      prescribedPure_flowInput_eq D q z j
    exact congrArg (G.integration j) hInput
  obtain ⟨_,_,_,_,_,hFinite,hRot,hRef,_⟩ := hGenerated
  rw [hKernel] at hFinite hRot hRef
  have hAtJ : criticalExtendComplexPrefix u j = z j := by
    simp [criticalExtendComplexPrefix, u]
  have hRaw' :
      PlaneLeafSymbolInv D f (fun l => (K l).colors) dirs Y j
        (fun n => (packet7C3SeedPhysicalFactor D n : ℂ))
        (criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory (criticalExtendComplexPrefix p))
          (JetKernel.zero D.shell.p) (criticalExtendComplexPrefix u) true j) := hQ.symm ▸ hRaw
  constructor
  · have H := finiteWindowGroupedPlaneQuartic_hasSum_of_untrimmedSymbol
      D (criticalExtendComplexPrefix p) (criticalExtendComplexPrefix u) j U
    exact (by rw [hAtJ] at H; exact H hMeasured hRaw')
  · exact finiteWindowGroupedPlaneKinetic_hasSum_prefixScalar_of_untrimmedSymbol D j p u U
      hκ ha (stagedScale_pos j) (stagedScale_pos j) hm (le_max_right ..) hκK hρK
      hNeutral hFin hSize' hRaw' (hQ.symm ▸ hFinite) (hQ.symm ▸ hRot) (hQ.symm ▸ hRef)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
