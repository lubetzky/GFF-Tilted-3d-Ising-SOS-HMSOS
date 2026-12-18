-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPureDataSuccessor
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedPureSeed
import TiltedIsing.Impl.RG.CriticalFlowCanonicalNormalization
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPureCutSymbol
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneSizeStep
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedWindingInput
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticCancellation
import TiltedIsing.Impl.Reference.SmallDiscCarry

/-! # Renewal of the pure grouped table on a guarded prefix -/

public section

open MeasureTheory Topology
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- Extending the quartic calendar preserves earlier pure receiving data. -/
theorem StagedOrdinaryPurePlaneData.congr_quartic_prefix
    {D : AdaptedInfraredCutoffData} {q q' z : ℕ → ℂ} {j : ℕ}
    {v : ∀ p : SectorWord 0, VM p.1 0} (hq : ∀ k ≤ j, q k = q' k)
    (h : StagedOrdinaryPurePlaneData D q z j v) :
    StagedOrdinaryPurePlaneData D q' z j v := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  let G := sourceRGIntegration D (criticalComplexShells D z true)
  let H : JetKernelPrescribedHistory := ⟨fun k => ⟨0,0,q k⟩, fun k => 1+z (k+1)⟩
  let H' : JetKernelPrescribedHistory := ⟨fun k => ⟨0,0,q' k⟩, fun k => 1+z (k+1)⟩
  let Z := JetKernel.zero D.shell.p
  have hFlow : G.irrelevantFlow D.shell H Z j = G.irrelevantFlow D.shell H' Z j :=
    canonicalIrrelevantFlow_congr_prefix D.shell Z j (fun _ _ => rfl)
      (fun k hk => by simp only [H,H',hq k hk.le]) (fun _ _ => rfl)
  have hLocal : H.localCoefficients j = H'.localCoefficients j := by
    simp only [H,H',hq j le_rfl]
  have hInput : G.flowInput D.shell H Z j = G.flowInput D.shell H' Z j := by
    rw [JetKernelIntegration.flowInput,JetKernelIntegration.flowInput,hFlow,hLocal]
  obtain ⟨hSymbol,hSize,hNeutral⟩ := h
  refine ⟨?_,hSize,hNeutral⟩
  rw [← hInput]
  exact hSymbol

/-- The common restored quartic and the guarded incoming pure table
suffice to renew the pure invariant on the chosen grouped successor.
The bound on the incoming quartic prefix ends at the current depth. -/
theorem selectedStagedPureData_succ_of_guardedPrefix
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ ε : ℝ, ∃ T : ℝ≥0∞, 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < ε ∧ T < ⊤ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g L : ℝ) (hL : 0 < L) (M j : ℕ)
      (q : ℕ → ℂ) (v v' : ∀ p : SectorWord 0, VM p.1 0) (κ ρ : ℝ) (x : ℝ≥0∞),
      let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
      let z := zAt w g
      let ζ := 1+z (j+1)
      let U := finiteWindowOrdinaryAsPlaneWords v
      let A := nativePositionPrescribedQuarticContacts w.D (q (j+1)) 0
      let mass (k : ℕ) (u : ∀ p : SectorWord 0, VM p.1 0) :=
        nativeJetPlaneFamilyMass (fun p : SectorWord 0 => p.1) κ ρ (stagedScale k) (stagedScale k)
          (fun p => selectedPlaneDirections ∘ p.2.1) u
      (∀ k ≤ j, ‖q k‖ ≤ ε) → (∀ k ≤ j+1, ‖z k‖ ≤ 1/201) →
      0 < κ → κ ≤ κ₀ → 4*planeRhoFloor support ≤ ρ → 16*Real.sqrt Γ ≤ ρ →
      x < ⊤ → T*x ≤ 1/2 → mass j v ≤ x →
      (0 < j → ∀ p : SectorWord 0, ¬ 3 ≤ p.1/2 + ordinaryJetOrder (selectedPlaneDirections ∘ p.2.1) →
        ∃ c, v p = VectorMeasure.dirac 0 c) →
      StagedOrdinaryPurePlaneData w.D q z j v →
      StagedOrdinaryGroupedPlaneStep w.D (z j) ζ j U A v' → mass (j+1) v' < ⊤ →
      StagedOrdinaryPurePlaneData w.D q z (j+1) v' := by
  obtain ⟨εD,hεD,HD⟩ := selectedStagedPureData_succ_of_groupedStep P
  obtain ⟨θ,ΓS,κS,εS,_,hΓS,hκS,hεS,HS⟩ := selectedStagedPure_groupedCutSymbol_of_mass P
  obtain ⟨BM,ΓM,κM,CM,_,hΓM,hκM,hCM,HM⟩ := finiteWindowStagedPlaneCut_mass_le_of_incomingMass P
  obtain ⟨BR,ΓR,κR,CR,_,hΓR,hκR,hCR,HR⟩ := finiteWindowStagedPlaneRows_mass_le_of_sharedAtoms P
  obtain ⟨κN,hκN,HN⟩ := selected_auxiliaryPlaneCuts_neutral_or_zero_of_weightedWords P
  let tM := ENNReal.ofReal (2*(BM/ΓM))
  let tR := ENNReal.ofReal (2*(BR/ΓR))
  let T := 2*tM+2*tR+ENNReal.ofReal θ
  let Γ := max ΓS (max ΓM ΓR)
  let κ₀ := min κS (min κM (min κR κN))
  refine ⟨Γ,κ₀,min εD εS,T,hΓS.trans (le_max_left ..),lt_min hκS (lt_min hκM (lt_min hκR hκN)),
    lt_min hεD hεS,by dsimp only [T,tM,tR]; finiteness,?_⟩
  intro i g L hL M j q v v' κ ρ x w z ζ U A mass hq hz hκ hκ₀ hFloor hρ hx hSmall hv
    hAtom hData hStep hNext
  let a := ρ/2
  have hFloorPos := planeRhoFloor_pos support
  have hρpos : 0 < ρ := by linarith
  have ha := half_pos hρpos
  have hFloor' : 2 * planeRhoFloor support ≤ a := by dsimp [a]; linarith
  have hρΓ (G : ℝ) (hG : G ≤ Γ) : 16*Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hρ
  have hGram (G : ℝ) (hG₁ : 1 ≤ G) (hG : G ≤ Γ) : G ≤ (ρ/4)^2 := by
    rw [← Real.sq_sqrt (zero_le_one.trans hG₁)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith [hρΓ G hG]) _
  have hDegree (G : ℝ) (hG : G ≤ Γ) : a+4*Real.sqrt G ≤ ρ := by dsimp [a]; linarith [hρΓ G hG]
  have hDegree' : a+ρ/4 ≤ ρ := by dsimp [a]; linarith
  have hzj : ‖z j‖ < 1/4 := (hz j (Nat.le_succ _)).trans_lt (by norm_num)
  have hNextRatio := hz (j+1) le_rfl
  have hζ : ζ ≠ 0 := by
    intro h
    have hzEq : z (j+1) = -1 := eq_neg_of_add_eq_zero_right h
    rw [hzEq,norm_neg,norm_one] at hNextRatio
    norm_num at hNextRatio
  have hDiv : ‖ζ⁻¹‖ ≤ 201/200 :=
    norm_le_of_norm_sub_one_le_smallDisc (norm_inv_one_add_sub_one_le_of_small hNextRatio)
  have hSmall' (t : ℝ≥0∞) (ht : 2*t ≤ T) : t*(2*x) ≤ (2 : ℝ≥0∞)⁻¹ := by
    rw [show t*(2*x) = (2*t)*x by ring, show (2 : ℝ≥0∞)⁻¹ = 1/2 by simp [one_div]]
    exact (mul_le_mul' ht le_rfl).trans hSmall
  have hTM : 2*tM ≤ T := le_self_add.trans le_self_add
  have hTR : 2*tR ≤ T := le_add_self.trans le_self_add
  have hκM' := hκ₀.trans ((min_le_right ..).trans (min_le_left ..))
  have hκR' := hκ₀.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have hκN' := hκ₀.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
  have hΓM' : ΓM ≤ Γ := (le_max_left ..).trans (le_max_right ..)
  have hRaw := HS i j q z v κ a ρ x (fun k hk => (hq k hk).trans (min_le_right ..))
    (fun k hk => (hz k (Nat.le_succ_of_le hk)).trans (by norm_num)) hκ
    (hκ₀.trans (min_le_left ..)) hρpos (by linarith) (hDegree ΓS (le_max_left ..)) hDegree'
    (hGram ΓS hΓS (le_max_left ..)) hx
    ((mul_le_mul' (show ENNReal.ofReal θ ≤ T from le_add_self) le_rfl).trans hSmall) hv hData
  have hCut := HM i (z j) κ a ρ j v x hκ.le hκM' hzj ha hρpos hDegree'
    (hGram ΓM hΓM hΓM') (hDegree ΓM hΓM') hx (hSmall' tM hTM) hv
  have hCutFin := hCut.trans_lt
    (show 2*x+CM*tM*(2*x)^2 < ⊤ by dsimp only [tM]; finiteness)
  obtain ⟨hWords,_⟩ := ordinaryPlaneWordMass_activity_le κ ρ hρpos j v x hx hv
  have hNeutral := HN i g L hL M j κ hκ.le hκN' U hzj.le hData.2.2
    (fun p => hWords ⟨p.1.val,0,p.2,Fin.elim0⟩)
  have hRows := HR i (z j) (z (j+1)) j κ ρ v A x hκ hκR'
    (hρΓ ΓR ((le_max_right ..).trans (le_max_right ..))) hzj hζ hDiv hx hv (hSmall' tR hTR) hAtom
  simp only [← stagedScale_succ] at hRows
  refine HD i q z j κ a ρ U v' (fun k hk => (hq k hk).trans (min_le_left ..))
    hz hκ hFloor' (by dsimp [a]; linarith) hNeutral hCutFin hRaw hStep
    (hRows.trans_lt ?_) hNext
  have hCarry : (if j = 0 then
      (32 : ℝ≥0∞) * ENNReal.ofReal (1 + nativePositionPlaneTrimCost κ 1 +
        nativePositionPlaneTrimCost κ 2) else 51/100) < ⊤ := by
    split_ifs
    · exact ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top
    · exact ENNReal.div_lt_top (by norm_num) (by norm_num)
  have hT : tR < ⊤ := ENNReal.ofReal_lt_top
  apply ENNReal.add_lt_top.mpr
  refine ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hCarry hx, ?_⟩, ?_⟩
  · apply ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top hCR hT)
        (ENNReal.pow_lt_top (ENNReal.mul_lt_top (by norm_num) hx))⟩
  · exact ENNReal.sum_lt_top.mpr fun l _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
