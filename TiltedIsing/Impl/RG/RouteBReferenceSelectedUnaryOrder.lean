-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceMatchedUnaryFibre
import all TiltedIsing.Impl.Reference.NativeMarkedContactComparison
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.Reference.PositionSelectedForcingPrefix
import TiltedIsing.Impl.Reference.W4MarkedAnalyticDataProof
import TiltedIsing.Impl.Reference.W4MarkedWickSmall
import TiltedIsing.Impl.Reference.W4FirstSuccessorNeutral
import TiltedIsing.Impl.Reference.W4MarkedLabelSum

/-! # The proper unary order on the selected Route B seed -/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The signed unary Wick comparison on the selected shell-zero marginal,
with the plane size and history integrability proved from the UV seed. -/
theorem routeBRestoredInitialOrdinaryQuartic_zeroOrder_tendsto_of_selectedMarginal
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ δ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ),
      (g : ℂ) ∈ ball (0 : ℂ) δ → ∀ (bWide : ℝ) (c : Fin 3 → Fin 2 → ℂ)
        (F : RouteBReferenceOrders) (hfin) (e : Fin 3) (t : Fin 2),
      let A := movingNativeChart (P.O i.1 i.2)
      let D := packet7C3SelectedChart P i
      let X := (routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A bWide g c F hfin)).toPrimitive
      let u (χ : Bool) : ℤˣ := if χ then 1 else -1
      let a (χ : Bool) := -c e (referenceLatticeOrientedFlavor D (if χ then 0 else 1)) /
        packet9InitialDensity D g (u χ)
      let d := (nativeDivisor D g 0)⁻¹
      let I := Bool × MarkedUVPositionIndex 1
      let deg (l : I) := (markedUVPositionLabels D (u l.1)).degree 1 l.2
      let col (l : I) := (markedUVPositionLabels D (u l.1)).colors 1 l.2
      let dirs (l : I) := (markedUVPositionLabels D (u l.1)).directions 1 l.2
      let U (l : I) := markedUVPositionSeed D g (u l.1) 1 l.2
      let V (l : I) := (a l.1 * d^(deg l / 2)) • (U l).map (fermionRestrict (deg l) 1)
      let w := packet7C3Chirality (referenceLatticeOrientedFlavor D t)
      let S (χ : Bool) := gmt20NativeSourcePotential (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian g (u χ) (u χ) 0
      ‖nativeStepRatio D g 0‖ ≤ 1/201 → nativeDivisor D g 1 ≠ 0 →
      (1 + routeBReferenceIncoming D g 0 ≠ 0) →
      PhysicalT2SourceCovariant (physicalKernelChart A false).p (X.sourcePrepared 0) →
      SourceLaw (fun l => X.sourcePrepared 0 [l.1]) →
      ∀ {κ ρ σ c₁ cΓ : ℝ} (_Gctrl : JetKernelTreeShellControl (X.paired 0) κ σ c₁ cΓ)
        (J B : JetKernel (physicalKernelChart A false).p),
        0 < κ → 0 < ρ → σ ≤ 1 → Real.sqrt (1 / 2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
        X.sourcePrepared 0 [] = B.value → B.FiniteAt κ ρ σ → (c₁ / cΓ) * (B.normAt κ ρ σ).toReal ≤ 1 / 2 →
        Summable (fun z : HmsosSampledSourceCoefficient =>
          hmsosSampledSourceDiscWeight κ ρ σ 0 z * ‖X.sourcePrepared 0 [(0,e)] z.1 z.2.1 z.2.2‖) →
        J.FiniteAt κ ρ σ → J.ReferenceFlavorNeutral → J.ExactMomentumSupport (jetEnlargedSamplingRadius D 0) →
        (∀ n α x, HasSum (fun y : Pt => X.sourcePrepared 0 [(selectedPatchFourierCoord y,e)] n α x)
          (J.value n α x)) →
        PlaneLeafSymbolInv D deg col dirs V 0 (fun f => (packet7C3SeedPhysicalFactor D f : ℂ)) J →
        Tendsto (fun L => X.sourceCarry 0 (0,e) t t - nativeDivisor D g 1 * ∑ χ,
          a χ * nativeOutgoingProbe D g w L 1 (nativeSelfContraction D g L 0 (S χ L))) atTop
          (𝓝 (X.diagonalOrdinaryOrder 0 (0,e) t 0)) := by
  classical
  obtain ⟨δ₀, hδ₀, hUnary⟩ := routeBRestoredInitialOrdinaryQuartic_zeroOrder_tendsto_of_matchedMarginal P
  obtain ⟨_, η, δ₁, _, hη, hδ₁, hSeed⟩ := routeB_selectedNativeMarkedUVSeed_of_properWords P 2 (by norm_num)
  obtain ⟨κ₀, hκ₀, hHint⟩ := planeHintAtDep_of_spatialMass P
  obtain ⟨κ₁, hκ₁, hHistory⟩ := selectedPositionPlaneRetainedSubset_historyMass_of_inputMass P
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, ?_⟩
  intro i g hg bWide c F hfin e t A D X u a d I deg col dirs U V w S hz hdiv hRatio
    hCov hLaw κ ρ σ c₁ cΓ Gctrl J B hκ hρ hσ hReserve hOrd hB hSmall hDisc
    hJ hNeu hSupp hRead hInv
  let η' := min η (min κ₀ κ₁)
  have hη' : 0 < η' := lt_min hη (lt_min hκ₀ hκ₁)
  have hz' : ‖nativeStepRatio D g 0‖ ≤ 1/2 := hz.trans (by norm_num)
  have hDeg (l : I) : 0 < deg l := (markedUVPositionLabels D (u l.1)).positive 1 l.2
  have hd : ‖d‖ ≤ 4 := (nativeDivisor_inv_norm_le_of_smallStepRatio D g 0 hz).trans (by norm_num)
  have hd' : 1 * Real.sqrt ‖d‖ ≤ 2 := by
    rw [one_mul, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num; exact hd)
  have hRaw (χ : Bool) :
      nativeJetPlaneFamilyMass (fun l : MarkedUVPositionIndex 1 => deg (χ,l)) η' 2 1 1
        (fun l => dirs (χ,l)) (fun l => U (χ,l)) < ⊤ := by
    obtain ⟨_, hm, _⟩ := hSeed i g (ball_subset_ball (min_le_right ..) hg) (u χ)
    exact (nativeJetPlaneFamilyMass_mono_spatial _ (fun _ => ⟨.inr ⟨0, by decide⟩⟩)
      (min_le_left ..) 2 1 1 _ _).trans_lt hm
  have hWind (l : I) : (∫⁻ x, referencePlanar_steinerWeight η' ((1 : ℝ) • x)
      ∂(U l).variation) < ⊤ := by
    have h := (ENNReal.le_tsum l.2).trans_lt (hRaw l.1)
    exact ENNReal.lt_top_of_mul_ne_top_right h.ne (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  let Y (l : I) := (a l.1 * d^(deg l / 2)) • U l
  have hScaled (χ : Bool) :
      nativeJetPlaneFamilyMass (fun l : MarkedUVPositionIndex 1 => deg (χ,l)) η' 1 1 1
        (fun l => dirs (χ,l)) (fun l => Y (χ,l)) < ⊤ := by
    have h := (plane_degreeReserve (markedUVPositionLabels D (u χ)) 1 η' 2 1 1
      zero_le_one d hd' (markedUVPositionSeed D g (u χ))).trans_lt (hRaw χ)
    have hm := markedFamilyMass_smul_lt_top _ η' 1 1 1 _ _ (a χ) h
    simpa only [Y, smul_smul] using hm
  have hMass : nativeJetPlaneFamilyMass deg η' 1 1 1 dirs Y < ⊤ := by
    rw [nativeJetPlaneFamilyMass, ENNReal.tsum_prod', tsum_fintype]
    exact ENNReal.sum_lt_top.mpr (fun χ _ => hScaled χ)
  have hV_eq (l : I) : (Y l).map (fermionRestrict (deg l) 1) = V l :=
    VectorMeasure.map_smul _
  have hSize : PlaneLabelSizeData D deg dirs V (2 * infraredScale D.shell 0) := by
    have h := planeLabelSizeData_markedPush D deg dirs Y hη'.le zero_lt_one zero_lt_one
      (fun l k => Nat.zero_le _) hMass.ne (R := 0) le_rfl (c := 1) le_rfl
      (by simp) (by simp)
    simp only [PlaneLabelSizeData, hV_eq, dirs,
      List.length_nil, Finset.sum_const_zero, pow_zero] at h ⊢
    exact h
  have hFlavor (l : I) : PlaneFlavourNeutral D (col l) ∨ V l = 0 := by
    by_cases h : PlaneFlavourNeutral D (col l)
    · exact Or.inl h
    · obtain ⟨ω, hω⟩ := exists_chirality_ne_zero_of_not_planeFlavourNeutral D (col l) h
      have hU := markedUVPositionSeed_eq_zero_of_chirality D g (u l.1) l.2 ω hω
      exact Or.inr (by simp [V, U, hU])
  letI (l : I) : IsFiniteMeasure (V l).variation := hSize.1 l
  have hWindV (l : I) : (∫⁻ x, referencePlanar_steinerWeight η' ((1 : ℝ) • x)
      ∂(V l).variation) < ⊤ := by
    rw [← hV_eq l]
    exact steinerMass_map_fermionRestrict_lt_top (hDeg l) η' hη'.le 1 _ _ (hWind l)
  have hHint' : PlaneHintAtDep P i 0 (fun _ : Fin 1 => deg) (fun _ => col)
        (fun _ => dirs) (fun _ => V) g 0 0 1 := by
    simpa only [pow_zero, inv_one] using hHint i g 0 hz' η' hη'.le
      ((min_le_right ..).trans (min_le_left ..)) (fun _ : Fin 1 => deg)
      (fun _ => col) (fun _ => dirs) (fun _ => V) (fun _ => hDeg)
      (fun _ _ _ => Nat.zero_le _)
      (fun _ l => by simpa only [pow_zero, inv_one] using hWindV l) 0 0 1
  have hHistory' (l : I) (K : NativePositionProperUnarySubset (col l)) :
      PlaneHistoryMass D g 0 K.val 0 (fun _ => dirs l) (fun _ => U l) 1 := by
    letI : IsFiniteMeasure (U l).variation := complexMeasure_isFiniteMeasure_variation _
    exact hHistory i g 0 hz' η' hη'.le ((min_le_right ..).trans (min_le_right ..))
      (r := 0) K.val 0 (fun _ => dirs l) (fun _ _ => Nat.zero_le _)
      (fun _ => ⟨.inr ⟨0, by decide⟩⟩) (fun _ => U l) 1
      (fun _ => by simpa only [pow_zero, inv_one] using hWind l)
  exact hUnary i g (ball_subset_ball (min_le_left ..) hg) bWide c F hfin e t
    hz hdiv hRatio hCov hLaw Gctrl J B hκ hρ hσ hReserve hOrd hB hSmall hDisc
    hJ hNeu hSupp hRead hInv hSize hFlavor hHint' hHistory'

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
