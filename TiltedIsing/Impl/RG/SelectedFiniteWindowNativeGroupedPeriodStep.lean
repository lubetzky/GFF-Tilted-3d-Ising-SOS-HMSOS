-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowNativeGroupedStep
public import TiltedIsing.Impl.RG.SelectedFiniteWindowNativeGroupedWindingLimit
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedWindingInput
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRowsAtVacuum
import TiltedIsing.Impl.RG.SelectedFiniteWindowNativeGroupedKinetic
import TiltedIsing.Impl.Reference.PositionStepRatioRun
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferBranchLabel
import TiltedIsing.Impl.Reference.SmallDiscCarry
import TiltedIsing.Impl.Reference.PositionSelectedForcingPrefix
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedSeries

/-! # One comparison step for the native grouped torus and plane tables -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The moving native torus rows read the native input and converge to its
specified grouped plane table in the weighted family mass. -/
@[expose] noncomputable def NativeGroupedPlaneComparison
    (D : AdaptedInfraredCutoffData) (g : ℂ) (κ ρ : ℝ) (j : ℕ)
    (v : ∀ q : SectorWord 0, VM q.1 0) : Prop :=
  let Side := {L : ℝ // 0 < L}
  let l : Filter Side := comap Subtype.val atTop
  let R := stagedScale j
  ∃ u : Side → ∀ q : SectorWord 0, VM q.1 0,
    Tendsto (fun L : Side => nativeJetFamilyMassAt (fun q : SectorWord 0 => q.1)
      (packet7InitialRadius D/2*L.val) κ ρ R R (fun q => selectedPlaneDirections ∘ q.2.1)
      (u L-v)) l (𝓝 0) ∧
    ∀ᶠ L in l, NativeGroupedPreparedReadAt ⟨D,L.val,L.property,0⟩ g j (u L)

/-- The native comparison identifies the next signed kinetic read before
the grouped plane successor is used. Given that successor it renews the
comparison with the same spatial exponent and degree weight. -/
theorem selectedNativeGroupedPlaneComparison_step_of_planeBudget
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∀ κ' κmax : ℝ, 0 < κ' → 0 < κmax → ∃ κ ρmin ε δ : ℝ, 0 < κ ∧ κ < κ' ∧ κ ≤ κmax ∧ 0 < ε ∧ 0 < δ ∧
    ∀ ρ : ℝ, ρmin ≤ ρ →
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < δ →
    ∀ (j : ℕ) (v : ∀ q : SectorWord 0, VM q.1 0),
      let D := packet7C3SelectedChart P i
      let n := nativeStepRatio D g
      let c := packet7InitialRadius D
      let R := stagedScale j
      let V := finiteWindowOrdinaryAsPlaneWords v
      let a (lab : NativePositionLocalLabel 0) :=
        (∑' p, finiteWindowGroupedPlaneOrdinaryContact D (n j) (1+n (j+1)) j V lab p) -
          finiteWindowKineticContacts (n (j+1)) 0 lab
      ‖n j‖ ≤ 1/201 → ‖n (j+1)‖ ≤ 1/201 →
      (∀ᶠ L : ℝ in atTop, (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight
        (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) ∧
        ∀ k ≤ j, nativeReceivingVacuum D g L k ≠ 0) →
      (∀ q, q.1 = 0 → v q = 0) →
      nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ' ρ R R
        (fun q => selectedPlaneDirections ∘ q.2.1) v ≤ ENNReal.ofReal ε →
      NativeGroupedPlaneComparison D g κ ρ j v →
      n (j+1) = -(∑' p, finiteWindowGroupedKineticPlaneRead D (n j) j V p) /
        ((packet7C3Parameters D).sqrtDisc : ℂ) ∧
      ∀ v', StagedOrdinaryGroupedPlaneStep D (n j) (1+n (j+1)) j V a v' →
        NativeGroupedPlaneComparison D g κ ρ (j+1) v' := by
  classical
  intro κ' κmax hκ' hκmax
  obtain ⟨Γ,κ₀,η,c₀,θ,C₁,C₂,C₃,hΓ,hκ₀,hη,hηcap,hc₀,hθ,hC₁,hC₂,hC₃,HP⟩ :=
    finiteWindow_stagedPretrim_le_of_incomingMass_atRatio P (κ'/2) (half_pos hκ')
  obtain ⟨Γv,θv,hΓv,hθv,HV⟩ := finiteWindowOrdinaryVacuumLog_of_weightedMass_and_maskedRead_atRatio P
  obtain ⟨δ,hδ,HS⟩ := selectedNativeGroupedPreparedReadAt_succ_of_weightedPretrim P
  let κ := min κ₀ (min (κ'/2) κmax)
  have hκ : 0 < κ := lt_min hκ₀ (lt_min (half_pos hκ') hκmax)
  have hκhalf : κ ≤ κ'/2 := (min_le_right ..).trans (min_le_left ..)
  have hκcap : κ ≤ κmax := (min_le_right ..).trans (min_le_right ..)
  have hκlt : κ < κ' := hκhalf.trans_lt (half_lt_self hκ')
  have hκη : κ+η ≤ κ' := by
    linarith [hκhalf]
  obtain ⟨C,hC,HW⟩ := finiteWindowTorusSuccessor_windingMass_le_of_groupedPretrim_atRatio κ (κ+η) hκ (by linarith)
  let ρmin := max (16*Real.sqrt Γ) (16*Real.sqrt Γv)
  let ε := min (1/(24*(1+θ.toReal))) (1/(4*(1+θv)))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  let B := ENNReal.ofReal ε
  have hB : B < ⊤ := ENNReal.ofReal_lt_top
  have hB₀ : B ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  have hSmall : θ*(6*(B+B)) ≤ (2 : ℝ≥0∞)⁻¹ := by
    have hs := (le_div_iff₀ (by positivity : 0 < 24*(1+θ.toReal))).mp
      (show ε ≤ 1/(24*(1+θ.toReal)) from min_le_left ..)
    rw [← ENNReal.ofReal_toReal hθ.ne, show B+B = ENNReal.ofReal (ε+ε) by
      rw [ENNReal.ofReal_add hε.le hε.le], ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [hs,hε.le])
  have hSmallV : ENNReal.ofReal θv*(B+B) ≤ (2 : ℝ≥0∞)⁻¹ := by
    have hs := (le_div_iff₀ (by positivity : 0 < 4*(1+θv))).mp
      (show ε ≤ 1/(4*(1+θv)) from min_le_right ..)
    rw [show B+B = ENNReal.ofReal (ε+ε) by rw [ENNReal.ofReal_add hε.le hε.le],
      ← ENNReal.ofReal_mul hθv.le, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [hs,hε.le])
  refine ⟨κ,ρmin,ε,δ,hκ,hκlt,hκcap,hε,hδ,?_⟩
  intro ρ hρmin i g hg j v D n c R V atom hz hz' hVac hZero hPlane hCmp
  obtain ⟨u,hDiff,hReads⟩ := hCmp
  let Side := {L : ℝ // 0 < L}
  let l : Filter Side := comap Subtype.val atTop
  letI : l.NeBot := comap_val_atTop_neBot
  let T (L : Side) := c/2*L.val
  let w (L : Side) : Window := ⟨D,L.val,L.property,0⟩
  let U (L : Side) := finiteWindowOrdinaryAsPlaneWords (u L)
  let I := Σ r, FiniteWindowGroupedCutIndex r
  let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
  let dirs (p : I) := (K p).directions (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
  let tor (L : Side) (p : I) :=
    letI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
    finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio D (n j) j L.val) (U L) p.2
  let plane (p : I) := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j (n j)) V p.2
  let weight (ζ : ℂ) := ρ * Real.sqrt (‖ζ⁻¹‖/2)
  let massT (ζ : ℂ) (L : Side) :=
    letI : Fact (0 < R*T L) := ⟨mul_pos (stagedScale_pos j)
      (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
    nativeJetFamilyMass (m := 0) (fun p => (K p).degree) (T L) κ (weight ζ) R R dirs
  let massP (ζ : ℂ) := nativeJetPlaneFamilyMass (fun p => (K p).degree) (κ+η) (weight ζ) R R dirs plane
  let defect (L : Side) := nativeJetFamilyMassAt (fun q : SectorWord 0 => q.1) (T L) κ ρ R R
    (fun q => selectedPlaneDirections ∘ q.2.1) (u L-v)
  have hρG : 16*Real.sqrt Γ ≤ ρ := (le_max_left ..).trans hρmin
  have hρV : 16*Real.sqrt Γv ≤ ρ := (le_max_right ..).trans hρmin
  have hρ : 0 < ρ := (by positivity [Real.sqrt_pos.mpr (zero_lt_one.trans_le hΓ)] :
    0 < 16*Real.sqrt Γ).trans_le hρG
  have hTop : Tendsto (Subtype.val : Side → ℝ) l atTop := tendsto_comap
  have hR : 0 < R := stagedScale_pos j
  have hT (L : Side) : 0 < T L := mul_pos (packet7InitialRadius_half_pos D) L.property
  have hTopT : Tendsto T l atTop := hTop.const_mul_atTop (packet7InitialRadius_half_pos D)
  have hSide : ∀ᶠ L in l, 1 ≤ R*L.val :=
    (hTop.const_mul_atTop hR).eventually_ge_atTop 1
  have hNorm : ‖n j‖ < 1/4 := hz.trans_lt (by norm_num)
  have hDiv : ‖(1+n (j+1))⁻¹‖ ≤ 201/200 :=
    norm_le_of_norm_sub_one_le_smallDisc (norm_inv_one_add_sub_one_le_of_small hz')
  have hζ : 1+n (j+1) ≠ 0 := by
    apply ne_zero_of_norm_sub_one_lt_one
    simpa only [add_sub_cancel_left] using hz'.trans_lt (by norm_num : (1:ℝ)/201 < 1)
  have hPlane' : nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) (κ+η) ρ R R
      (fun q => selectedPlaneDirections ∘ q.2.1) v ≤ B :=
    by
      refine le_trans ?_ hPlane
      unfold nativeJetPlaneFamilyMass
      refine ENNReal.tsum_le_tsum fun q => ?_
      by_cases h : q.1 = 0
      · simp only [hZero q h,VectorMeasure.variation_zero,lintegral_zero_measure,mul_zero,le_refl]
      · letI : Nonempty (Slots q.1 0) := ⟨.inl ⟨0,Nat.pos_of_ne_zero h⟩⟩
        exact mul_le_mul' le_rfl (lintegral_mono fun x =>
          referencePlanar_steinerWeight_mono_parameter κ' (κ+η) hκη (R • x))
  have hWindExp (a : ℝ) (ha : 0 < a) : Tendsto (fun L : Side =>
      ENNReal.ofReal (Real.exp (-a*Real.sqrt (R*T L)))) l (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((Real.tendsto_sqrt_atTop.comp (hTopT.const_mul_atTop hR)).const_mul_atTop ha)
    simpa only [Function.comp_def,neg_mul,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h
  have hCuts (ζ : ℂ) (hζ : ζ ≠ 0) (hζn : ‖ζ⁻¹‖ ≤ 201/200) :
      massP ζ ≤ C₃*B ∧
      Tendsto (fun L => massT ζ L (tor L-plane)) l (𝓝 0) ∧
      ∀ᶠ L in l, massT ζ L (tor L) ≤ 1+C₃*B := by
    have hEst : ∀ᶠ L in l,
        massT ζ L (tor L-plane) ≤ (C₁+C₂)*defect L +
          ENNReal.ofReal (Real.exp (-c₀*Real.sqrt (R*T L)))*(C₂*B) ∧
        nativeJetPlaneFamilyMass (fun p => (K p).degree) (κ+η) (weight ζ) R R dirs plane ≤ C₃*B := by
      filter_upwards [hSide,hDiff.eventually_lt_const (show 0 < B from ENNReal.ofReal_pos.mpr hε)] with L hSideL hDL
      have hFin : B+defect L < ⊤ := ENNReal.add_lt_top.mpr ⟨hB,hDL.trans hB⟩
      have hSmallL : θ*(6*(B+defect L)) ≤ (2 : ℝ≥0∞)⁻¹ := by
        exact (mul_le_mul' le_rfl (mul_le_mul' le_rfl (add_le_add le_rfl hDL.le))).trans hSmall
      have H := HP i κ ρ L.val L.property j (n j) ζ (u L) v B hκ.le (min_le_left ..)
        hρG hSideL hNorm hζ hζn (ne_of_gt (lt_of_lt_of_le (show 0 < B from ENNReal.ofReal_pos.mpr hε) le_self_add))
        (by simpa only [defect,nativeJetFamilyMassAt,dite_eq_left (mul_pos hR (hT L))] using hFin)
        (by simpa only [defect,nativeJetFamilyMassAt,dite_eq_left (mul_pos hR (hT L))] using hSmallL)
        hZero hPlane'
      simpa only [defect,nativeJetFamilyMassAt,dite_eq_left (mul_pos hR (hT L))] using H
    have hP : massP ζ ≤ C₃*B := hEst.exists.choose_spec.2
    have hd : Tendsto (fun L => massT ζ L (tor L-plane)) l (𝓝 0) := by
      have h1 := ENNReal.Tendsto.const_mul (a := C₁+C₂) hDiff
        (Or.inr (ENNReal.add_lt_top.mpr ⟨hC₁,hC₂⟩).ne)
      have h2 := ENNReal.Tendsto.mul_const (b := C₂*B) (hWindExp c₀ hc₀)
        (Or.inr (ENNReal.mul_lt_top hC₂ hB).ne)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
        (.of_forall fun _ => zero_le) (hEst.mono fun _ h => h.1)
      simpa only [defect,mul_zero,zero_mul,add_zero] using h1.add h2
    refine ⟨hP,hd,?_⟩
    filter_upwards [hd.eventually_lt_const (by norm_num : (0 : ℝ≥0∞) < 1)] with L hL
    letI : Fact (0 < R*T L) := ⟨mul_pos hR (hT L)⟩
    have hV : massT ζ L plane ≤ massP ζ :=
      by
        have h := nativeJetFamilyMassAt_le_plane (fun p => (K p).degree)
          (fun p => ⟨.inl ⟨0,(K p).degree_pos⟩⟩) (T L) κ (weight ζ) R R hκ.le dirs plane
        have h' := nativeJetPlaneFamilyMass_mono_spatial _ (fun p => ⟨.inl ⟨0,(K p).degree_pos⟩⟩)
          (le_add_of_nonneg_right hη.le : κ ≤ κ+η) (weight ζ) R R dirs plane
        have hm : massT ζ L plane ≤ nativeJetPlaneFamilyMass (fun p => (K p).degree)
            κ (weight ζ) R R dirs plane := by
          simpa only [nativeJetFamilyMassAt,dite_eq_left (mul_pos hR (hT L)),massT] using h
        exact hm.trans h'
    have hTriangle := nativeJetFamilyMass_sub_le (fun p => (K p).degree) (T L) κ (weight ζ) R R
      dirs (tor L) plane 0
    have hSum : massT ζ L (tor L) ≤ massT ζ L (fun p => tor L p-plane p) + massT ζ L plane := by
      simpa only [massT,Pi.zero_apply,sub_zero] using hTriangle
    exact hSum.trans (add_le_add hL.le (hV.trans hP))
  let familyMass (L : Side) := nativeJetFamilyMassAt (m := 0) (fun q : SectorWord 0 => q.1) (T L) κ ρ R R
    (fun q => selectedPlaneDirections ∘ q.2.1)
  have hIncomingMass : ∀ᶠ L in l, familyMass L (u L) ≤ B+B := by
    filter_upwards [hDiff.eventually_lt_const (show 0 < B from ENNReal.ofReal_pos.mpr hε)] with L hL
    letI : Fact (0 < R*T L) := ⟨mul_pos hR (hT L)⟩
    have hV : familyMass L v ≤ B := by
      refine le_trans ?_ hPlane
      simp only [familyMass,nativeJetFamilyMassAt,dite_eq_left (mul_pos hR (hT L))]
      unfold nativeJetFamilyMass nativeJetPlaneFamilyMass
      refine ENNReal.tsum_le_tsum fun q => ?_
      by_cases h : q.1 = 0
      · simp only [nativeJetMass,hZero q h,VectorMeasure.variation_zero,lintegral_zero_measure,mul_zero,le_refl]
      · letI : Nonempty (Slots q.1 0) := ⟨.inl ⟨0,Nat.pos_of_ne_zero h⟩⟩
        exact mul_le_mul' le_rfl (lintegral_mono fun x =>
          (referencePlanar_torusSteinerWeight_le_planar (R*T L) κ hκ.le (R • x)).trans
            (referencePlanar_steinerWeight_mono_parameter κ' κ hκlt.le (R • x)))
    have h := nativeJetFamilyMass_sub_le (fun q : SectorWord 0 => q.1) (T L) κ ρ R R
      (fun q => selectedPlaneDirections ∘ q.2.1) (u L) v 0
    have hSum : familyMass L (u L) ≤ familyMass L (fun q => u L q-v q)+familyMass L v := by
      simpa only [familyMass,nativeJetFamilyMassAt,dite_eq_left (mul_pos hR (hT L)),
        Pi.zero_apply,sub_zero] using h
    exact hSum.trans (add_le_add hL.le hV)
  let X (L : Side) := gmt20NativeShellInput (packet7C3Parameters D) c L.val (n j)
    (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g j L.val)
  have hBG : B+B < ⊤ := ENNReal.add_lt_top.mpr ⟨hB,hB⟩
  have hIncoming : ∀ᶠ L in l, (∀ p : SelectedScalarInputWord,
      IsFiniteMeasure (u L ⟨p.1.val,p.2,Fin.elim0⟩).variation) ∧
      scalarPart (substitute (X L)) = 0 ∧
      Summable (fun r => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L.val j)
        (substitute (X L)) r)‖) := by
    filter_upwards [hIncomingMass,hReads,hSide] with L hUL hReadL hS
    letI : Fact (0 < T L) := ⟨hT L⟩
    letI : Fact (0 < R*T L) := ⟨mul_pos hR (hT L)⟩
    have hf : ∀ p : SelectedScalarInputWord,
        IsFiniteMeasure (u L ⟨p.1.val,p.2,Fin.elim0⟩).variation := by
      intro p
      refine isFiniteMeasure_variation_of_nativeJetMass_lt_top (T L) κ ρ R R hκ.le hρ hR
        p.1.property.2 _ _ ((ENNReal.le_tsum
          (f := fun q : SectorWord 0 => nativeJetMass (T L) κ ρ R R
            (selectedPlaneDirections ∘ q.2.1) (u L q)) ⟨p.1.val,p.2,Fin.elim0⟩).trans_lt ?_)
      simpa only [familyMass,nativeJetFamilyMassAt,dite_eq_left (mul_pos hR (hT L)),
        nativeJetFamilyMass] using hUL.trans_lt hBG
    refine ⟨hf,?_,HV i κ ρ L.val L.property j (B+B) (u L) (n j) (X L) hκ.le hρV hS
      (hNorm.le.trans (by norm_num)) hBG hSmallV hUL hReadL⟩
    rw [scalarPart_substitute, ← nativeReceivingLowModeProjection_scalarPart c L.val j (X L)]
    have hRead₀ := hReadL ∅
    have hZeroRead (p : SelectedScalarInputWord) :
        (basis _).coord (∅ : Finset (Fin (4*irDim c L.val)))
          (nativeReceivingLowModeProjection c L.val j (finiteWindowTransferWord (w L)
            (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2) Fin.elim0
              (u L ⟨p.1.val,p.2,Fin.elim0⟩))) = 0 := by
      rw [show (Fin.elim0 : Fin 0 → ℤ × ℤ) = fun _ => 0 from Subsingleton.elim _ _,
        finiteWindowTransferWord_zeroTransfer_eq_paired]
      change scalarPart (nativeReceivingLowModeProjection c L.val j _) = 0
      rw [nativeReceivingLowModeProjection_scalarPart]
      letI := hf p
      exact nativeSuccessorPairedJetWord_coord_eq_zero_of_unsupported _ _ _ _ ∅ p.1.property.1
        p.1.property.2 _ _ _ (Or.inl rfl)
    change (basis _).coord (∅ : Finset (Fin (4*irDim c L.val)))
      (nativeReceivingLowModeProjection c L.val j (X L)) = 0
    exact hRead₀.unique ((hasSum_zero : HasSum (fun _ : SelectedScalarInputWord => (0 : ℂ)) 0).congr_fun
      fun p => hZeroRead p)
  have hReading (L : Side)
      (hA : ∀ p : SelectedScalarInputWord, IsFiniteMeasure (u L ⟨p.1.val,p.2,Fin.elim0⟩).variation)
      (hUV : ∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
        packet7C3UVProfile c packet7Gaussian g L.val N) ≠ 0)
      (hIR : ∀ k ≤ j, nativeReceivingVacuum D g L.val k ≠ 0)
      (hL : (2*Real.pi/c)*2^j ≤ L.val)
      (hLog : Summable (fun r => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L.val j)
        (substitute (X L)) r)‖))
      (hRead : NativeGroupedPreparedReadAt (w L) g j (u L))
      (hAbs : Summable (finiteWindowGroupedKineticTerm (w L) (n j) j (U L))) :
      HasSum (finiteWindowGroupedKineticTerm (w L) (n j) j (U L))
        (nativeKineticTestTwo c L.val (gmt20NativePotential (packet7C3Parameters D)
          packet7C3UVProfile c packet7Gaussian g (j+1) L.val)) := by
    have h0 : (Fin.elim0 : Fin 0 → ℤ × ℤ) = fun _ => 0 := Subsingleton.elim _ _
    have h := nativeOrdinary_kinetic_hasSum_of_groupedCuts (w L) g j (U L) hA hUV
      (fun k hk => hIR k hk.le) hL hLog
      (by simpa only [NativeGroupedPreparedReadAt,h0,finiteWindowTransferWord_zeroTransfer_eq_paired,
        U,finiteWindowOrdinaryAsPlaneWords] using hRead)
      (hAbs.congr (finiteWindowGroupedKineticTerm_eq_paired (w L) (n j) j (U L)))
    exact h.congr_fun fun p => finiteWindowGroupedKineticTerm_eq_paired (w L) (n j) j (U L) p
  have hCap : 1+C₃*B < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,ENNReal.mul_lt_top hC₃ hB⟩
  obtain ⟨hPlaneK,hDiffK,hTorK⟩ := hCuts 1 one_ne_zero (by norm_num)
  have hPlaneK' := hPlaneK.trans_lt (ENNReal.mul_lt_top hC₃ hB)
  have hFine : Tendsto (fun L => Real.pi / T L) l (𝓝 0) :=
    (tendsto_const_nhds (x := Real.pi)).div_atTop hTopT
  have hNative : ∀ᶠ L in l, HasSum (finiteWindowGroupedKineticTerm (w L) (n j) j (U L))
      (nativeKineticTestTwo c L.val (gmt20NativePotential (packet7C3Parameters D)
        packet7C3UVProfile c packet7Gaussian g (j+1) L.val)) := by
    filter_upwards [hIncoming,hReads,hTop.eventually hVac,hTorK,hDiffK.eventually_lt_const ENNReal.zero_lt_top,
      hFine.eventually (Iic_mem_nhds (by positivity : 0 < R/2/2)),
      hTop.eventually_ge_atTop Real.pi,hTop.eventually_ge_atTop ((2*Real.pi/c)*2^j)]
      with L hIn hRead hVacL hTor hPretrim hFineL hPi hSize
    have hMode (p : ℤ × ℤ) (hp : p ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ))) :
        ∃ h : p ∈ irModes c L.val, irEquiv c L.val (⟨p,h⟩,(1 : ℤˣ)) ∈ lowShellModes c L.val j := by
      obtain ⟨h,hLow⟩ := minimalModes_mem_lowShellModes_of_dyadic_size c
        (packet7InitialRadius_pos D) L.property j hSize p (by simpa [or_comm,or_left_comm] using hp)
      exact ⟨h,hLow 1⟩
    apply hReading L hIn.1 hVacL.1 hVacL.2 hSize hIn.2.2 hRead
    exact ((finiteWindowGroupedKinetic_winding_le_of_pretrimMass (w L) (n j) j (U L) V
      κ (κ+η) ρ hκ (by linarith) hρ hFineL hPi hMode
      (by simpa only [massT,weight,inv_one,norm_one,T,R,stagedScale,dirs,K,tor,plane,w,n] using hTor.trans_lt hCap)
      (by simpa only [massT,weight,inv_one,norm_one,T,R,stagedScale,dirs,K,tor,plane,w,n] using hPretrim)
      (by simpa only [massP,weight,inv_one,norm_one,R,stagedScale,dirs,K,plane,w,n] using hPlaneK')).1).of_norm
  have hRatio := nativeStepRatio_succ_eq_of_groupedWinding D g j κ (κ+η) ρ hκ (by linarith) hρ
    U V (1+C₃*B) hCap (by simpa only [massP,weight,inv_one,norm_one,R,stagedScale,dirs,K,plane,w,n] using hPlaneK')
    (by simpa only [massT,weight,inv_one,norm_one,T,R,stagedScale,dirs,K,tor,plane,w,n] using hTorK)
    (by simpa only [massT,weight,inv_one,norm_one,T,R,stagedScale,dirs,K,tor,plane,w,n] using hDiffK) hNative
  refine ⟨hRatio,?_⟩
  intro v' hv'
  let ζ := 1+n (j+1)
  obtain ⟨hPζ,hDζ,hTζ⟩ := hCuts ζ hζ hDiv
  have hPζ' := hPζ.trans_lt (ENNReal.mul_lt_top hC₃ hB)
  let good (L : Side) (u' : ∀ q : SectorWord 0, VM q.1 0) :=
    StagedOrdinaryTorusStepAtRatio D L.val L.property j (n j) (n (j+1)) (u L) u' ∧
    NativeGroupedPreparedReadAt (w L) g (j+1) u'
  have hGood : ∀ᶠ L in l, ∃ u', good L u' := by
    filter_upwards [hIncoming,hReads,hTop.eventually hVac,hTζ,hTopT.eventually_ge_atTop 1]
      with L hIn hRead hVacL hPretrim hPeriod
    obtain ⟨u',hStep,_,hRead'⟩ := HS i g hg L.val L.property j κ ρ hκ hρ (u L)
      hPeriod hζ (hVacL.2 j le_rfl) (hPretrim.trans_lt hCap) hIn.1 hRead hIn.2.1 hIn.2.2
    exact ⟨u',hStep,hRead'⟩
  let u' (L : Side) := if h : ∃ u', good L u' then h.choose else 0
  have hChosen : ∀ᶠ L in l, good L (u' L) := hGood.mono fun L hL =>
    by simpa only [u',dite_eq_left hL] using hL.choose_spec
  refine ⟨u',?_,hChosen.mono fun _ h => h.2⟩
  have hPrice := ENNReal.Tendsto.const_mul (a := C)
    (hDζ.add (by simpa only [zero_mul] using
      ENNReal.Tendsto.mul_const (b := massP ζ) (hWindExp η hη) (Or.inr hPζ'.ne))) (Or.inr hC.ne)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [zero_add,mul_zero] using hPrice) (.of_forall fun _ => zero_le) ?_
  filter_upwards [hChosen,hDζ.eventually_lt_const ENNReal.zero_lt_top] with L hL hDL
  have h := HW D ρ L.val hρ L.property j (n j) (n (j+1)) (u L) v (u' L) v'
  have hu' := hL.1
  unfold StagedOrdinaryTorusStepAtRatio at hu'
  unfold StagedOrdinaryGroupedPlaneStep at hv'
  have hRT : 0 < stagedScale j / 2 * (packet7InitialRadius D/2*L.val) :=
    mul_pos (half_pos hR) (hT L)
  simpa only [stagedScale_succ,nativeJetFamilyMassAt,dite_eq_left hRT,
    massT,massP,weight,ζ,tor,plane,U,T,R,K,dirs,add_sub_cancel_left] using
    h hu' hv' hζ hDL hPζ'

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
