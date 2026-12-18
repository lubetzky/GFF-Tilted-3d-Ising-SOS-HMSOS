-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPhysicalOrdinaryCutoffPrefix
import all TiltedIsing.Impl.RG.SelectedFiniteWindowPhysicalOrdinaryCutoffPrefix
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPhysicalOrdinaryPeriodWinding
public import TiltedIsing.Impl.RG.SelectedFiniteWindowSelectedAuxiliaryWordPeriod
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPreparedWordEnvelope
import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner
import TiltedIsing.Impl.RG.SelectedFiniteWindowPlanePriceLimit
import all TiltedIsing.Impl.RG.SelectedFiniteWindowFixedTorusFibreVariation

/-! # Physical ordinary signed words through both limits -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The physical iterated comparison reaches the same signed grouped
ordinary trajectory as the auxiliary period comparison. At zero coupling
the physical plane words vanish exactly. -/
theorem selectedFiniteWindow_physicalOrdinaryIterated_withPlaneSteps_of_flatBeta
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (κmax Cflat rFlat dZ ε : ℝ) (hε : 0 < ε) (hκmax : 0 < κmax) (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat) (hdZ : 0 < dZ)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^j)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ)
    (hCut : P267RatioCutoffPassage P dZ Z) (hPeriod : P267RatioPeriodPassage P dZ Z)
    (hNative : ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < dZ →
      ∀ j, ‖nativeStepRatio (packet7C3SelectedChart P i) (g : ℂ) j‖ ≤ 1/201) :
    ∃ ρmin > (0 : ℝ), ∀ ρ : ℝ, ρmin ≤ ρ →
      ∃ κ d : ℝ, 0 < κ ∧ κ ≤ κmax ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
        let D := packet7C3SelectedChart P i
        let w (L : ℝ) (hL : 0 < L) (N : ℕ) : Window := ⟨D,L,hL,N⟩
        let T (L : ℝ) := packet7InitialRadius D/2*L
        let word (p : SelectedScalarInputWord) : SectorWord 0 := ⟨p.1.val,p.2,Fin.elim0⟩
        let mass (j : ℕ) (L : ℝ) {f : ℕ} (μ : VM f 0) := if hL : 0 < L then
          letI : Fact (0 < stagedScale j * T L) :=
            ⟨mul_pos (stagedScale_pos j) (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
          ∫⁻ x, referenceUV_torusSteinerWeight (stagedScale j * T L) κ (stagedScale j • x) ∂μ.variation else 0
        ∃ (M : ℕ → PlaneInputIndex → ℝ≥0∞)
          (u : ∀ (L : ℝ), 0 < L → ℕ → ℕ → ∀ q : SectorWord 0, VM q.1 0)
          (U : ℕ → ℝ → ∀ q : SectorWord 0, VM q.1 0) (Y : ℕ → ∀ q : SectorWord 0, VM q.1 0),
          (∀ j p, M j p < ⊤) ∧ (∀ j, (∑' p, envelopeActivity ρ 1 j (M j) p) < ENNReal.ofReal ε) ∧
          (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
            StagedOrdinaryFullTransfer (w L hL N) g (u L hL N) ∧
            ∀ j < jointStop (w L hL N), ∀ p, WordMassAt (w L hL N) κ j L hL (u L hL N j) p ≤ M j p) ∧
          (∀ j, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ p : SelectedScalarInputWord,
            Tendsto (fun N => VectorMeasure.etvDist (u L hL N j (word p)) (U j L (word p))) atTop (𝓝 0)) ∧
          (∀ j (p : SelectedScalarInputWord), Tendsto (fun L => mass j L (U j L (word p) - Y j (word p))) atTop (𝓝 0)) ∧
          (∀ j, ∀ᶠ L : ℝ in atTop, ∀ p : SelectedScalarInputWord,
            mass j L (U j L (word p)) ≤ M j ⟨p.1.val,0,p.2,Fin.elim0⟩) ∧
          ((g = 0 ∧ Y = 0) ∨ finiteWindowCompensatedPlaneSeedRead D g (Y 0) ∧ ∀ j,
            let X := finiteWindowOrdinaryAsPlaneWords (Y j)
            let z := nativeStepRatio D (g : ℂ)
            StagedOrdinaryGroupedPlaneStep D (z j) (1+z (j+1)) j X
              (fun l => (∑' p, finiteWindowGroupedPlaneOrdinaryContact D (z j) (1+z (j+1)) j X l p) -
                finiteWindowKineticContacts (z (j+1)) 0 l) (Y (j+1))) ∧
          ∀ j (p : SelectedScalarInputWord), (∫⁻ x, referencePlanar_steinerWeight κ (stagedScale j • x)
            ∂(Y j (word p)).variation) ≤ M j ⟨p.1.val,0,p.2,Fin.elim0⟩ := by
  classical
  obtain ⟨η,dAux,hη,hηmax,hdAux,HAux⟩ :=
    selectedStagedAuxiliaryWordPeriod_withPlaneSteps_of_flatBeta_and_ratioPassages P D₀ κmax Cflat rFlat dZ
      hκmax hCflat hrFlat hdZ hFlat Z hCut hPeriod
  obtain ⟨ρmin,hρmin,HPhysical⟩ := selectedFiniteWindow_physicalOrdinaryCutoffPrefix_of_flatBeta
    P D₀ Cflat rFlat dZ ε hε hCflat hrFlat hdZ hFlat Z hCut hPeriod hNative
  refine ⟨ρmin,hρmin,?_⟩
  intro ρ hρ
  obtain ⟨κ,κ',α,A,K,dPhysical,hκ,hκη,hκ',hα,hdPhysical,HPhysical⟩ := HPhysical ρ η hρ hη
  refine ⟨κ,min dPhysical dAux,hκ,hκη.trans hηmax,lt_min hdPhysical hdAux,?_⟩
  intro i g hg D w T word mass
  by_cases hg₀ : g = 0
  · subst g
    refine ⟨fun _ _ => 0,fun _ _ _ _ _ => 0,fun _ _ _ => 0,fun _ _ => 0,fun _ _ => ENNReal.zero_lt_top,?_,?_,?_,?_,?_,Or.inl ⟨rfl,rfl⟩,?_⟩
    · simp [envelopeActivity,hε]
    · exact .of_forall fun L hL => .of_forall fun N =>
        ⟨ordinaryFullTransfer_zero _,fun j _ p => ordinaryWordMassAt_zero _ κ j p⟩
    · exact fun _ => .of_forall fun _ _ _ => by simp
    · intro j p
      exact tendsto_const_nhds.congr fun L => by
        by_cases hL : 0 < L <;> simp [mass,hL]
    · exact fun j => .of_forall fun L p => by
        by_cases hL : 0 < L <;> simp [mass,hL]
    · simp
  obtain ⟨M,e,u,hM,he,hActivity,hPhysical,hCutoff⟩ :=
    HPhysical i g (hg.trans_le (min_le_left ..))
  let good (j : ℕ) (L : ℝ) (U : ∀ q : SectorWord 0, VM q.1 0) :=
    ∀ hL : 0 < L, ∀ p : SelectedScalarInputWord,
      Tendsto (fun N => VectorMeasure.etvDist (u L hL N j (word p)) (U (word p))) atTop (𝓝 0)
  let U (j : ℕ) (L : ℝ) := if h : ∃ X, good j L X then h.choose else 0
  have hU (j : ℕ) : ∀ᶠ L : ℝ in atTop, good j L (U j L) := by
    filter_upwards [hCutoff j,eventually_gt_atTop (0 : ℝ)] with L hL hpos
    obtain ⟨X,hX⟩ := hL hpos
    have hx : ∃ X, good j L X := ⟨X,fun hL => hX⟩
    simpa only [U,dif_pos hx] using hx.choose_spec
  obtain ⟨v,V,Y,hAux,hAuxCut,hPlaneSeed,hPlaneSteps,hAuxPeriod⟩ :=
    HAux i g (abs_pos.mpr hg₀) (hg.trans_le (min_le_right ..))
  have hCompare (j : ℕ) (p : SelectedScalarInputWord) :
      Tendsto (fun L => mass j L (U j L (word p) - Y j (word p))) atTop (𝓝 0) := by
    let q := word p
    let V' (L : ℝ) := V j L p.1.val 0 p.2 Fin.elim0
    letI : Nonempty (Slots q.1 0) := ⟨.inl ⟨0,p.1.property.2⟩⟩
    apply stagedOrdinaryPhysicalCutoffPeriod_of_winding_and_auxiliary D κ α hκ.le hα j q p.1.property.2
      u v (fun L => U j L q) V' (Y j q) (e j) (he j)
    · filter_upwards [hPhysical,hU j,hAux,hAuxCut j,packet8_fixedShell_eventually_lt_jointStop D j]
        with L hu hU hv hV hStop
      intro hL
      refine ⟨?_,hU hL p,?_⟩
      · filter_upwards [hu hL,hv hL] with N hu hv
        have hN := hStop hL N
        obtain ⟨v',hS,hB,hDef⟩ := hu.2.2 (abs_pos.mpr hg₀)
        obtain ⟨κv,ρv,Av,Kv,hBv⟩ := hv.2
        have heq := StagedOrdinaryGroupedPlaneBudget.plane_eq_of_compensatedSeed hS hv.1 hB hBv j hN
        simpa only [stagedOrdinaryInputDefect,heq] using hDef j hN
      · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hV hL p) (fun _ => bot_le) fun N => ?_
        rw [VectorMeasure.etvDist,← lintegral_one]
        exact lintegral_mono fun x => referencePlanar_steinerWeight_one_le η hη.le (stagedScale j • x)
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hAuxPeriod j p)
        (fun _ => bot_le) fun L => ?_
      by_cases hL : 0 < L
      · letI : Fact (0 < stagedScale j * T L) :=
          ⟨mul_pos (stagedScale_pos j) (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
        simp only [mass,dite_eq_left hL]
        exact lintegral_mono fun x =>
          (referenceTorus_torusSteinerWeight_mono _ hκη _).trans
            (referencePlanar_torusSteinerWeight_le_planar _ η hη.le _)
      · simp [mass,hL]
  have hPrice (j : ℕ) : ∀ᶠ L : ℝ in atTop, ∀ p : SelectedScalarInputWord,
      mass j L (U j L (word p)) ≤ M j ⟨p.1.val,0,p.2,Fin.elim0⟩ := by
    filter_upwards [hPhysical,hU j,packet8_fixedShell_eventually_lt_jointStop D j,eventually_gt_atTop (0 : ℝ)]
      with L hP hU hStop hL p
    let q := word p
    letI : Nonempty (Slots q.1 0) := ⟨.inl ⟨0,p.1.property.2⟩⟩
    letI : Fact (0 < stagedScale j*T L) :=
      ⟨mul_pos (stagedScale_pos j) (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
    let W (x : Pos q.1 0) := referenceUV_torusSteinerWeight (stagedScale j*T L) κ (stagedScale j • x)
    let e := M j ⟨p.1.val,0,p.2,Fin.elim0⟩
    have hT : Tendsto (fun N => ∫⁻ x, W x ∂(u L hL N j q - U j L q).variation) atTop (𝓝 0) :=
      fixedTorusSteinerVariation_tendsto_of_etvDist (T L) κ (stagedScale j) _ _ (hU hL p)
    have hBound : ∀ᶠ N : ℕ in atTop, (∫⁻ x, W x ∂(u L hL N j q).variation) ≤ e :=
      (hP hL).mono fun N hN => hN.2.1 j (hStop hL N) ⟨p.1.val,0,p.2,Fin.elim0⟩
    have hPlus := (tendsto_const_nhds (x := e)).add hT
    rw [add_zero] at hPlus
    simp only [mass,dite_eq_left hL]
    apply ge_of_tendsto hPlus
    filter_upwards [hBound] with N hN
    have hSplit : (U j L q).variation ≤ (u L hL N j q).variation + (u L hL N j q - U j L q).variation := by
      have h := VectorMeasure.variation_add_le (μ := u L hL N j q) (ν := U j L q - u L hL N j q)
      rwa [add_sub_cancel,← VectorMeasure.variation_neg (U j L q - u L hL N j q),neg_sub] at h
    exact ((lintegral_mono' hSplit le_rfl).trans_eq (lintegral_add_measure _ _ _)).trans (add_le_add hN le_rfl)
  refine ⟨M,u,U,Y,hM,hActivity,
    hPhysical.mono (fun _ hL hpos => (hL hpos).mono fun _ h => ⟨h.1,h.2.1⟩),hU,hCompare,hPrice,Or.inr ⟨hPlaneSeed,hPlaneSteps⟩,?_⟩
  intro j p
  let q := word p
  let Side := {L : ℝ // 0 < L}
  let l : Filter Side := comap Subtype.val atTop
  haveI : l.NeBot := comap_val_atTop_neBot
  haveI : Nonempty (Slots q.1 0) := ⟨.inl ⟨0,p.1.property.2⟩⟩
  let T' (L : Side) : Ioi (0 : ℝ) := ⟨T L.val,mul_pos (packet7InitialRadius_half_pos D) L.property⟩
  have hL : Tendsto (Subtype.val : Side → ℝ) l atTop := tendsto_comap
  have hT : Tendsto (fun L => (T' L).val) l atTop :=
    (tendsto_id.const_mul_atTop (packet7InitialRadius_half_pos D)).comp hL
  have hVar : Tendsto (fun L : Side => (Y j q - U j L.val q).variation univ) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ((hCompare j p).comp hL)
      (fun _ => bot_le) fun L => ?_
    letI : Fact (0 < stagedScale j*T L.val) :=
      ⟨mul_pos (stagedScale_pos j) (T' L).property⟩
    rw [show Y j q - U j L.val q = -(U j L.val q - Y j q) by abel,
      VectorMeasure.variation_neg,← lintegral_one]
    simp only [Function.comp_apply,mass,dite_eq_left L.property]
    exact lintegral_mono fun x =>
      referenceUV_torusSteinerWeight_one_le (stagedScale j * T L.val) κ hκ.le (stagedScale j • x)
  refine finiteWindowPlaneSteiner_mass_le_of_periodVariation T' hT (stagedScale j) κ
    (stagedScale_pos j) hκ.le (fun L => U j L.val q) (Y j q) hVar _ ?_
  exact (hL.eventually (hPrice j)).mono fun L hL => by
    simpa only [mass,dite_eq_left L.property] using hL p

/-- The physical prepared ordinary words carry their signed reads through
the UV and period limits on the same selected trajectory. The comparison
to the plane uses the signed winding bound of that trajectory. -/
theorem selectedFiniteWindow_physicalOrdinaryIterated_of_flatBeta
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (κmax Cflat rFlat dZ ε : ℝ) (hε : 0 < ε) (hκmax : 0 < κmax) (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat) (hdZ : 0 < dZ)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^j)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ)
    (hCut : P267RatioCutoffPassage P dZ Z) (hPeriod : P267RatioPeriodPassage P dZ Z)
    (hNative : ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < dZ →
      ∀ j, ‖nativeStepRatio (packet7C3SelectedChart P i) (g : ℂ) j‖ ≤ 1/201) :
    ∃ ρmin > (0 : ℝ), ∀ ρ : ℝ, ρmin ≤ ρ →
      ∃ κ d : ℝ, 0 < κ ∧ κ ≤ κmax ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
        let D := packet7C3SelectedChart P i
        let w (L : ℝ) (hL : 0 < L) (N : ℕ) : Window := ⟨D,L,hL,N⟩
        let T (L : ℝ) := packet7InitialRadius D/2*L
        let word (p : SelectedScalarInputWord) : SectorWord 0 := ⟨p.1.val,p.2,Fin.elim0⟩
        let mass (j : ℕ) (L : ℝ) {f : ℕ} (μ : VM f 0) := if hL : 0 < L then
          letI : Fact (0 < stagedScale j * T L) :=
            ⟨mul_pos (stagedScale_pos j) (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
          ∫⁻ x, referenceUV_torusSteinerWeight (stagedScale j * T L) κ (stagedScale j • x) ∂μ.variation else 0
        ∃ (M : ℕ → PlaneInputIndex → ℝ≥0∞)
          (u : ∀ (L : ℝ), 0 < L → ℕ → ℕ → ∀ q : SectorWord 0, VM q.1 0)
          (U : ℕ → ℝ → ∀ q : SectorWord 0, VM q.1 0) (Y : ℕ → ∀ q : SectorWord 0, VM q.1 0),
          (∀ j p, M j p < ⊤) ∧ (∀ j, (∑' p, envelopeActivity ρ 1 j (M j) p) < ENNReal.ofReal ε) ∧
          (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
            StagedOrdinaryFullTransfer (w L hL N) g (u L hL N) ∧
            ∀ j < jointStop (w L hL N), ∀ p, WordMassAt (w L hL N) κ j L hL (u L hL N j) p ≤ M j p) ∧
          (∀ j, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ p : SelectedScalarInputWord,
            Tendsto (fun N => VectorMeasure.etvDist (u L hL N j (word p)) (U j L (word p))) atTop (𝓝 0)) ∧
          (∀ j (p : SelectedScalarInputWord), Tendsto (fun L => mass j L (U j L (word p) - Y j (word p))) atTop (𝓝 0)) ∧
          (∀ j, ∀ᶠ L : ℝ in atTop, ∀ p : SelectedScalarInputWord,
            mass j L (U j L (word p)) ≤ M j ⟨p.1.val,0,p.2,Fin.elim0⟩) ∧
          ∀ j (p : SelectedScalarInputWord), (∫⁻ x, referencePlanar_steinerWeight κ (stagedScale j • x)
            ∂(Y j (word p)).variation) ≤ M j ⟨p.1.val,0,p.2,Fin.elim0⟩ := by
  obtain ⟨ρmin, hρmin, H⟩ := selectedFiniteWindow_physicalOrdinaryIterated_withPlaneSteps_of_flatBeta
    P D₀ κmax Cflat rFlat dZ ε hε hκmax hCflat hrFlat hdZ hFlat Z hCut hPeriod hNative
  refine ⟨ρmin, hρmin, ?_⟩
  intro ρ hρ
  obtain ⟨κ, d, hκ, hcap, hd, H⟩ := H ρ hρ
  refine ⟨κ, d, hκ, hcap, hd, ?_⟩
  intro i g hg D w T word mass
  obtain ⟨M,u,U,Y,hM,hAct,hRows,hUV,hPeriod,hPhysical,_,hPlane⟩ := H i g hg
  exact ⟨M,u,U,Y,hM,hAct,hRows,hUV,hPeriod,hPhysical,hPlane⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
