-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowSharedRecurrenceChecklist
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCap
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryFirstState
public import TiltedIsing.Impl.RG.FiniteWindowStagedSeminorm
public import TiltedIsing.Impl.RG.StoppedRemergeShortLagInnerR0Cap
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPhysicalRows
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedKineticPassage
import TiltedIsing.Impl.RG.SelectedFiniteWindowFlatBetaCeiling
import TiltedIsing.Impl.RG.SelectedFiniteWindowMovingPlaneWordStep
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPreparedWordRead
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCutoffSeedAlignment
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryRatioCutoff
import TiltedIsing.Impl.RG.SelectedFiniteWindowFirstRatioRealPeriod
import TiltedIsing.Impl.RG.SelectedFiniteWindowFirstRatioLinear
import TiltedIsing.Impl.RG.FiniteWindowTwoSourceSignedDictionary
import TiltedIsing.Impl.RG.ReferencePlanarWeightMonotone
import all TiltedIsing.Impl.Reference.FreeRun
import all TiltedIsing.Impl.Reference.SelectedUVStart

/-! # The cutoff limits of the stopped ordinary ratios -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- The spatial exponent of the fixed-period prepared word limits
can be chosen before the degree floor and the activity ceiling. -/
theorem selectedStagedPreparedWordCutoffLimits_of_flatBeta_withFixedSpatialExponent
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (κmax : ℝ) (hκmax : 0 < κmax)
    (Cflat rFlat : ℝ) (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^j) :
    ∃ κ κ' : ℝ, 0 < κ ∧ κ ≤ κmax ∧
    ∀ degreeFloor activityCap : ℝ, 0 < activityCap →
    ∃ ρ Alinear K d A θ : ℝ, 0 < d ∧ 0 < A ∧ 0 < θ ∧ degreeFloor ≤ A ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d → 0 < |g| →
      let D := packet7C3SelectedChart P i
      let w (L : ℝ) (hL : 0 < L) (N : ℕ) : Window := ⟨D,L,hL,N⟩
      let word (Y : SelectedPlaneWords) (q : SelectedScalarInputWord) := Y q.1.val 0 q.2 Fin.elim0
      let mass (j : ℕ) {f : ℕ} (μ : VM f 0) :=
        ∫⁻ x, referencePlanar_steinerWeight κ (stagedScale j • x) ∂μ.variation
      ∃ (M : ℕ → PlaneInputIndex → ℝ≥0∞)
        (E : ℕ → (Σ r, FiniteWindowGroupedCutIndex r) → ℝ≥0∞)
        (v : ∀ L : ℝ, 0 < L → ℕ → ℕ → ∀ q : SectorWord 0, VM q.1 0),
        (∀ j q, M j q < ⊤) ∧
        (∀ j, (∑' q, envelopeActivity A 1 j (M j) q) ≤ ENNReal.ofReal activityCap ∧
          ENNReal.ofReal θ*(2*∑' q, envelopeActivity A 1 j (M j) q) ≤ (2 : ℝ≥0∞)⁻¹ ∧
          (∑' p, E j p) < ⊤) ∧
        (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
          FiniteWindowCompensatedPlaneSeedFibres (w L hL N) g (v L hL N 0) ∧
          StagedOrdinaryGroupedPlaneBudget (w L hL N) g κ' ρ Alinear K (v L hL N)) ∧
        (∀ j, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
          ∃ (V : SelectedPlaneWords) (z₀ z₁ : ℂ),
            Tendsto (fun N => zAt (w L hL N) g j) atTop (𝓝 z₀) ∧
            Tendsto (fun N => zAt (w L hL N) g (j+1)) atTop (𝓝 z₁) ∧
            ‖z₀‖ ≤ 1/201 ∧ ‖z₁‖ ≤ 1/201 ∧
            (∀ q, mass j (word V q) ≤ M j ⟨q.1.val,0,q.2,Fin.elim0⟩) ∧
            (∀ q, Tendsto (fun N => mass j
              (word (finiteWindowOrdinaryAsPlaneWords (v L hL N j)) q - word V q)) atTop (𝓝 0)) ∧
            (0 < j → z₁ = -(∑' p, finiteWindowGroupedKineticPlaneRead D z₀ j V p) /
              ((packet7C3Parameters D).sqrtDisc : ℂ) ∧
              ∀ p, ‖finiteWindowGroupedKineticPlaneRead D z₀ j V p‖ₑ ≤ E j p)) ∧
        ∀ j, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
          ∃ (V : SelectedPlaneWords) (v' : ∀ q : SectorWord 0, VM q.1 0) (z₀ z₁ : ℂ),
            Tendsto (fun N => zAt (w L hL N) g j) atTop (𝓝 z₀) ∧
            Tendsto (fun N => zAt (w L hL N) g (j+1)) atTop (𝓝 z₁) ∧
            (∀ q, Tendsto (fun N => mass j
              (word (finiteWindowOrdinaryAsPlaneWords (v L hL N j)) q - word V q)) atTop (𝓝 0)) ∧
            (∀ q, Tendsto (fun N => mass (j+1)
              (word (finiteWindowOrdinaryAsPlaneWords (v L hL N (j+1))) q -
                word (finiteWindowOrdinaryAsPlaneWords v') q)) atTop (𝓝 0)) ∧
            StagedOrdinaryGroupedPlaneStep D z₀ (1+z₁) j V
              (fun l => (∑' p, finiteWindowGroupedPlaneOrdinaryContact D z₀ (1+z₁) j V l p) -
                finiteWindowKineticContacts z₁ 0 l) v' := by
  classical
  obtain ⟨κM,Γ,θ,hκM,hΓ,hθ,HM⟩ := selectedStagedPlaneWordLimit_succ_of_movingWords P
  obtain ⟨κR,κ',hκR,_,HR⟩ := selectedStagedStoppedPreparedWordRead_of_flatBeta_withFixedSpatialExponent
    P D₀ Cflat rFlat hCflat hrFlat hFlat
  obtain ⟨κS,_,dS,hκS,_,hdS,HS⟩ := selectedStagedSeed_cutoffVariation_of_planeFibres P 1 le_rfl
  obtain ⟨κC,hκC,HC⟩ := finiteWindowGroupedKineticPlaneRead_tendsto_of_wordVariation P
  obtain ⟨d₁,hd₁,H₁⟩ := selectedFiniteWindow_zAt_one_cutoff_then_realPeriod P
  let widths := Icc (s.val/(4*(1+b*s.val))) (1/2 : ℝ)
  have hWidths : widths ⊆ Ioi 0 := fun _ hx => lt_of_lt_of_le
    (div_pos s.property (mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg one_pos (mul_nonneg P.hb.le s.property.le)))) hx.1
  obtain ⟨γ,hγ,H₀⟩ := finiteWindow_zAt_zero_cutoff_then_period_on_compact widths isCompact_Icc hWidths
  let k := min (min κM κC) (min κR κS)
  let κ := min k κmax
  have hk : κ ≤ k := min_le_left ..
  have hκ : 0 < κ := lt_min (lt_min (lt_min hκM hκC) (lt_min hκR hκS)) hκmax
  have hκM' : κ ≤ κM := hk.trans ((min_le_left ..).trans (min_le_left ..))
  have hκC' : κ ≤ κC := hk.trans ((min_le_left ..).trans (min_le_right ..))
  have hκR' : κ ≤ κR := hk.trans ((min_le_right ..).trans (min_le_left ..))
  have hκS' : κ ≤ κS := hk.trans ((min_le_right ..).trans (min_le_right ..))
  refine ⟨κ,κ',hκ,min_le_right ..,?_⟩
  intro degreeFloor activityCap hActivityCap
  let δ := 1/(4*(1+θ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨A,ρ,Alinear,K,dR,hA,hdR,HR⟩ := HR (max degreeFloor (16*Real.sqrt Γ))
    (min δ activityCap) (lt_min hδ hActivityCap)
  let d := min (min dR dS) (min d₁ (γ*s.val^2))
  have hd : 0 < d := lt_min (lt_min hdR hdS) (lt_min hd₁ (mul_pos hγ (pow_pos s.property _)))
  have hAΓ : 16*Real.sqrt Γ ≤ A := (le_max_right ..).trans hA
  have hApos : 0 < A := (mul_pos (by norm_num : (0 : ℝ) < 16)
    (Real.sqrt_pos.mpr (zero_lt_one.trans_le hΓ))).trans_le hAΓ
  refine ⟨ρ,Alinear,K,d,A,θ,hd,hApos,hθ,(le_max_left ..).trans hA,?_⟩
  intro i g hg hgPos D w word mass
  obtain ⟨M,E,hM,hAct,hE,hPrice,hTables⟩ := HR i g hgPos
    (hg.trans_le ((min_le_left ..).trans (min_le_left ..)))
  obtain ⟨_,_,hSeed⟩ := HS i g (hg.trans_le ((min_le_left ..).trans (min_le_right ..)))
  obtain ⟨Z₁,h₁,_⟩ := H₁ i g (hg.trans_le ((min_le_right ..).trans (min_le_left ..)))
  have hgγ : ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ < γ := by
    have h := norm_selected_div_discriminant_le P i (g : ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs] at h
    exact h.trans_lt ((div_lt_iff₀ (pow_pos s.property _)).mpr
      (hg.trans_le ((min_le_right ..).trans (min_le_right ..))))
  obtain ⟨Z₀,h₀,_⟩ := H₀ D (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2 g hgγ
  have hBudgetSmall (j : ℕ) :
      ENNReal.ofReal θ * (2 * ∑' q, envelopeActivity A 1 j (M j) q) ≤ (2 : ℝ≥0∞)⁻¹ := by
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl ((hAct j).trans (ENNReal.ofReal_le_ofReal (min_le_left ..))))).trans ?_
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul hθ.le, ← ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ))]
    apply ENNReal.ofReal_le_ofReal
    rw [show θ*(2*δ) = (2*θ)/(4*(1+θ)) by dsimp [δ]; ring,
      div_le_iff₀ (by positivity)]
    linarith
  let Good (L : ℝ) (hL : 0 < L) (N : ℕ) (v : ℕ → ∀ q : SectorWord 0, VM q.1 0) :=
    FiniteWindowCompensatedPlaneSeedFibres (w L hL N) g (v 0) ∧
    StagedOrdinaryGroupedPlaneBudget (w L hL N) g κ' ρ Alinear K v ∧
    (∀ j < jointStop (w L hL N), ∀ q : SelectedScalarInputWord,
      (∫⁻ y, referencePlanar_steinerWeight κR (stagedScale j • y)
        ∂(v j ⟨q.1.val,q.2,Fin.elim0⟩).variation) ≤ M j ⟨q.1.val,0,q.2,Fin.elim0⟩) ∧
    ∀ j, 0 < j → j < jointStop (w L hL N) →
      ‖zAt (w L hL N) g j‖ < 1/4 ∧
      Tendsto (fun T : ℝ => nativeKineticTestTwo (packet7InitialRadius D) T (ordinary (w L hL N) g (j+1) T))
        atTop (𝓝 (∑' p, finiteWindowGroupedKineticPlaneRead D (zAt (w L hL N) g j) j
          (finiteWindowOrdinaryAsPlaneWords (v j)) p))
  let v (L : ℝ) (hL : 0 < L) (N : ℕ) :=
    if h : ∃ v, Good L hL N v then h.choose else 0
  have hGood : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N in atTop, Good L hL N (v L hL N) := by
    filter_upwards [hTables] with L hL
    intro hpos
    filter_upwards [hL hpos] with N hN
    have h : ∃ v, Good L hpos N v := hN
    simpa only [v,dite_eq_left h] using h.choose_spec
  let U (L : ℝ) (hL : 0 < L) (N j : ℕ) := finiteWindowOrdinaryAsPlaneWords (v L hL N j)
  let massAt (κ : ℝ) (j : ℕ) {f : ℕ} (μ : VM f 0) :=
    ∫⁻ x, referencePlanar_steinerWeight κ (stagedScale j • x) ∂μ.variation
  have hMono {f : ℕ} (hf : 0 < f) (j : ℕ) (κ' : ℝ) (hc : κ ≤ κ') (μ : VM f 0) :
      massAt κ j μ ≤ massAt κ' j μ := by
    let : Nonempty (Slots f 0) := ⟨.inl ⟨0,hf⟩⟩
    exact lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter κ' κ hc (stagedScale j • x)
  let Depth (j : ℕ) := ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      ∃ (V : SelectedPlaneWords) (z₀ z₁ : ℂ),
        Tendsto (fun N => zAt (w L hL N) g j) atTop (𝓝 z₀) ∧
        Tendsto (fun N => zAt (w L hL N) g (j+1)) atTop (𝓝 z₁) ∧
        (∀ q, Tendsto (fun N => massAt κ j (word (U L hL N j) q - word V q)) atTop (𝓝 0)) ∧
        (0 < j → z₁ = -(∑' p, finiteWindowGroupedKineticPlaneRead D z₀ j V p) /
              ((packet7C3Parameters D).sqrtDisc : ℂ) ∧
          ∀ p, ‖finiteWindowGroupedKineticPlaneRead D z₀ j V p‖ₑ ≤ E j p)
  let next (j : ℕ) (z : ℂ) (V : SelectedPlaneWords) :=
    -(∑' p, finiteWindowGroupedKineticPlaneRead D z j V p) / ((packet7C3Parameters D).sqrtDisc : ℂ)
  let Edge (j : ℕ) := ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
    ∃ (V : SelectedPlaneWords) (v' : ∀ q : SectorWord 0, VM q.1 0) (z₀ z₁ : ℂ),
      Tendsto (fun N => zAt (w L hL N) g j) atTop (𝓝 z₀) ∧
      Tendsto (fun N => zAt (w L hL N) g (j+1)) atTop (𝓝 z₁) ∧
      Tendsto (fun N => zAt (w L hL N) g (j+2)) atTop
        (𝓝 (next (j+1) z₁ (finiteWindowOrdinaryAsPlaneWords v'))) ∧
      (∀ p, ‖finiteWindowGroupedKineticPlaneRead D z₁ (j+1) (finiteWindowOrdinaryAsPlaneWords v') p‖ₑ ≤
        E (j+1) p) ∧
      (∀ q, Tendsto (fun N => massAt κ j (word (U L hL N j) q - word V q)) atTop (𝓝 0)) ∧
      (∀ q, Tendsto (fun N => massAt κ (j+1) (word (U L hL N (j+1)) q -
        word (finiteWindowOrdinaryAsPlaneWords v') q)) atTop (𝓝 0)) ∧
      StagedOrdinaryGroupedPlaneStep D z₀ (1+z₁) j V
        (fun l => (∑' p, finiteWindowGroupedPlaneOrdinaryContact D z₀ (1+z₁) j V l p) -
          finiteWindowKineticContacts z₁ 0 l) v'
  have hBase : Depth 0 := by
    filter_upwards [hGood,h₀,h₁,hSeed] with L hGoodL h0 h1 hSeedL
    intro hL
    obtain ⟨V,_,hDiff⟩ := hSeedL hL
    refine ⟨V,Z₀ L,Z₁ L,h0 hL,h1 hL,?_,fun h => (Nat.lt_irrefl 0 h).elim⟩
    intro q
    have h := hDiff (fun N => v L hL N 0) ((hGoodL hL).mono fun _ h => h.1) q
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun N => massAt κS 0 (word (U L hL N 0) q - word V q)) atTop (𝓝 0)
        from by simpa only [massAt,word,U,stagedScale,pow_zero,inv_one,one_smul,
          finiteWindowOrdinaryAsPlaneWords] using h)
      (fun _ => zero_le) (fun _ => hMono q.1.property.2 0 κS hκS' _)
  have hEdge (j : ℕ) (ih : Depth j) : Edge j := by
    filter_upwards [hGood,ih,packet8_fixedShell_eventually_lt_jointStop D (j+1)]
      with L hGoodL hOld hStop
    intro hL
    obtain ⟨V,z₀,z₁,hz,hZ,hDiff,_⟩ := hOld hL
    have hGuard : ∀ᶠ N in atTop, ‖zAt (w L hL N) g j‖ ≤ 1/201 ∧
        ‖zAt (w L hL N) g (j+1)‖ ≤ 1/201 := by
      filter_upwards [hGoodL hL] with N hN
      obtain ⟨_,_,_,_,_,_,_,hG,_,_⟩ := hN.2.1
      exact ⟨(hG j ((Nat.lt_succ_self j).trans (hStop hL N))).2.1,
        (hG (j+1) (hStop hL N)).2.1⟩
    have hSize (k : ℕ) (hk : k ≤ j+1) : ∀ᶠ N in atTop, ∀ q : SelectedScalarInputWord,
        massAt κ k (word (U L hL N k) q) ≤ M k ⟨q.1.val,0,q.2,Fin.elim0⟩ := by
      filter_upwards [hGoodL hL] with N hN q
      exact (hMono q.1.property.2 k κR hκR' _).trans (hN.2.2.1 k (hk.trans_lt (hStop hL N)) q)
    have hV (q : SelectedScalarInputWord) :
        massAt κ j (word V q) ≤ M j ⟨q.1.val,0,q.2,Fin.elim0⟩ :=
      weightedVariationMass_le_of_fixedWordLimit _ _ _ _
        ((hSize j (Nat.le_succ j)).mono fun _ h => h q) (hDiff q)
    have hStep : ∀ᶠ N in atTop,
        let w := w L hL N
        let y := U L hL N j
        let z := zAt w g j
        let Z := zAt w g (j+1)
        StagedOrdinaryGroupedPlaneStep D z (1+Z) j y
          (fun l => (∑' p, finiteWindowGroupedPlaneOrdinaryContact D z (1+Z) j y l p) -
            finiteWindowKineticContacts Z 0 l) (v L hL N (j+1)) := by
      filter_upwards [hGoodL hL] with N hN
      obtain ⟨_,_,_,_,_,_,_,_,_,hEdges⟩ := hN.2.1
      exact (hEdges j (hStop hL N)).2.2.1
    obtain ⟨v₁,hEdge₁,hDiff₁⟩ := HM i j κ A hκ hκM' hAΓ atTop
      (fun N => zAt (w L hL N) g j) (fun N => zAt (w L hL N) g (j+1)) z₀ z₁
      (fun N => U L hL N j) V (fun N => v L hL N (j+1)) (M j) (hM j)
      ((hAct j).trans_lt ENNReal.ofReal_lt_top) (hBudgetSmall j)
      (le_of_tendsto hz.norm (hGuard.mono fun _ h => h.1))
      (le_of_tendsto hZ.norm (hGuard.mono fun _ h => h.2))
      hz hZ hGuard hV (hSize j (Nat.le_succ j)) hDiff hStep
    let V₁ := finiteWindowOrdinaryAsPlaneWords v₁
    have hDiff' (q : SelectedScalarInputWord) :
        Tendsto (fun N => massAt κ (j+1) (word (U L hL N (j+1)) q - word V₁ q)) atTop (𝓝 0) :=
      hDiff₁ q
    have hV₁ (q : SelectedScalarInputWord) :
        massAt κ (j+1) (word V₁ q) ≤ M (j+1) ⟨q.1.val,0,q.2,Fin.elim0⟩ :=
      weightedVariationMass_le_of_fixedWordLimit _ _ _ _
        ((hSize (j+1) le_rfl).mono fun _ h => h q) (hDiff' q)
    have hFree : ‖nativeStepRatio D 0 (j+1)‖ ≤ 1/4 := by
      have h : 1 + nativeStepRatio D 0 (j+1) = 1 := nativeDivisor_zero_coupling D (j+1)
      rw [add_eq_left] at h
      rw [h,norm_zero]
      norm_num
    have hAtRead : ∀ᶠ N in atTop,
        (∀ p, ‖finiteWindowGroupedKineticPlaneRead D (zAt (w L hL N) g (j+1)) (j+1)
          (U L hL N (j+1)) p‖ₑ ≤ E (j+1) p) ∧
        Tendsto (fun T : ℝ => nativeKineticTestTwo (packet7InitialRadius D) T
          (ordinary (w L hL N) g (j+2) T)) atTop
            (𝓝 (∑' p, finiteWindowGroupedKineticPlaneRead D (zAt (w L hL N) g (j+1))
              (j+1) (U L hL N (j+1)) p)) := by
      filter_upwards [hGoodL hL] with N hN
      have hRead := hN.2.2.2 (j+1) (Nat.succ_pos j) (hStop hL N)
      exact ⟨hPrice (j+1) _ _ hRead.1 (hN.2.2.1 (j+1) (hStop hL N)),hRead.2⟩
    obtain ⟨_,hSum,hOutPrice⟩ := HC i 0 (j+1) κ hκ hκC' atTop
      (fun N => zAt (w L hL N) g (j+1)) z₁ (fun N => U L hL N (j+1)) V₁
      (fun q => M (j+1) ⟨q.1.val,0,q.2,Fin.elim0⟩) (E (j+1)) hFree
      ((le_of_tendsto hZ.norm (hGuard.mono fun _ h => h.2)).trans (by norm_num))
      hZ (hGuard.mono fun _ h => h.2.trans (by norm_num)) (fun q => hM _ _)
      hV₁ (hSize (j+1) le_rfl) hDiff' ((hE _).trans_lt ENNReal.ofReal_lt_top).ne
      (hAtRead.mono fun _ h => h.1)
    have hNext := (hSum.neg.div_const ((packet7C3Parameters D).sqrtDisc : ℂ)).congr'
      (hAtRead.mono fun N hN => (finiteWindow_zAt_succ_eq_of_tendsto_kinetic (w L hL N)
        g (j+1) hN.2).symm)
    exact ⟨V,v₁,z₀,z₁,hz,hZ,hNext,hOutPrice,hDiff,hDiff',hEdge₁⟩
  have hInd (j : ℕ) : Depth j := by
    induction j with
    | zero => exact hBase
    | succ j ih =>
      filter_upwards [hEdge j ih] with L hL
      intro hpos
      obtain ⟨_,v',_,z₁,_,hZ₁,hZ₂,hOutPrice,_,hDiff,_⟩ := hL hpos
      exact ⟨finiteWindowOrdinaryAsPlaneWords v',z₁,_,hZ₁,hZ₂,hDiff,fun _ => ⟨rfl,hOutPrice⟩⟩
  refine ⟨M,E,v,hM,fun j => ⟨(hAct j).trans (ENNReal.ofReal_le_ofReal (min_le_right ..)),hBudgetSmall j,
    (hE j).trans_lt ENNReal.ofReal_lt_top⟩,?_,?_,?_⟩
  · filter_upwards [hGood] with L hL
    exact fun hpos => (hL hpos).mono fun _ h => ⟨h.1,h.2.1⟩
  · intro j
    filter_upwards [hInd j,hGood,packet8_fixedShell_eventually_lt_jointStop D (j+1)] with L hL hGoodL hStop
    intro hpos
    obtain ⟨V,z₀,z₁,hz,hZ,hDiff,hK⟩ := hL hpos
    have hG : ∀ᶠ N in atTop, ‖zAt (w L hpos N) g j‖ ≤ 1/201 ∧
        ‖zAt (w L hpos N) g (j+1)‖ ≤ 1/201 := by
      filter_upwards [hGoodL hpos] with N hN
      obtain ⟨_,_,_,_,_,_,_,hGuard,_,_⟩ := hN.2.1
      exact ⟨(hGuard j ((Nat.lt_succ_self j).trans (hStop hpos N))).2.1,
        (hGuard (j+1) (hStop hpos N)).2.1⟩
    refine ⟨V,z₀,z₁,hz,hZ,le_of_tendsto hz.norm (hG.mono fun _ h => h.1),
      le_of_tendsto hZ.norm (hG.mono fun _ h => h.2),?_,hDiff,hK⟩
    intro q
    apply weightedVariationMass_le_of_fixedWordLimit _ (fun N => word (U L hpos N j) q) _ _ ?_ (hDiff q)
    filter_upwards [hGoodL hpos] with N hN
    exact (hMono q.1.property.2 j κR hκR' _).trans (hN.2.2.1 j ((Nat.lt_succ_self j).trans (hStop hpos N)) q)
  · intro j
    filter_upwards [hEdge j (hInd j)] with L hL
    intro hpos
    obtain ⟨V,v',z₀,z₁,hz,hZ,_,_,hDiff,hDiff',hStep⟩ := hL hpos
    exact ⟨V,v',z₀,z₁,hz,hZ,hDiff,hDiff',hStep⟩

/-- The cutoff-free ratio exists at every fixed depth on the selected
stopped family. The induction takes the next kinetic limit before
localizing the outgoing Taylor branches. -/
theorem selectedStagedPreparedWordCutoffLimits_of_flatBeta
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (κmax degreeFloor activityCap : ℝ) (hκmax : 0 < κmax) (hActivityCap : 0 < activityCap)
    (Cflat rFlat : ℝ) (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^j) :
    ∃ κ κ' ρ Alinear K d A θ : ℝ, 0 < κ ∧ κ ≤ κmax ∧ 0 < d ∧ 0 < A ∧ 0 < θ ∧ degreeFloor ≤ A ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d → 0 < |g| →
      let D := packet7C3SelectedChart P i
      let w (L : ℝ) (hL : 0 < L) (N : ℕ) : Window := ⟨D,L,hL,N⟩
      let word (Y : SelectedPlaneWords) (q : SelectedScalarInputWord) := Y q.1.val 0 q.2 Fin.elim0
      let mass (j : ℕ) {f : ℕ} (μ : VM f 0) :=
        ∫⁻ x, referencePlanar_steinerWeight κ (stagedScale j • x) ∂μ.variation
      ∃ (M : ℕ → PlaneInputIndex → ℝ≥0∞)
        (E : ℕ → (Σ r, FiniteWindowGroupedCutIndex r) → ℝ≥0∞)
        (v : ∀ L : ℝ, 0 < L → ℕ → ℕ → ∀ q : SectorWord 0, VM q.1 0),
        (∀ j q, M j q < ⊤) ∧
        (∀ j, (∑' q, envelopeActivity A 1 j (M j) q) ≤ ENNReal.ofReal activityCap ∧
          ENNReal.ofReal θ*(2*∑' q, envelopeActivity A 1 j (M j) q) ≤ (2 : ℝ≥0∞)⁻¹ ∧
          (∑' p, E j p) < ⊤) ∧
        (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
          FiniteWindowCompensatedPlaneSeedFibres (w L hL N) g (v L hL N 0) ∧
          StagedOrdinaryGroupedPlaneBudget (w L hL N) g κ' ρ Alinear K (v L hL N)) ∧
        (∀ j, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
          ∃ (V : SelectedPlaneWords) (z₀ z₁ : ℂ),
            Tendsto (fun N => zAt (w L hL N) g j) atTop (𝓝 z₀) ∧
            Tendsto (fun N => zAt (w L hL N) g (j+1)) atTop (𝓝 z₁) ∧
            ‖z₀‖ ≤ 1/201 ∧ ‖z₁‖ ≤ 1/201 ∧
            (∀ q, mass j (word V q) ≤ M j ⟨q.1.val,0,q.2,Fin.elim0⟩) ∧
            (∀ q, Tendsto (fun N => mass j
              (word (finiteWindowOrdinaryAsPlaneWords (v L hL N j)) q - word V q)) atTop (𝓝 0)) ∧
            (0 < j → z₁ = -(∑' p, finiteWindowGroupedKineticPlaneRead D z₀ j V p) /
              ((packet7C3Parameters D).sqrtDisc : ℂ) ∧
              ∀ p, ‖finiteWindowGroupedKineticPlaneRead D z₀ j V p‖ₑ ≤ E j p)) ∧
        ∀ j, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
          ∃ (V : SelectedPlaneWords) (v' : ∀ q : SectorWord 0, VM q.1 0) (z₀ z₁ : ℂ),
            Tendsto (fun N => zAt (w L hL N) g j) atTop (𝓝 z₀) ∧
            Tendsto (fun N => zAt (w L hL N) g (j+1)) atTop (𝓝 z₁) ∧
            (∀ q, Tendsto (fun N => mass j
              (word (finiteWindowOrdinaryAsPlaneWords (v L hL N j)) q - word V q)) atTop (𝓝 0)) ∧
            (∀ q, Tendsto (fun N => mass (j+1)
              (word (finiteWindowOrdinaryAsPlaneWords (v L hL N (j+1))) q -
                word (finiteWindowOrdinaryAsPlaneWords v') q)) atTop (𝓝 0)) ∧
            StagedOrdinaryGroupedPlaneStep D z₀ (1+z₁) j V
              (fun l => (∑' p, finiteWindowGroupedPlaneOrdinaryContact D z₀ (1+z₁) j V l p) -
                finiteWindowKineticContacts z₁ 0 l) v' := by
  obtain ⟨κ,κ',hκ,hκmax',H⟩ := selectedStagedPreparedWordCutoffLimits_of_flatBeta_withFixedSpatialExponent
    P D₀ κmax hκmax Cflat rFlat hCflat hrFlat hFlat
  obtain ⟨ρ,Alinear,K,d,A,θ,hd,hA,hθ,hFloor,h⟩ := H degreeFloor activityCap hActivityCap
  exact ⟨κ,κ',ρ,Alinear,K,d,A,θ,hκ,hκmax',hd,hA,hθ,hFloor,h⟩

/-- The canonical cutoff-free ratio is the limit of the actual window
ratios. The seed and all positive depths use the same coupling disc. -/
theorem selectedP267RatioCutoffPassage_of_flatBeta
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (Cflat rFlat : ℝ) (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^j) :
    ∃ d > 0, ∃ Z, P267RatioCutoffPassage P d Z := by
  classical
  obtain ⟨κ,κ',ρ,A,K,d,_,_,hκ,_,hd,_,_,_,H⟩ :=
    selectedStagedPreparedWordCutoffLimits_of_flatBeta P D₀ 1 0 1 one_pos one_pos Cflat rFlat hCflat hrFlat hFlat
  let Z (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ) (L : ℝ) : ℂ :=
    if hL : 0 < L then limUnder atTop (fun N : ℕ => zAt ⟨packet7C3SelectedChart P i,L,hL,N⟩ g j) else 0
  refine ⟨d,hd,Z,?_⟩
  intro i g hg depth
  let D := packet7C3SelectedChart P i
  rcases eq_or_ne g 0 with rfl | hne
  · refine Eventually.of_forall fun L hL => ?_
    let w (N : ℕ) : Window := ⟨D,L,hL,N⟩
    have h : Tendsto (fun N : ℕ => zAt (w N) 0 depth) atTop (𝓝 0) := by
      simpa only [zAt, localAt, finiteWindow_ordinary_zero_coupling, scalarRatio_zero_potential] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
    change Tendsto (fun N => zAt (w N) 0 depth) atTop (𝓝 (Z i 0 depth L))
    rw [show Z i 0 depth L = limUnder atTop (fun N => zAt (w N) 0 depth) from dif_pos hL, h.limUnder_eq]
    exact h
  obtain ⟨_,_,_,_,_,_,hLim,_⟩ := H i g hg (abs_pos.mpr hne)
  filter_upwards [hLim depth] with L hL
  intro hpos
  let w (N : ℕ) : Window := ⟨D,L,hpos,N⟩
  obtain ⟨_,limit,_,hLimit,_,_,_,_,_,_⟩ := hL hpos
  change Tendsto (fun N => zAt (w N) g depth) atTop (𝓝 (Z i g depth L))
  rw [show Z i g depth L = limUnder atTop (fun N => zAt (w N) g depth) from dif_pos hpos, hLimit.limUnder_eq]
  exact hLimit

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed

namespace TiltedIsing.Impl.RG.Weak51

open FiniteWindow.TwoRun.PlaneContract

/-- The ShortLag scale ceiling supplies the fixed-period cutoff passage
at every depth on the selected member. -/
theorem packet8_selectedShortLagFamily_ratioCutoffPassage
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let hSelected (F : Family) (hF : Admissible F) :=
      packet8_shortLagSelected_of_approvedInputs
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall
    ∀ (F : Family) (hF : Admissible F) (D₀ : AdaptedInfraredCutoffData),
      let P := (hSelected F hF).choose.hRun.selection.P
      ∃ d > 0, ∃ Z, P267RatioCutoffPassage P d Z := by
  intro ε hε hsmall hSelected F hF D₀ P
  let I := (hSelected F hF).choose
  let sel := I.hRun.selection
  have hScale := packet10_selectedShortLagFamily_scale_le_flatBetaCap hBulk hL hksw hPrinted F hF
  obtain ⟨r,C,hr,hC,hFlat⟩ := (packet8SelectedFiniteWindow_flatBeta_of_scaleCeiling
    I.hRun.support hPrinted).choose_spec.2 sel hScale
  exact selectedP267RatioCutoffPassage_of_flatBeta P D₀ C r hC hr hFlat

end TiltedIsing.Impl.RG.Weak51
