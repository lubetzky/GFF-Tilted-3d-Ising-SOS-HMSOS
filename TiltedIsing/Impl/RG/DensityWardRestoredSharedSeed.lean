-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardRestoredSharedLimit
public import TiltedIsing.Impl.RG.DensityWardRestoredSharedRead
public import TiltedIsing.Impl.RG.DensityWardSampledSingletonPlane
public import TiltedIsing.Impl.RG.DensityWardOrdinarySelectedPlaneLimit
import all TiltedIsing.Impl.Reference.NativeKineticForcingAssembly
import TiltedIsing.Impl.Reference.PositionSelectedForcingPrefix
import TiltedIsing.Impl.Reference.JointStepGuards
import TiltedIsing.Impl.Reference.NativeSeedTransfer
import TiltedIsing.Impl.Reference.SelectedColumnVacuumLog
import TiltedIsing.Impl.RG.DensityWardSampledSingletonMass
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferBranchLabel
import all TiltedIsing.Impl.Reference.PositionMaskedReads
import Mathlib.Tactic

/-! # The shared Ward history from the actual centered and sampled UV rows -/

public section

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open Filter MeasureTheory Metric TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters
open TiltedIsing.Impl.Grassmann TwoBlock
open FiniteWindow FiniteWindow.TwoRun
open scoped ENNReal Topology

/-- The ordinary sector of the shared track keeps the centered ordinary
receiving read at every fixed depth. -/
theorem wardRestoredSharedTrack_ordinaryRead
    (D : AdaptedInfraredCutoffData) (g : ℂ) {d κ ρ e : ℝ}
    (u : ℂ → ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (hRows' : SelectedOrdinaryUniformReceivingRows D d κ ρ e u) (hg : g ∈ ball (0 : ℂ) d)
    (marked : Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (x : ℝ → NativePositionWords marked.2) :
    let ordinary := nativePositionOrdinaryTrackSeedLabels
    let c := packet7InitialRadius D
    let T (L : ℝ) := c/2*L
    let lab j := (wardRestoredSharedLabels ordinary marked j).2
    let U := wardRestoredSharedTorusTrack ordinary marked D g (u g) x
    ∀ j : ℕ, ∀ᶠ L in atTop, ∀ hL : 0 < L, ∀ z,
      HasSum (fun l => (basis _).coord z (nativeReceivingLowModeProjection c L j
        (finiteWindowTransferWord ⟨D,L,hL,0⟩ ((lab j).colors 0 l) ((lab j).directions 0 l)
          Fin.elim0 (U j L 0 l))))
        ((basis _).coord z (nativeReceivingLowModeProjection c L j
          (nativePositionTorusTrackTarget D g 1 0 j L 0))) := by
  intro ordinary c T lab U j
  filter_upwards [hRows' j] with L hL
  intro hPos z
  let Q := nativeReceivingLowModeProjection c L j
  let read := ((basis (irDim c L)).coord z).comp Q.toLinearMap
  obtain ⟨q, hq, hProj⟩ := coord_receivingProjection c L j z
  have hMask : ∀ Z, read (Q Z) = read Z := by
    intro Z
    change (basis _).coord z (Q (Q Z)) = (basis _).coord z (Q Z)
    rw [hProj, hProj]
    rcases hq with hq | hq <;> simp [hq]
  have ht := mul_pos (packet7InitialRadius_half_pos D) hPos
  let : Fact (0 < T L) := ⟨ht⟩
  have hO := (hL g hg).2 ht read hMask
  rw [hMask] at hO
  have hZero (l : (wardRestoredSharedLabels ordinary marked j).1 0) :
      finiteWindowTransferWord ⟨D,L,hPos,0⟩ ((lab j).colors 0 l) ((lab j).directions 0 l)
        Fin.elim0 (U j L 0 l) = nativeSuccessorPairedJetWord c L (T L)
          (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
          ((lab j).colors 0 l) ((lab j).directions 0 l) (U j L 0 l) := by
    have hq : (Fin.elim0 : Fin 0 → ℤ × ℤ) = fun _ => 0 := Subsingleton.elim _ _
    rw [hq]
    exact finiteWindowTransferWord_zeroTransfer_eq_paired ⟨D,L,hPos,0⟩ _ _ _
  simp only [hZero]
  simp only [read, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    nativePositionTorusTrackRow] at hO
  cases j <;>
    simp only [lab, U, wardRestoredSharedTorusTrack, wardRestoredSharedLabels,
      nativeColumnWords, Fin.cases_zero] <;> exact hO

/-- The actual UV singleton and the centered ordinary UV input give
converging restored rows on a common selected disc. Their masked reads
are the two actual sampled singleton insertions at every depth. -/
theorem selectedWardRestoredSharedTrack_of_centered_and_sampledSeeds_withBudget
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {a : ℝ // 0 < a}}
    (P : VacuumPacketOneMember W support s b)
    (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input)
    (hVacCap : s.val ≤
      (selectedNativeReceivingVacua_of_proposition10 support hsupport hPrinted).choose)
    (hRate : Packet7R0QuarticIncrementRate (packet7C3SelectedChart P))
    (dᵣ : ℝ) (hdᵣ : 0 < dᵣ)
    (hRatio : ∀ i g, ‖g‖ < dᵣ → ∀ j, ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/201)
    (ρMin κCap eCap : ℝ) (hκCap : 0 < κCap) (heCap : 0 < eCap) :
    ∃ d κ κOrd ρ e : ℝ, 0 < d ∧ 0 < κ ∧ κ ≤ κOrd ∧ 0 < ρ ∧ ρMin ≤ ρ ∧ 0 < e ∧
    κ ≤ κCap ∧ e ≤ eCap ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      let ordinary := nativePositionOrdinaryTrackSeedLabels
      ∃ (u : ℂ → ℝ → NativePositionWords ordinary.2) (v : ℂ → NativePositionWords ordinary.2),
        SelectedOrdinaryUniformReceivingRows D d κOrd ρ e u ∧
        ∀ g ∈ ball (0 : ℂ) d, ∀ w : ℤˣ,
        let marked : Σ I : Fin 2 → Type, NativePositionWordLabels I :=
          ⟨_, nativeInitialColumnLabels (decide (w = 1))⟩
        ∃ (x : ℝ → NativePositionWords marked.2) (y : NativePositionWords marked.2),
          let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
          let labels j := (wardRestoredSharedLabels ordinary marked j).2
          let U := wardRestoredSharedTorusTrack ordinary marked D g (u g) x
          let V := wardRestoredSharedPlaneTrack ordinary marked D g (v g) y
          (∀ j m, nativeJetPlaneFamilyMass ((labels j).degree m) κ ρ (R j) (R j)
            ((labels j).directions m) (V j m) < ⊤ ∧
            Tendsto (fun L => nativeJetFamilyMassAt ((labels j).degree m) (T L) κ ρ (R j) (R j)
              ((labels j).directions m) (U j L m - V j m)) atTop (𝓝 0)) ∧
          (∀ j, nativeJetPlaneFamilyMass ((labels j).degree 0) κ ρ (R j) (R j)
            ((labels j).directions 0) (V j 0) ≤ ENNReal.ofReal e) ∧
          ∀ j, ∀ᶠ L in atTop, ∀ (hL : 0 < L) (n : ℤ × ℤ) z,
            let a (n k : ℤ × ℤ) := if k = n then ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
            let A n := packet7C3WardAbsorbedMarks D g L w w (a n) (a (-n)) j
            let Q := nativeReceivingLowModeProjection c L j
            let read l := (basis _).coord z (Q
              (finiteWindowTransferWord ⟨D,L,hL,0⟩ ((labels j).colors 1 l)
                ((labels j).directions 1 l) (fun _ => n) (U j L 1 l)))
            HasSum read ((basis _).coord z (Q (A n).1)) ∧
              HasSum read ((basis _).coord z (Q (A (-n)).2.1)) := by
  classical
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hJoint⟩ :=
    selectedWardRestoredSharedTrack_limits_of_ordinaryComparison P
  obtain ⟨θr, Γr, κr, dr, hθr, _, hκr, hdr, hReadTrack⟩ :=
    selectedWardRestoredSharedTrack_read_of_activity P
  obtain ⟨θv, Γv, dv, hθv, _, hdv, hVacLog⟩ :=
    selectedNativeColumnVacuumLog_of_uniformReceivingRows P
  obtain ⟨dVac, hdVac, hVac⟩ := (selectedNativeReceivingVacua_of_proposition10 support hsupport
    hPrinted).choose_spec.2 P hVacCap
  obtain ⟨dsym, hdsym, hSym⟩ := selectedWardSampledSingletons_even_and_translate P
  let Θ := max θ (max θr θv)
  let G := max Γ (max Γr Γv)
  have hΘ : 0 < Θ := hθ.trans_le (le_max_left ..)
  have hθrΘ : θr ≤ Θ := (le_max_left ..).trans (le_max_right ..)
  have hθvΘ : θv ≤ Θ := (le_max_right ..).trans (le_max_right ..)
  let e := min eCap (1/(8*Θ))
  have he : 0 < e := lt_min heCap (by positivity)
  have heΘ : e ≤ 1/(8*Θ) := min_le_right ..
  let floor := max 1 (max ρMin (20*Real.sqrt G))
  obtain ⟨κO, hκO, H⟩ := selectedWardOrdinaryTrack_volumeLimit_from_centeredSeed
    P hRate dᵣ hdᵣ hRatio floor e he
  let κOrd := min κO (min κ₀ κr)
  have hκOrd : 0 < κOrd := lt_min hκO (lt_min hκ₀ hκr)
  obtain ⟨dO, ρ, η, B, hdO, hρ, hfloor, hη, hB, hOrd⟩ := H κOrd hκOrd (min_le_left ..)
  have hρone : 1 ≤ ρ := (le_max_left ..).trans hfloor
  have hGram Γ' (h : Γ' ≤ G) : 20*Real.sqrt Γ' ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by norm_num)).trans
      (((le_max_right ..).trans (le_max_right ..)).trans hfloor)
  obtain ⟨κT, κS, dS, C, _, hκS, hdS, _, hSample⟩ :=
    selectedWardSampledSingletonWords_planeSeed P ρ hρone
  let κ := min (min κOrd κS) κCap
  have hκ : 0 < κ := lt_min (lt_min hκOrd hκS) hκCap
  have hkO : κ ≤ κOrd := (min_le_left ..).trans (min_le_left ..)
  have hkS : κ ≤ κS := (min_le_left ..).trans (min_le_right ..)
  let d := min (min dO dS) (min (min dᵣ (min (1/(8*θ*B)) (e/B))) (min (min dr dv) (min dVac dsym)))
  have hd : 0 < d := lt_min (lt_min hdO hdS)
    (lt_min (lt_min hdᵣ (lt_min (by positivity) (div_pos he hB)))
      (lt_min (lt_min hdr hdv) (lt_min hdVac hdsym)))
  have hdO' : d ≤ dO := by dsimp [d]; simp
  have hdS' : d ≤ dS := by dsimp [d]; simp
  have hdᵣ' : d ≤ dᵣ := by dsimp [d]; simp
  have hdsym' : d ≤ dsym := by dsimp [d]; simp
  have hRate' i g (hg : g ∈ ball (0 : ℂ) d) :=
    hRatio i g ((mem_ball_zero_iff.mp hg).trans_le hdᵣ')
  have heθ : θv*e ≤ 1/2 := by
    calc
      θv*e ≤ Θ*e := mul_le_mul_of_nonneg_right hθvΘ he.le
      _ ≤ Θ*(1/(8*Θ)) := mul_le_mul_of_nonneg_left heΘ hΘ.le
      _ = 1/8 := by field_simp
      _ ≤ 1/2 := by norm_num
  have heθr : e ≤ 1/(2*θr) :=
    heΘ.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  refine ⟨d, κ, κOrd, ρ, e, hd, hκ, hkO, hρ,
    ((le_max_left ..).trans (le_max_right ..)).trans hfloor, he, min_le_right .., min_le_left .., ?_⟩
  intro i D c T ordinary
  obtain ⟨u, v, hRows, hLimit⟩ := hOrd i
  have hRows' : SelectedOrdinaryUniformReceivingRows D d κOrd ρ e u :=
    fun j => (hRows j).mono fun L hL g hg => hL g (ball_subset_ball hdO' hg)
  have hvac := hVacLog i d κOrd ρ e (by dsimp [d]; simp) hκOrd.le
    (hGram _ ((le_max_right ..).trans (le_max_right ..))) heθ u hRows' (hRate' i)
    (fun j => ((hVac i).2 j).mono fun L hL g hg =>
      hL g (ball_subset_ball (by dsimp [d]; simp) hg))
  refine ⟨u, v, hRows', ?_⟩
  intro g hg w marked
  have hgNorm : ‖g‖ < d := mem_ball_zero_iff.mp hg
  obtain ⟨X, Y, _, _, hCmp, _, _, hM, hRead⟩ :=
    hSample i g (ball_subset_ball hdS' hg) w
  let x (L : ℝ) : NativePositionWords marked.2 :=
    nativeColumnWords marked.2 marked.2 (fun e => e.elim) (X L)
  let y : NativePositionWords marked.2 :=
    nativeColumnWords marked.2 marked.2 (fun e => e.elim) Y
  let lab j := (wardRestoredSharedLabels ordinary marked j).2
  let U := wardRestoredSharedTorusTrack ordinary marked D g (u g) x
  let V := wardRestoredSharedPlaneTrack ordinary marked D g (v g) y
  let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
  have hTrack (j : ℕ) (m : Fin 2) :
      nativeJetPlaneFamilyMass ((lab j).degree m) κ ρ (R j) (R j)
        ((lab j).directions m) (V j m) < ⊤ ∧
      Tendsto (fun L => nativeJetFamilyMassAt ((lab j).degree m) (T L) κ ρ (R j) (R j)
        ((lab j).directions m) (U j L m - V j m)) atTop (𝓝 0) := by
    revert j m
    apply hJoint i g κ ρ ordinary marked (u g) (v g) x y hκ
      (hkO.trans ((min_le_right ..).trans (min_le_left ..))) (hGram _ (le_max_left ..))
    · intro j
      have hz := hRate' i g hg j
      exact ⟨hz.trans (by norm_num), nativeDivisor_ne_zero_of_stepRatio_le D g j
        (hz.trans (by norm_num)), by
          rw [nativeDivisor_eq_one_add_stepRatio]
          exact norm_inv_one_add_le_of_small (hz.trans (by norm_num))⟩
    · intro m l k
      exact Nat.zero_le _
    · intro l k
      exact Nat.zero_le _
    · intro j
      obtain ⟨hMass, hCmpO⟩ := hLimit g (hgNorm.trans_le hdO') j
      let labels := (nativePositionTrackLabels ordinary j).2
      let R := ((2 : ℝ)^j)⁻¹
      let V := wardOrdinarySignedPlaneTrack ordinary D g (v g) j
      let U L := nativePositionTorusTrack ordinary D g 0 (u g) j L
      let slots (l : (nativePositionTrackLabels ordinary j).1 0) :
          Nonempty (Fin (labels.degree 0 l) ⊕ Fin 0) := ⟨.inl ⟨0, labels.positive 0 l⟩⟩
      have hB' : B*‖g‖ ≤ 1/(8*θ) := by
        have hh : ‖g‖ ≤ 1/(8*θ*B) := hgNorm.le.trans (by dsimp [d]; simp)
        calc
          B*‖g‖ ≤ B*(1/(8*θ*B)) := mul_le_mul_of_nonneg_left hh hB.le
          _ = 1/(8*θ) := by field_simp
      have hm := (nativeJetPlaneFamilyMass_mono_spatial (labels.degree 0) slots
        (hkO.trans (le_add_of_nonneg_right hη.le)) ρ R R (labels.directions 0) (V 0)).trans
        (hMass.trans (ENNReal.ofReal_le_ofReal hB'))
      have hc := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hCmpO
        (fun _ => bot_le) (fun L => nativeJetFamilyMassAt_mono_spatial (labels.degree 0) slots
          (T L) hkO ρ R R (labels.directions 0) (U L 0 - V 0))
      cases j <;> exact ⟨hm, hc⟩
    · simp only [pow_zero, inv_one]
      change nativeJetPlaneFamilyMass (marked.2.degree 1) κ ρ 1 1 (marked.2.directions 1) Y < ⊤
      have hm : nativeJetPlaneFamilyMass (marked.2.degree 1) (2*κS) ρ 1 1
          (marked.2.directions 1) Y < ⊤ := by
        unfold nativeJetPlaneFamilyMass
        simp only [Real.sqrt_one, one_pow, mul_one, div_one, one_smul]
        exact hM.trans_lt (ENNReal.add_lt_top.mpr
          ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top (enorm_lt_top)⟩)
      exact (nativeJetPlaneFamilyMass_mono_spatial (marked.2.degree 1) (fun _ => ⟨.inr 0⟩)
        (hkS.trans (by linarith)) ρ 1 1 (marked.2.directions 1) Y).trans_lt hm
    · simp only [pow_zero, inv_one]
      change Tendsto (fun L => nativeJetFamilyMassAt (marked.2.degree 1) (T L) κ ρ 1 1
        (marked.2.directions 1) (X L - Y)) atTop (𝓝 0)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hCmp
        (fun _ => bot_le) (fun L => nativeJetFamilyMassAt_mono_spatial (marked.2.degree 1)
          (fun _ => ⟨.inr 0⟩) (T L) hkS ρ 1 1 (marked.2.directions 1) (X L-Y))
  have hDirs : ∀ j m l k, ((lab j).directions m l k).length ≤ 2 := by
    intro j
    induction j with
    | zero =>
      intro m
      fin_cases m <;> exact fun l k => Nat.zero_le _
    | succ j ih =>
      intro m
      fin_cases m
      · exact nativePositionTrackLabels_directions_length_le_two ordinary
          (fun _ _ _ => Nat.zero_le _) (j+1) 0
      · exact nativePositionShellWordLabels_directions_length_le_two (lab j)
          nativePositionLocalWordLabels ih nativePositionLocalWordLabels_directions_length_le_two 1
  have hOrdMass (j : ℕ) : ∀ᶠ L in atTop,
      nativeJetFamilyMassAt ((lab j).degree 0) (T L) κ ρ (R j) (R j)
        ((lab j).directions 0) (U j L 0) ≤ ENNReal.ofReal (1/(2*θr)) := by
    filter_upwards [hRows' j] with L hL
    let f := (lab j).degree 0
    let slots (l : (wardRestoredSharedLabels ordinary marked j).1 0) :
        Nonempty (Fin (f l) ⊕ Fin 0) := ⟨.inl ⟨0, (lab j).positive 0 l⟩⟩
    have h := nativeJetFamilyMassAt_mono_spatial f slots (T L) hkO ρ (R j) (R j)
      ((lab j).directions 0) (U j L 0)
    have h' := (hL g hg).1
    cases j <;> exact h.trans (h'.trans (ENNReal.ofReal_le_ofReal heθr))
  have hMass (j : ℕ) : ∀ᶠ L in atTop,
      nativeJetFamilyMassAt ((lab j).degree 0) (T L) κ ρ (R j) (R j)
          ((lab j).directions 0) (U j L 0) ≤ ENNReal.ofReal (1/(2*θr)) ∧
      nativeJetFamilyMassAt ((lab j).degree 1) (T L) κ ρ (R j) (R j)
          ((lab j).directions 1) (U j L 1) < ⊤ := by
    have hPrice := nativeJetFamilyMassAt_price_eventually_le_of_comparison
      ((lab j).degree 1) ((lab j).even 1) (fun _ => ⟨.inr (show Fin 1 from 0)⟩) ((lab j).directions 1)
      T κ ρ ρ (R j) hκ.le hρ.le le_rfl (fun L => U j L 1) (V j 1) (hTrack j 1).2 1 (by simp)
    exact (hOrdMass j).and (hPrice.mono fun L hL =>
      hL.trans_lt (ENNReal.add_lt_top.mpr ⟨(hTrack j 1).1, ENNReal.one_lt_top⟩))
  have hOrdRead := wardRestoredSharedTrack_ordinaryRead D g u hRows' hg marked x
  have hPlaneOrd (j : ℕ) : nativeJetPlaneFamilyMass ((lab j).degree 0) κ ρ (R j) (R j)
      ((lab j).directions 0) (V j 0) ≤ ENNReal.ofReal e := by
    obtain ⟨hm, _⟩ := hLimit g (hgNorm.trans_le hdO') j
    have hge : ‖g‖ ≤ e/B := hgNorm.le.trans (by dsimp [d]; simp)
    have he' : B*‖g‖ ≤ e := by
      rw [mul_comm]
      exact (le_div_iff₀ hB).mp hge
    have hs (l : (nativePositionTrackLabels ordinary j).1 0) :
        Nonempty (Fin ((nativePositionTrackLabels ordinary j).2.degree 0 l) ⊕ Fin 0) :=
      ⟨.inl ⟨0, (nativePositionTrackLabels ordinary j).2.positive 0 l⟩⟩
    have h := (nativeJetPlaneFamilyMass_mono_spatial _ hs
      (hkO.trans (le_add_of_nonneg_right hη.le)) ρ (R j) (R j)
      ((nativePositionTrackLabels ordinary j).2.directions 0)
      (wardOrdinarySignedPlaneTrack ordinary D g (v g) j 0)).trans
      (hm.trans (ENNReal.ofReal_le_ofReal he'))
    cases j <;> exact h
  refine ⟨x, y, hTrack, hPlaneOrd, ?_⟩
  have hMain := hReadTrack i g w κ ρ ordinary marked (u g) x
    (hgNorm.trans_le (by dsimp [d]; simp)) hκ (hkO.trans ((min_le_right ..).trans (min_le_right ..)))
    hρ (hGram _ ((le_max_left ..).trans (le_max_right ..))) (hRate' i g hg)
    hDirs hMass hOrdRead (fun j => (hvac j).mono fun L hL => hL g hg)
  have hBase := hMain (by
    filter_upwards [hRead w] with L hL
    intro hp n z
    have ht := mul_pos (packet7InitialRadius_half_pos D) hp
    let : Fact (0 < T L) := ⟨ht⟩
    let : Fact (0 < (1 : ℝ)*T L) := ⟨by simpa only [one_mul] using ht⟩
    obtain ⟨q, _, hProj⟩ := coord_receivingProjection c L 0 z
    let Q := nativeReceivingLowModeProjection c L 0
    let a (n k : ℤ × ℤ) := if k = n then ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
    let A := packet7C3WardAbsorbedMarks D g L w w (a n) (a (-n)) 0
    change HasSum (fun l => (basis _).coord z (Q (finiteWindowTransferWord ⟨D,L,hp,0⟩
      ((lab 0).colors 1 l) ((lab 0).directions 1 l) (fun _ => n) (U 0 L 1 l))))
        ((basis _).coord z (Q A.1))
    have hReadout (Z : Alg (irDim c L)) : (basis _).coord z (Q Z) =
        q * (basis _).coord z Z := hProj Z
    simp only [hReadout]
    exact (((hL hp).2.2 n z).1.mul_left q))
  intro j
  filter_upwards [hBase j, hSym i g (ball_subset_ball hdsym' hg) w] with L hL hSymL
  intro hp n z
  exact ⟨hL hp n z, (hSymL j n).1 ▸ hL hp n z⟩

/-- The actual UV singleton and the centered ordinary UV input give
converging restored rows on a common selected disc. Their masked reads
are the two actual sampled singleton insertions at every depth. -/
theorem selectedWardRestoredSharedTrack_of_centered_and_sampledSeeds
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {a : ℝ // 0 < a}}
    (P : VacuumPacketOneMember W support s b)
    (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input)
    (hVacCap : s.val ≤
      (selectedNativeReceivingVacua_of_proposition10 support hsupport hPrinted).choose)
    (hRate : Packet7R0QuarticIncrementRate (packet7C3SelectedChart P))
    (dᵣ : ℝ) (hdᵣ : 0 < dᵣ)
    (hRatio : ∀ i g, ‖g‖ < dᵣ → ∀ j, ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/201)
    (ρMin : ℝ) :
    ∃ d κ κOrd ρ e : ℝ, 0 < d ∧ 0 < κ ∧ κ ≤ κOrd ∧ 0 < ρ ∧ ρMin ≤ ρ ∧ 0 < e ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      let ordinary := nativePositionOrdinaryTrackSeedLabels
      ∃ (u : ℂ → ℝ → NativePositionWords ordinary.2) (v : ℂ → NativePositionWords ordinary.2),
        SelectedOrdinaryUniformReceivingRows D d κOrd ρ e u ∧
        ∀ g ∈ ball (0 : ℂ) d, ∀ w : ℤˣ,
        let marked : Σ I : Fin 2 → Type, NativePositionWordLabels I :=
          ⟨_, nativeInitialColumnLabels (decide (w = 1))⟩
        ∃ (x : ℝ → NativePositionWords marked.2) (y : NativePositionWords marked.2),
          let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
          let labels j := (wardRestoredSharedLabels ordinary marked j).2
          let U := wardRestoredSharedTorusTrack ordinary marked D g (u g) x
          let V := wardRestoredSharedPlaneTrack ordinary marked D g (v g) y
          (∀ j m, nativeJetPlaneFamilyMass ((labels j).degree m) κ ρ (R j) (R j)
            ((labels j).directions m) (V j m) < ⊤ ∧
            Tendsto (fun L => nativeJetFamilyMassAt ((labels j).degree m) (T L) κ ρ (R j) (R j)
              ((labels j).directions m) (U j L m - V j m)) atTop (𝓝 0)) ∧
          ∀ j, ∀ᶠ L in atTop, ∀ (hL : 0 < L) (n : ℤ × ℤ) z,
            let a (n k : ℤ × ℤ) := if k = n then ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
            let A n := packet7C3WardAbsorbedMarks D g L w w (a n) (a (-n)) j
            let Q := nativeReceivingLowModeProjection c L j
            let read l := (basis _).coord z (Q
              (finiteWindowTransferWord ⟨D,L,hL,0⟩ ((labels j).colors 1 l)
                ((labels j).directions 1 l) (fun _ => n) (U j L 1 l)))
            HasSum read ((basis _).coord z (Q (A n).1)) ∧
              HasSum read ((basis _).coord z (Q (A (-n)).2.1)) := by
  obtain ⟨d, κ, κOrd, ρ, e, hd, hκ, hkO, hρ, hρMin, he, _, _, hTrack⟩ :=
    selectedWardRestoredSharedTrack_of_centered_and_sampledSeeds_withBudget P hsupport hPrinted
      hVacCap hRate dᵣ hdᵣ hRatio ρMin 1 1 zero_lt_one zero_lt_one
  refine ⟨d, κ, κOrd, ρ, e, hd, hκ, hkO, hρ, hρMin, he, ?_⟩
  intro i
  obtain ⟨u, v, hOrd, hRows⟩ := hTrack i
  refine ⟨u, v, hOrd, ?_⟩
  intro g hg w
  obtain ⟨x, y, hCmp, _, hRead⟩ := hRows g hg w
  exact ⟨x, y, hCmp, hRead⟩

end TiltedIsing.Impl.RG.Weak51.WardMerger
