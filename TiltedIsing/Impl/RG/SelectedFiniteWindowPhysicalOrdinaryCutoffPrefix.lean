-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryTorusPrefixCutoff
public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryTorusSeedCutoff
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPhysicalOrdinaryWordEnvelope
public import TiltedIsing.Impl.RG.SelectedFiniteWindowSharedRecurrenceChecklist
import TiltedIsing.Impl.RG.FiniteWindowTwoSourceSignedDictionary
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryZeroRows
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPhysicalRows
import all TiltedIsing.Impl.Reference.FreeRun
import all TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedReceiving
import TiltedIsing.Impl.RG.SelectedFiniteWindowFirstRatioLinear

/-! # The selected physical ordinary rows through the cutoff limit -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

private theorem ordinaryFullTransfer_zero (w : Window) :
    StagedOrdinaryFullTransfer w 0 (fun _ _ => 0) := by
  intro j _
  refine ⟨fun _ => ⟨by simp⟩,?_⟩
  intro k
  have hz : zAt w 0 j = 0 := by
    simp only [zAt,localAt,finiteWindow_ordinary_zero_coupling,scalarRatio_zero_potential]
  simp only [finiteWindowTransferWord_zero,map_zero,finiteWindow_ordinary_zero_coupling,hz,
    nativeShellInput_free]
  exact hasSum_zero

private theorem ordinaryWordMassAt_zero (w : Window) (κ : ℝ) (j : ℕ) (p : PlaneInputIndex) :
    WordMassAt w κ j w.L w.pos (fun _ => 0) p ≤ 0 := by
  obtain ⟨f,m,β,col⟩ := p
  cases m <;> simp [WordMassAt,torusReceivingWordMass,finiteWindowOrdinaryAsPlaneWords]

/-- The actual physical ordinary tables have fixed-period cutoff limits
at every fixed depth. One word price at that depth works before the
period, and the signed finite-window reads use the tables taking the limit. -/
theorem selectedFiniteWindow_physicalOrdinaryCutoffPrefix_of_flatBeta
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (Cflat rFlat dZ ε : ℝ) (hε : 0 < ε) (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat) (hdZ : 0 < dZ)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^j)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ)
    (hCut : P267RatioCutoffPassage P dZ Z) (hPeriod : P267RatioPeriodPassage P dZ Z)
    (hNative : ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < dZ →
      ∀ j, ‖nativeStepRatio (packet7C3SelectedChart P i) (g : ℂ) j‖ ≤ 1/201) :
    ∃ ρmin > (0 : ℝ), ∀ ρ κmax : ℝ, ρmin ≤ ρ → 0 < κmax →
      ∃ κ κ' α A K d : ℝ, 0 < κ ∧ κ ≤ κmax ∧ κ < κ' ∧ 0 < α ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
        let D := packet7C3SelectedChart P i
        let w (L : ℝ) (hL : 0 < L) (N : ℕ) : Window := ⟨D,L,hL,N⟩
        ∃ (M : ℕ → PlaneInputIndex → ℝ≥0∞) (E : ℕ → ℝ → ℝ≥0∞)
          (U : ∀ (L : ℝ), 0 < L → ℕ → ℕ → ∀ q : SectorWord 0, VM q.1 0),
          (∀ j p, M j p < ⊤) ∧ (∀ j, Tendsto (E j) atTop (𝓝 0)) ∧
          (∀ j, (∑' p, envelopeActivity ρ 1 j (M j) p) < ENNReal.ofReal ε) ∧
          (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
            StagedOrdinaryFullTransfer (w L hL N) g (U L hL N) ∧
            (∀ j < jointStop (w L hL N), ∀ p, WordMassAt (w L hL N) κ j L hL (U L hL N j) p ≤ M j p) ∧
            (0 < |g| → ∃ v, FiniteWindowCompensatedPlaneSeedFibres (w L hL N) g (v 0) ∧
              StagedOrdinaryGroupedPlaneBudget (w L hL N) g κ' α A K v ∧
              ∀ j < jointStop (w L hL N), stagedOrdinaryInputDefect (w L hL N) κ α (U L hL N) v j ≤ E j L)) ∧
          ∀ j, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
            ∃ V : ∀ q : SectorWord 0, VM q.1 0,
              ∀ p : SelectedScalarInputWord, Tendsto (fun N => VectorMeasure.etvDist
                (U L hL N j ⟨p.1.val,p.2,Fin.elim0⟩) (V ⟨p.1.val,p.2,Fin.elim0⟩)) atTop (𝓝 0) := by
  classical
  obtain ⟨B,Γ,κCut,hB,hΓ,hκCut,HInd⟩ := selectedFiniteWindow_ordinaryTorusPrefixCutoff_of_preparedRows P
  let ρmin := 16*Real.sqrt Γ
  have hρmin : 0 < ρmin := mul_pos (by norm_num) (Real.sqrt_pos.mpr (zero_lt_one.trans_le hΓ))
  have hOne : 1 ≤ ρmin := by
    have hRoot : 1 ≤ Real.sqrt Γ := by simpa using Real.sqrt_le_sqrt hΓ
    dsimp [ρmin]
    linarith
  refine ⟨ρmin,hρmin,?_⟩
  intro ρ κmax hρFloor hκmax
  have hρ := hρmin.trans_le hρFloor
  obtain ⟨κS,hκS,HS⟩ := selectedFiniteWindow_ordinarySeedAt_withSpatialReserveAndFibres P
  obtain ⟨CS,dS,hCS,hdS,HS⟩ := HS ρ (hOne.trans hρFloor)
  obtain ⟨dU,hdU,HU⟩ := selectedFiniteWindow_ordinarySeed_cutoffVariation_of_compensatedFibres P
  obtain ⟨κ,κ',α,A,K,dP,C,hκ,hκcap,hκlt,hα,hdP,hC,HP⟩ :=
    selectedFiniteWindow_stagedPhysicalOrdinaryWordEnvelope_of_flatBeta P D₀ Cflat rFlat hCflat hrFlat hFlat
      (min κS (min κCut κmax)) ρ 1 (lt_min hκS (lt_min hκCut hκmax)) hρ one_pos
  let t := 2*(B/Γ)
  have ht : 0 < t := mul_pos (by norm_num) (div_pos hB (zero_lt_one.trans_le hΓ))
  let rCut := 1/(4*t)
  let rCap := min rCut ε
  have hrCap : 0 < rCap := lt_min (by dsimp [rCut]; positivity) hε
  let cap := ENNReal.ofReal rCap
  have hCap : cap ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (min_le_right ..)
  have hSmall : ENNReal.ofReal t * (2*cap) ≤ (2 : ℝ≥0∞)⁻¹ := by
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
      (show rCap ≤ rCut from min_le_left ..)))).trans ?_
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul ht.le,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [rCut]
    field_simp
    <;> linarith
  let d := min (min dP dS) (min (min dU dZ) (rCap/(1+CS+4*C)))
  have hd : 0 < d := lt_min (lt_min hdP hdS) (lt_min (lt_min hdU hdZ) (by positivity))
  refine ⟨κ,κ',α,A,K,d,hκ,hκcap.trans ((min_le_right ..).trans (min_le_right ..)),hκlt,hα,hd,?_⟩
  intro i g hg D w
  have hgP := hg.trans_le ((min_le_left ..).trans (min_le_left ..))
  have hgS := hg.trans_le ((min_le_left ..).trans (min_le_right ..))
  have hgU := hg.trans_le ((min_le_right ..).trans ((min_le_left ..).trans (min_le_left ..)))
  have hgZ := hg.trans_le ((min_le_right ..).trans ((min_le_left ..).trans (min_le_right ..)))
  by_cases hg₀ : g = 0
  · subst g
    refine ⟨fun _ _ => 0,fun _ _ => 0,fun _ _ _ _ _ => 0,fun _ _ => ENNReal.zero_lt_top,
      fun _ => tendsto_const_nhds,?_,?_,?_⟩
    · simp [envelopeActivity, hε]
    · refine .of_forall fun L hL => .of_forall fun N => ⟨ordinaryFullTransfer_zero _,?_,?_⟩
      · exact fun j _ p => ordinaryWordMassAt_zero _ κ j p
      · simp
    · exact fun j => .of_forall fun L hL => ⟨fun _ => 0,fun p => by simpa using tendsto_const_nhds⟩
  have hgPos : 0 < |g| := abs_pos.mpr hg₀
  obtain ⟨MP,E,hMP,hE,hPAct,HP⟩ := HP i g hgP
  obtain ⟨MS,hMS,hSAct,HS⟩ := HS i g hgS
  let M (j : ℕ) := if j = 0 then MS else MP j
  have hM (j p) : M j p < ⊤ := by
    by_cases hj : j = 0 <;> simp [M,hj,hMS,hMP]
  have hAct (j : ℕ) : (∑' p, envelopeActivity ρ 1 j (M j) p) < cap := by
    have hg' := (lt_div_iff₀ (by positivity : 0 < 1+CS+4*C)).mp
      (hg.trans_le ((min_le_right ..).trans (min_le_right ..)))
    by_cases hj : j = 0
    · subst j
      simp only [M,ite_true]
      exact hSAct.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hrCap).mpr (by nlinarith only [hg',abs_nonneg g,hC.le]))
    · simp only [M,ite_eq_right hj]
      exact (hPAct j).1.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hrCap).mpr
        (by nlinarith only [hg',abs_nonneg g,hCS.le]))
  let Table := ∀ q : SectorWord 0, VM q.1 0
  let good (L : ℝ) (hL : 0 < L) (N : ℕ) (u : ℕ → Table) :=
    FiniteWindowCompensatedSeedFibres (w L hL N) g L hL (u 0) ∧
    StagedOrdinaryFullTransfer (w L hL N) g u ∧
    (∀ j, j+1 < jointStop (w L hL N) → StagedOrdinaryAuxiliaryStep (w L hL N) g L hL j (u j) (u (j+1))) ∧
    (∀ j < jointStop (w L hL N), ∀ p, WordMassAt (w L hL N) κ j L hL (u j) p ≤ M j p) ∧
    ∃ v, FiniteWindowCompensatedPlaneSeedFibres (w L hL N) g (v 0) ∧
      StagedOrdinaryGroupedPlaneBudget (w L hL N) g κ' α A K v ∧
      ∀ j < jointStop (w L hL N), stagedOrdinaryInputDefect (w L hL N) κ α u v j ≤ E j L
  let U (L : ℝ) (hL : 0 < L) (N : ℕ) : ℕ → Table :=
    if h : ∃ u, good L hL N u then h.choose else 0
  have hGood : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop, good L hL N (U L hL N) := by
    filter_upwards [HP,HS] with L hP hS
    intro hL
    filter_upwards [hP hL,hS hL] with N hP hS
    obtain ⟨u,v',hRows,hDef,hData⟩ := hP
    obtain ⟨hSeed,hPlaneSeed,hBudget,hTransfer,hSteps⟩ := hData hgPos
    obtain ⟨v,hv,hPrice,_,_⟩ := hS.2 L hL
    have hSame : u 0 = v := by
      funext q
      ext F hF
      exact (hSeed q F hF).unique (hv q F hF)
    have hGood : ∃ u, good L hL N u := ⟨u,hSeed,hTransfer,hSteps,(fun j hj p => by
      by_cases hzero : j = 0
      · subst j
        simpa only [M,ite_true,hSame] using
          (wordMassAt_mono_spatial (w L hL N) κ κS (hκcap.trans (min_le_left ..)) 0 L hL v p).trans (hPrice p)
      · simpa only [M,ite_eq_right hzero] using (hRows j (Nat.pos_of_ne_zero hzero) hj).2 p),v',hPlaneSeed,hBudget,hDef⟩
    simpa only [U,dite_eq_left hGood] using hGood.choose_spec
  refine ⟨M,E,U,hM,hE,fun j => (hAct j).trans_le hCap,
    hGood.mono (fun L hL hpos => (hL hpos).mono fun _ h => ⟨h.2.1,h.2.2.2.1,fun _ => h.2.2.2.2⟩),?_⟩
  intro j
  have hRatios (k : ℕ) : ∀ᶠ L : ℝ in atTop, ‖Z i g k L‖ < 1/17 ∧
      ∀ hL : 0 < L, Tendsto (fun N => zAt (w L hL N) g k) atTop (𝓝 (Z i g k L)) :=
    ((hPeriod i g hgZ k).norm.eventually (Iio_mem_nhds ((hNative i g hgZ k).trans_lt (by norm_num)))).and
      (hCut i g hgZ k)
  have hScale (k : ℕ) : ∀ᶠ L : ℝ in atTop, 1 ≤ stagedScale k*L :=
    (tendsto_id.const_mul_atTop (stagedScale_pos k)).eventually_ge_atTop _
  filter_upwards [hGood,HU i g hgU,packet8_fixedShell_eventually_lt_jointStop D j,
    (eventually_all_finset (Finset.range (j+1))).2 (fun k _ => hRatios k),
    (eventually_all_finset (Finset.range j)).2 (fun k _ => hScale k)] with L hG hU hStop hR hSize
  intro hL
  obtain ⟨V₀,hSeed⟩ := hU hL
  refine HInd i g L hL κ ρ j hκ (hκcap.trans ((min_le_right ..).trans (min_le_left ..))) hρ hρFloor
    M cap hM ENNReal.ofReal_lt_top hSmall (fun k hk => ?_) (U L hL) V₀ (fun k => Z i g k L)
    (fun k hk => ?_) (fun k hk => ?_) (fun k hk => ?_) (fun k hk => ?_)
    (hSeed (fun N => U L hL N 0) ((hG hL).mono fun N hN => hN.1)) j le_rfl
  · refine ⟨?_,lt_trans (hAct k) ENNReal.ofReal_lt_top,hSize k (Finset.mem_range.mpr hk)⟩
    exact (ENNReal.tsum_le_tsum fun p => by
      obtain ⟨f,m,β,col⟩ := p
      by_cases hm : m = 0
      · subst m
        simp [envelopeActivity]
      · simp [envelopeActivity,zero_pow hm]).trans_lt (hAct k)
  · obtain ⟨hZk,hCutk⟩ := hR k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    exact ⟨hZk,hCutk hL⟩
  · exact (hG hL).mono fun N hN => hN.2.2.1 k ((Nat.succ_le_of_lt hk).trans_lt (hStop hL N))
  · exact (hG hL).mono fun N hN => hN.2.2.2.1 k (hk.trans (hStop hL N))
  · exact (hG hL).mono fun N hN => (hN.2.1 k (hk.trans (hStop hL N))).1

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
