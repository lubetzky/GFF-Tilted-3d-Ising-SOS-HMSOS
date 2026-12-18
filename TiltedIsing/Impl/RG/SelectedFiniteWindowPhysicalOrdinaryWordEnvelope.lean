-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPhysicalRows
public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryCommonWordEnvelope
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryFirstState
public import TiltedIsing.Impl.RG.SelectedFiniteWindowFixedSpatialSeedAt
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedStoppedProducer
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryZeroRows
import all TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCapFromGroupedPlane

/-! # A common word price for the physical ordinary prefix -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

private theorem stagedOrdinary_windingEnvelope_of_seed_and_step
    (D : AdaptedInfraredCutoffData) (g κ α B Q c : ℝ) (hc : 0 < c) :
    ∃ E : ℕ → ℝ → ℝ≥0∞,
      (∀ j, Tendsto (E j) atTop (𝓝 0)) ∧
      ∀ (L : ℝ) (hL : 0 < L) (N : ℕ) (u v : ℕ → ∀ q : SectorWord 0, VM q.1 0),
        let w : Window := ⟨D,L,hL,N⟩
        StagedOrdinarySeedWinding w g κ α B c u v →
        StagedOrdinaryWindingStep w g κ α B Q c u v →
        ∀ j, j < jointStop w → stagedOrdinaryInputDefect w κ α u v j ≤ E j L := by
  let f (r L : ℝ) :=
    ENNReal.ofReal (B* |g| *Real.exp (-c*Real.sqrt (r*(packet7InitialRadius D/2*L))))
  let E (j : ℕ) : ℝ → ℝ≥0∞ := Nat.rec (f 1)
    (fun j F L => ENNReal.ofReal Q * F L + f (stagedScale j) L) j
  have hF (r : ℝ) (hr : 0 < r) : Tendsto (f r) atTop (𝓝 0) := by
    have hSide : Tendsto (fun L : ℝ => r*(packet7InitialRadius D/2*L)) atTop atTop :=
      (tendsto_id.const_mul_atTop (packet7InitialRadius_half_pos D)).const_mul_atTop hr
    have hExp := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((Real.tendsto_sqrt_atTop.comp hSide).const_mul_atTop hc)
    have hExp' : Tendsto (fun L : ℝ => B * |g| *
        Real.exp (-(c*Real.sqrt (r*(packet7InitialRadius D/2*L))))) atTop (𝓝 0) := by
      simpa only [mul_zero,Function.comp_def] using hExp.const_mul (B*|g|)
    simpa only [Function.comp_def,ENNReal.ofReal_zero,neg_mul,f] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hExp'
  refine ⟨E,?_,?_⟩
  · intro j
    induction j with
    | zero => exact hF 1 one_pos
    | succ j ih =>
      change Tendsto (fun L => ENNReal.ofReal Q * E j L + f (stagedScale j) L) atTop (𝓝 0)
      simpa only [mul_zero,add_zero] using
        (ENNReal.Tendsto.const_mul ih (Or.inr ENNReal.ofReal_ne_top)).add
          (hF (stagedScale j) (stagedScale_pos j))
  · intro L hL N u v w hSeed hWinding j
    induction j with
    | zero =>
      intro _
      change stagedOrdinaryInputDefect w κ α u v 0 ≤ f 1 L
      simpa only [f,one_mul,StagedOrdinarySeedWinding] using hSeed
    | succ j ih =>
      intro hj
      exact (hWinding j hj).trans (add_le_add
        (mul_le_mul' le_rfl (ih ((Nat.lt_succ_self j).trans hj))) le_rfl)

/-- The signed stopped winding trajectory supplies physical receiving
rows at a reserved degree weight. The smaller working weight pays a
common price for the ordered words, chosen before the physical period
and the UV cutoff. The zero-coupling trajectory has zero ordinary price. -/
theorem selectedFiniteWindow_stagedPhysicalOrdinaryWordEnvelope_of_flatBeta
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (Cflat rFlat : ℝ) (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^j)
    (κmax ρ B : ℝ) (hκmax : 0 < κmax) (hρ : 0 < ρ) (hB : 0 < B) :
    ∃ κ κ' α A K d C : ℝ, 0 < κ ∧ κ ≤ κmax ∧ κ < κ' ∧ 0 < α ∧ 0 < d ∧ 0 < C ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
        ∃ (M : ℕ → PlaneInputIndex → ℝ≥0∞) (E : ℕ → ℝ → ℝ≥0∞),
          (∀ j p, M j p < ⊤) ∧ (∀ j, Tendsto (E j) atTop (𝓝 0)) ∧
          (∀ j, (∑' p, envelopeActivity ρ 1 j (M j) p) ≤ ENNReal.ofReal (4*C*|g|) ∧
            ENNReal.ofReal B * (∑' p, envelopeActivity ρ 1 j (M j) p) < 1/4) ∧
          ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
            let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
            let t := ENNReal.ofReal (C*|g|)
            ∃ u v : ℕ → ∀ q : SectorWord 0, VM q.1 0,
              (∀ j, 0 < j → j < jointStop w →
                RowsAt w g κ ρ j L hL t t (u j) ∧
                ∀ p, WordMassAt w κ j L hL (u j) p ≤ M j p) ∧
              (∀ j, j < jointStop w → stagedOrdinaryInputDefect w κ α u v j ≤ E j L) ∧
              (0 < |g| → FiniteWindowCompensatedSeedFibres w g L hL (u 0) ∧
                FiniteWindowCompensatedPlaneSeedFibres w g (v 0) ∧
                StagedOrdinaryGroupedPlaneBudget w g κ' α A K v ∧
                StagedOrdinaryFullTransfer w g u ∧
                ∀ j, j+1 < jointStop w → StagedOrdinaryAuxiliaryStep w g L hL j (u j) (u (j+1))) := by
  classical
  obtain ⟨κ',hκ',HP⟩ := selectedStagedStoppedProducer_of_flatBeta P D₀ Cflat rFlat hCflat hrFlat hFlat
  let ηmax := κ'/2
  have hηmax : 0 < ηmax := half_pos hκ'
  obtain ⟨ΓW,κW,ηW,_,hκW,_,hηWcap,HW⟩ :=
    selectedFiniteWindow_stagedOrdinaryWindingStep_of_seed_and_groupedPlaneBudget P ηmax hηmax
  obtain ⟨ΓF,κF,ηF,_,hκF,_,hηFcap,HF⟩ :=
    selectedFiniteWindow_stagedOrdinaryFullTransfer_of_winding_and_groupedFibres P ηmax hηmax
  let Γ := max ΓW ΓF
  let n : ℝ := Fintype.card SelectedPlaneLeg
  let a := 2*n*ρ
  obtain ⟨κA,α,_,A,K,_,dP,_,_,_,hα,hFloor,_,hA,_,_,hdP,HP⟩ :=
    HP κmax (max a (16*Real.sqrt Γ)) hκmax
  have haα : a ≤ α := (le_max_left ..).trans hFloor
  have hWeight (γ : ℝ) (hγ : γ ≤ Γ) : 16*Real.sqrt γ ≤ α :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hγ) (by norm_num)).trans
      ((le_max_right ..).trans hFloor)
  have hρα : ρ ≤ α := by
    letI : Nonempty SelectedPlaneLeg := ⟨((false,false),JetMultiIndex.zero)⟩
    have hnN : 1 ≤ Fintype.card SelectedPlaneLeg := Fintype.card_pos
    have hn : 1 ≤ n := by
      change (1 : ℝ) ≤ (Fintype.card SelectedPlaneLeg : ℝ)
      exact_mod_cast hnN
    exact (le_mul_of_one_le_left hρ.le (by linarith : 1 ≤ 2*n)).trans haα
  obtain ⟨_,_,HSeed⟩ := selectedFiniteWindow_stagedOrdinaryFullSeedPair_withSpatialReserve P
  obtain ⟨κ,_,Bseed,cseed,dSeed,hκ,hκcap,_,_,hBseed,hcseed,hdSeed,HSeed⟩ :=
    HSeed α (min κmax (min κW (min κF ηmax))) hα (lt_min hκmax (lt_min hκW (lt_min hκF hηmax)))
  have hκW' := hκcap.trans ((min_le_right ..).trans (min_le_left ..))
  have hκF' := hκcap.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have hκη := hκcap.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
  have hSpatial (η : ℝ) (hη : η ≤ ηmax) : κ+η ≤ κ' :=
    (add_le_add hκη hη).trans_eq (by dsimp [ηmax]; ring)
  obtain ⟨Bw,Q,c,dW,CW,hBw,_,hc,hdW,hCW,HW⟩ := HW κ A Bseed cseed hκ hκW' hA hBseed.le hcseed
  obtain ⟨dF,hdF,HF⟩ := HF κ A (CW*Bw) hκ hκF' hA (mul_nonneg hCW.le hBw)
  let C := A+CW*Bw
  have hC : 0 < C := add_pos_of_pos_of_nonneg hA (mul_nonneg hCW.le hBw)
  let dBase := min dP (min dSeed (min dW dF))
  let d := min dBase (1/(16*B*C))
  have hd : 0 < d := lt_min (lt_min hdP (lt_min hdSeed (lt_min hdW hdF))) (by positivity)
  refine ⟨κ,κ',α,A,K,d,C,hκ,hκcap.trans (min_le_left ..),
    hκη.trans_lt (half_lt_self hκ'),hρ.trans_le hρα,hd,hC,?_⟩
  intro i g hg
  let B' := max Bseed Bw
  let c' := min cseed c
  obtain ⟨E,hE,HE⟩ := stagedOrdinary_windingEnvelope_of_seed_and_step (packet7C3SelectedChart P i)
    g κ α B' Q c' (lt_min hcseed hc)
  let t := ENNReal.ofReal (C*|g|)
  have ht : t+t < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,ENNReal.ofReal_lt_top⟩
  choose M hM hAct hPrice using fun j => rowsAt_commonWordEnvelope_of_degreeReserve ρ hρ j (t+t) ht
  have hLinear : 2*(t+t) = ENNReal.ofReal (4*C*|g|) := by
    dsimp only [t]
    rw [← ENNReal.ofReal_add (mul_nonneg hC.le (abs_nonneg g)) (mul_nonneg hC.le (abs_nonneg g)),
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have hSmall : ENNReal.ofReal B * ENNReal.ofReal (4*C*|g|) < 1/4 := by
    have hg' := (lt_div_iff₀ (by positivity : 0 < 16*B*C)).mp
      (hg.trans_le (min_le_right dBase (1/(16*B*C))))
    rw [← ENNReal.ofReal_mul hB.le]
    have hQuarter : (1/4 : ℝ≥0∞) = ENNReal.ofReal (1/4) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [hQuarter]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by nlinarith only [hg'])
  refine ⟨M,E,hM,hE,fun j => ⟨(hAct j).trans_eq hLinear,?_⟩,?_⟩
  · exact (mul_le_mul' le_rfl ((hAct j).trans_eq hLinear)).trans_lt hSmall
  have hRows (w : Window) (j : ℕ) (u : ∀ q : SectorWord 0, VM q.1 0)
      (h : RowsAt w g κ α j w.L w.pos t t u) :
      RowsAt w g κ ρ j w.L w.pos t t u ∧ ∀ p, WordMassAt w κ j w.L w.pos u p ≤ M j p :=
    ⟨rowsAt_mono_of_degree_and_caps w g κ ρ α w.L w.pos j hρ.le hρα le_rfl le_rfl u h,
      hPrice j w g κ w.L w.pos t t u le_rfl
        (rowsAt_mono_of_degree_and_caps w g κ a α w.L w.pos j (by dsimp [a]; positivity)
          haα le_rfl le_rfl u h)⟩
  by_cases hg₀ : g = 0
  · subst g
    refine .of_forall fun L hL => .of_forall fun N => ⟨fun _ _ => 0,fun _ _ => 0,?_,?_,?_⟩
    · intro j _ _
      let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
      apply hRows w j
      simpa only [t, abs_zero, mul_zero, ENNReal.ofReal_zero] using
        (rowsAt_zero_coupling_and_runningContacts w κ α L hL j).1
    · intro j _
      simp [stagedOrdinaryInputDefect,nativeJetFamilyMass,nativeJetMass]
    · simp
  have hgPos : 0 < |g| := abs_pos.mpr hg₀
  have hgBase : |g| < dBase := hg.trans_le (min_le_left ..)
  filter_upwards [HSeed i g (hgBase.trans_le ((min_le_right ..).trans (min_le_left ..))),
    HP i g hgPos (hgBase.trans_le (min_le_left ..)), eventually_ge_atTop (1 : ℝ)] with L hSeed hGroup hLarge
  intro hL
  filter_upwards [hSeed hL,hGroup hL] with N hSeed hGroup
  intro w t'
  obtain ⟨uZero,vZero,hTorusSeed,hPlaneSeed,_,_,hSeedWind,hSeedFin,hSeedRead⟩ := hSeed
  obtain ⟨v,_,hV,hPlane,_⟩ := hGroup
  have hv0 : v 0 = vZero := by
    funext p
    ext S hS
    exact (hV p S hS).unique (hPlaneSeed p S hS)
  have hSeed' : StagedOrdinarySeedWinding w g κ α Bseed cseed (fun _ => uZero) v := by
    unfold StagedOrdinarySeedWinding stagedOrdinaryInputDefect
    rw [hv0]
    exact hSeedWind
  obtain ⟨u,hu,hWinding,hSum,hFibres⟩ := HW i g α L hL N uZero v K (hWeight ΓW (le_max_left ..))
    hgPos (hgBase.trans_le ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))
    hSeed' (groupedPlaneBudget_mono_spatial (hSpatial ηW hηWcap) hPlane)
  have hTransfer := HF i g α L hL N u v K hLarge (hWeight ΓF (le_max_right ..))
    hgPos (hgBase.trans_le ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))))
    (groupedPlaneBudget_mono_spatial (hSpatial ηF hηFcap) hPlane) hSum hFibres
    (by rw [hu]; exact hSeedFin) (by simp only [hu]; exact hSeedRead)
  have hDef (j : ℕ) (hj : j < jointStop w) :=
    (Finset.single_le_sum (f := stagedOrdinaryInputDefect w κ α u v) (fun _ _ => bot_le)
      (Finset.mem_range.mpr hj)).trans hSum
  have hForcing (r B₀ c₀ : ℝ) (hB₀ : B₀ ≤ B') (hc₀ : c' ≤ c₀) :
      ENNReal.ofReal (B₀* |g| *Real.exp (-c₀*Real.sqrt r)) ≤
        ENNReal.ofReal (B'* |g| *Real.exp (-c'*Real.sqrt r)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul (mul_le_mul_of_nonneg_right hB₀ (abs_nonneg g))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc₀) (Real.sqrt_nonneg _)))
      (Real.exp_pos _).le (mul_nonneg (hBseed.le.trans (le_max_left ..)) (abs_nonneg g)))
  have hSeedWide : StagedOrdinarySeedWinding w g κ α B' c' u v := by
    have hSeedBound := hSeed'.trans (hForcing _ Bseed cseed (le_max_left ..) (min_le_left ..))
    unfold StagedOrdinarySeedWinding stagedOrdinaryInputDefect
    rw [hu]
    exact hSeedBound
  have hWindingWide : StagedOrdinaryWindingStep w g κ α B' Q c' u v :=
    fun j hj => (hWinding j hj).trans (add_le_add le_rfl (hForcing _ Bw c (le_max_right ..) (min_le_right ..)))
  have hTorusSeed' : FiniteWindowCompensatedSeedFibres w g L hL (u 0) := by
    rw [hu]
    exact hTorusSeed
  refine ⟨u,v,?_,HE L hL N u v hSeedWide hWindingWide,
    fun _ => ⟨hTorusSeed',hV,hPlane,hTransfer,hFibres⟩⟩
  intro j hj hjStop
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  apply hRows w (j+1)
  have hCap : ENNReal.ofReal (A*|g|) + ENNReal.ofReal ((CW*Bw)*|g|) = t := by
    rw [← ENNReal.ofReal_add (mul_nonneg hA.le (abs_nonneg g))
      (mul_nonneg (mul_nonneg hCW.le hBw) (abs_nonneg g)), ← add_mul]
  rw [← hCap]
  exact rowsAt_physical_of_stagedFullTransfer_and_winding w g κ κ' α A (CW*Bw)
    hκ.le (hκη.trans (half_lt_self hκ').le) u v hPlane.1 hDef hFibres hTransfer j hjStop

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
