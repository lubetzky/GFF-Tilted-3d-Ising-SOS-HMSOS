-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedStoppedProducer
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedStoppedCutBridge
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryZeroRows
import TiltedIsing.Impl.RG.SelectedFiniteWindowFirstRatioLinear
import TiltedIsing.Impl.RG.SelectedTorusReceivingGroupedMass
import all TiltedIsing.Impl.Reference.FreeRun

/-! # Signed auxiliary cuts of the constructed joint stopped trajectory -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The auxiliary and plane rows are both zero at zero coupling. -/
theorem StagedOrdinaryAuxiliaryState.zero_coupling
    (w : Window) (κ ρ ρplus : ℝ) (j : ℕ) (hj : 0 < j)
    (hρ : 2*(Fintype.card SelectedPlaneLeg : ℝ)*ρ ≤ ρplus) :
    StagedOrdinaryAuxiliaryState w 0 κ ρ ρplus j 0 (fun _ _ => 0) (fun _ => 0) := by
  have hZero (B : ℝ) (hB : 0 < B) (p : PlaneInputIndex) :
      WordMassAt w κ j B hB (fun _ => 0) p = 0 := by
    rcases p with ⟨f,m,β,χ⟩
    cases m <;> simp [WordMassAt,torusReceivingWordMass,finiteWindowOrdinaryAsPlaneWords]
  refine ⟨hj,hρ,?_,fun _ => 0,fun _ => ENNReal.zero_lt_top,?_,?_,?_⟩
  · exact (eventually_gt_atTop (0 : ℝ)).mono fun B hB =>
      ⟨hB,(rowsAt_zero_coupling_and_runningContacts w κ ρplus B hB j).1⟩
  · simp [envelopeActivity]
  · exact Eventually.of_forall fun B p => ⟨(hZero B.val B.property p).le,(hZero B.val B.property p).le⟩
  · intro p
    have h : (fun B : {B : ℝ // 0 < B} => WordMassAt w κ j B.val B.property
        ((fun _ => 0) - fun _ => 0) p) = fun _ => 0 := by
      funext B
      simpa only [sub_self,Pi.zero_def] using hZero B.val B.property p
    rw [h]
    exact tendsto_const_nhds

/-- The constructed auxiliary rows yield the signed cut limits
for every positive depth below the joint stop, on a common disc. -/
theorem selectedP267StoppedSignedCutLimits_of_flatBeta
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (Cflat rFlat : ℝ) (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^j) :
    ∃ d > (0 : ℝ), ∃ V, P267StoppedSignedCutLimits P d V := by
  classical
  obtain ⟨κ₀,hκ₀,HC⟩ := p267StoppedSignedCutLimits_of_stagedState_and_planeBudget P
  obtain ⟨κ',_,HP⟩ := selectedStagedStoppedProducer_of_flatBeta P D₀ Cflat rFlat hCflat hrFlat hFlat
  obtain ⟨κ,ρ,ρplus,A,K,E,d,hκ,hκcap,hκlt,hρ,_,hReserve,_,_,_,hd,HP⟩ := HP κ₀ 1 hκ₀
  let Pair := (ℕ → ∀ p : SectorWord 0, VM p.1 0) × (ℕ → ℝ → ∀ p : SectorWord 0, VM p.1 0)
  let good (w : Window) (g : ℝ) (p : Pair) :=
    g ≠ 0 ∧ StagedOrdinaryGroupedPlaneBudget w g κ' ρ A K p.1 ∧
      ∀ j, 0 < j → j < jointStop w →
        StagedOrdinaryAuxiliaryState w g κ ρ ρplus j (ENNReal.ofReal (E*|g|)) (p.2 j) (p.1 j)
  let V (w : Window) (g : ℝ) : ℕ → ℝ → ∀ p : SectorWord 0, VM p.1 0 :=
    if h : ∃ p, good w g p then (Classical.choose h).2 else 0
  refine ⟨d,hd,V,HC κ ρ ρplus d A hκ hκcap (zero_lt_one.trans_le hρ) V ?_⟩
  intro i g hg
  rcases eq_or_ne g 0 with rfl | hne
  · exact Eventually.of_forall fun L hL => Eventually.of_forall fun M => by
      intro w
      have hz (j : ℕ) : zAt w 0 j = 0 := by
        simp only [zAt,localAt,finiteWindow_ordinary_zero_coupling,scalarRatio_zero_potential]
      have hBad : ¬ ∃ p, good w 0 p := fun ⟨_,hp⟩ => hp.1 rfl
      refine ⟨0,fun _ _ => 0,?_,?_⟩
      · intro j _
        exact ⟨fun _ _ => rfl,by simp [nativeJetPlaneFamilyMass]⟩
      · intro j hj _
        have hV : V w 0 j = fun _ _ => 0 := by simp [V,hBad]; rfl
        exact ⟨by rw [hz,norm_zero]; norm_num,hV.symm ▸
          StagedOrdinaryAuxiliaryState.zero_coupling w κ ρ ρplus j hj hReserve⟩
  · filter_upwards [HP i g (abs_pos.mpr hne) hg] with L hL
    intro hpos
    filter_upwards [hL hpos] with M hM
    intro w
    obtain ⟨v,u,_,hBudget,hAux⟩ := hM
    have ht : ∃ p, good w g p := ⟨(v,u),hne,hBudget,fun j hj hs => (hAux j hj hs).1⟩
    let p := Classical.choose ht
    have hp : good w g p := Classical.choose_spec ht
    have hV : V w g = p.2 := dif_pos ht
    refine ⟨ENNReal.ofReal (E*|g|),p.1,hp.2.1.to_planeBudget hκlt.le,?_⟩
    intro j hj hStop
    obtain ⟨_,_,_,_,_,_,_,hGuard,_,_⟩ := hp.2.1
    have hz := (hGuard j hStop).2.1
    exact ⟨hz.trans_lt (by norm_num),hV.symm ▸ hp.2.2 j hj hStop⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
