-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowJointPhysicalSuccessor
public import TiltedIsing.Impl.RG.SelectedFiniteWindowSharedRecurrenceChecklist
import TiltedIsing.Impl.RG.FiniteWindowTwoSourceSignedDictionary
import TiltedIsing.Impl.RG.SelectedFiniteWindowPhysicalOrdinaryIterated

/-! # The actual ordinary rows in the joint receiving successor -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

private theorem envelopeActivity_zero_le_one (ρ : ℝ) (j : ℕ)
    (M : PlaneInputIndex → ℝ≥0∞) (p : PlaneInputIndex) :
    envelopeActivity ρ 0 j M p ≤ envelopeActivity ρ 1 j M p := by
  obtain ⟨f,m,β,χ⟩ := p
  cases m with
  | zero => simp only [envelopeActivity,pow_zero,mul_one,le_rfl]
  | succ m =>
    by_cases hp : Even f ∧ 0 < f ∧ m+1 ≤ 2 <;>
      simp [envelopeActivity,hp,zero_pow (Nat.succ_ne_zero m)]

/-- The selected physical ordinary trajectory gives the ordinary table
of the joint successor at each receiving depth. The small ordinary
price is uniform in that depth, and both spatial weights may be chosen
under the weight of the selected ordinary comparison. -/
theorem selectedFiniteWindow_ordinarySuccessorTables_of_flatBeta
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (κmax Cflat rFlat dZ ε : ℝ) (hε : 0 < ε) (hκmax : 0 < κmax)
    (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat) (hdZ : 0 < dZ)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^j)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ)
    (hCut : P267RatioCutoffPassage P dZ Z) (hPeriod : P267RatioPeriodPassage P dZ Z)
    (hNative : ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < dZ →
      ∀ j, ‖nativeStepRatio (packet7C3SelectedChart P i) (g : ℂ) j‖ ≤ 1/201) :
    ∃ ρmin > (0 : ℝ), ∀ ρ : ℝ, ρmin ≤ ρ →
      ∃ η d : ℝ, 0 < η ∧ η ≤ κmax ∧ 0 < d ∧
        ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
        ∀ κ κ' : ℝ, κ ≤ η → κ' ≤ η → ∀ j : ℕ,
          ∃ O : FiniteWindowOrdinarySuccessorTable (packet7C3SelectedChart P i) g κ κ' ρ j,
            (∑' p, envelopeActivity ρ 1 j O.price p) < ENNReal.ofReal ε := by
  obtain ⟨ρmin,hρmin,H⟩ := selectedFiniteWindow_physicalOrdinaryIterated_of_flatBeta P D₀
    κmax Cflat rFlat dZ ε hε hκmax hCflat hrFlat hdZ hFlat Z hCut hPeriod hNative
  refine ⟨ρmin,hρmin,?_⟩
  intro ρ hρ
  obtain ⟨η,d,hη,hηmax,hd,H⟩ := H ρ hρ
  refine ⟨η,d,hη,hηmax,hd,?_⟩
  intro i g hg κ κ' hκ hκ' j
  obtain ⟨M,u,V,Y,hM,hAct,hRows,hCut,hPer,hV,hY⟩ := H i g hg
  let D := packet7C3SelectedChart P i
  let R := stagedScale j
  let T (L : ℝ) := packet7InitialRadius D/2*L
  let U (w : Window) := u w.L w.pos w.M
  have hPlane (q : SectorWord 0) (he : Even q.1) (hf : 0 < q.1) :
      (∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂(Y j q).variation) ≤ M j ⟨q.1,0,q.2⟩ := by
    obtain ⟨f,β,col⟩ := q
    have hc : col = Fin.elim0 := Subsingleton.elim _ _
    subst col
    letI : Nonempty (Slots f 0) := ⟨.inl ⟨0,hf⟩⟩
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter η κ' hκ' (R • x)).trans
      (hY j ⟨⟨f,he,hf⟩,β⟩)
  refine ⟨⟨U,V j,Y j,M j,hM j,(hAct j).trans ENNReal.ofReal_lt_top,hPlane,?_,?_⟩,?_⟩
  · filter_upwards [hRows,hCut j,hV j,packet8_fixedShell_eventually_lt_jointStop D j] with L hL hLC hLV hJ
    intro hpos
    letI : Fact (0 < R*T L) := ⟨mul_pos (stagedScale_pos j) (mul_pos (packet7InitialRadius_half_pos D) hpos)⟩
    refine ⟨?_,?_,?_⟩
    · rintro ⟨f,β,col⟩ he hf
      have hc : col = Fin.elim0 := Subsingleton.elim _ _
      subst col
      have h := hLV ⟨⟨f,he,hf⟩,β⟩
      simp only [dite_eq_left hpos] at h
      letI : Nonempty (Slots f 0) := ⟨.inl ⟨0,hf⟩⟩
      exact (lintegral_mono fun x => referenceTorus_torusSteinerWeight_mono (R*T L) hκ' (R • x)).trans h
    · filter_upwards [hL hpos] with N hN
      refine ⟨hN.1,?_⟩
      intro q _ hf
      letI : Nonempty (Slots q.1 0) := ⟨.inl ⟨0,hf⟩⟩
      have h := hN.2 j (hJ hpos N) ⟨q.1,0,q.2⟩
      exact (lintegral_mono fun x => referenceTorus_torusSteinerWeight_mono (R*T L) hκ' (R • x)).trans h
    · rintro ⟨f,β,col⟩ he hf
      have hc : col = Fin.elim0 := Subsingleton.elim _ _
      subst col
      exact hLC hpos ⟨⟨f,he,hf⟩,β⟩
  · rintro ⟨f,β,col⟩ he hf
    have hc : col = Fin.elim0 := Subsingleton.elim _ _
    subst col
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hPer j ⟨⟨f,he,hf⟩,β⟩)
      (.of_forall fun _ => bot_le) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    letI : Nonempty (Slots f 0) := ⟨.inl ⟨0,hf⟩⟩
    letI : Fact (0 < R*T L) := ⟨mul_pos (stagedScale_pos j) (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
    simp only [dite_eq_left hL]
    exact lintegral_mono fun x => referenceTorus_torusSteinerWeight_mono (R*T L) hκ (R • x)
  · exact hAct j

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
