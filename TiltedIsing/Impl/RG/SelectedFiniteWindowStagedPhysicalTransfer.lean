-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedTorusPrefix
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRowsAtVacuum
import TiltedIsing.Impl.Reference.SmallDiscCarry
import TiltedIsing.Impl.Reference.PositionStepRatioRun
import all TiltedIsing.Impl.RG.SelectedFiniteWindowStagedWindingInput
import all TiltedIsing.Impl.Reference.PositionMaskedReads

/-! # Unmasked physical transfer on the grouped stopped trajectory -/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The physical grouped trajectory transfers at every preterminal
depth. The cumulative winding price and the stronger plane mass supply
vacuum-log summability and the finite pretrim price at each successor. -/
theorem selectedFiniteWindow_stagedOrdinaryFullTransfer_of_winding_and_groupedFibres
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ηmax : ℝ) (hηmax : 0 < ηmax) :
    ∃ Γ κ₀ η : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < η ∧ η ≤ ηmax ∧
      ∀ κ A E : ℝ, 0 < κ → κ ≤ κ₀ → 0 < A → 0 ≤ E →
        ∃ d > (0 : ℝ),
        ∀ (i : W.weights × DressedSourceParameter s.val b) (g ρ L : ℝ)
          (hL : 0 < L) (N : ℕ) (u v : ℕ → ∀ q : SectorWord 0, VM q.1 0) (Kq : ℝ),
          let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
          let c := packet7InitialRadius w.D
          let P := packet7C3Parameters w.D
          let X := gmt20NativeShellInput P c L (zAt w g 0) (ordinary w g 0 L)
          1 ≤ L → 16*Real.sqrt Γ ≤ ρ → 0 < |g| → |g| < d →
          StagedOrdinaryGroupedPlaneBudget w g (κ+η) ρ A Kq v →
          (∑ j ∈ Finset.range (jointStop w), stagedOrdinaryInputDefect w κ ρ u v j) ≤
            ENNReal.ofReal (E*|g|) →
          (∀ j, j+1 < jointStop w → StagedOrdinaryAuxiliaryStep w g L hL j (u j) (u (j+1))) →
          (∀ p : SelectedScalarInputWord, IsFiniteMeasure (u 0 ⟨p.1.val,p.2,Fin.elim0⟩).variation) →
          (∀ k, HasSum (fun p : SelectedScalarInputWord => (basis _).coord k
            (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
              Fin.elim0 (u 0 ⟨p.1.val,p.2,Fin.elim0⟩))) ((basis _).coord k X)) →
          StagedOrdinaryFullTransfer w g u := by
  obtain ⟨ΓP,κ₀,η,_,θ,C₁,C₂,C₃,hΓP,hκ₀,hη,hηcap,_,hθ,hC₁,hC₂,hC₃,HP⟩ :=
    finiteWindow_stagedPretrim_le_of_incomingMass P ηmax hηmax
  obtain ⟨ΓV,θV,hΓV,hθV,HV⟩ := finiteWindowOrdinaryVacuumLog_of_weightedMass_and_maskedRead P
  let Γ := max ΓP ΓV
  refine ⟨Γ,κ₀,η,hΓP.trans (le_max_left ..),hκ₀,hη,hηcap,?_⟩
  intro κ A E hκ hκcap hA hE
  let H := max (6*θ.toReal) θV * (A+E)
  let d := 1/(2*(1+H))
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  refine ⟨d,by dsimp only [d]; positivity,?_⟩
  intro i g ρ L hL N u v Kq w c Q X hLarge hρ hg hg' hPlane hDefect hFibres hFinSeed hSeed
  have hρP : 16*Real.sqrt ΓP ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left ..)) (by norm_num)).trans hρ
  have hρV : 16*Real.sqrt ΓV ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right ΓP ΓV)) (by norm_num)).trans hρ
  have hρPos := (mul_pos (by norm_num : (0 : ℝ) < 16)
    (Real.sqrt_pos.mpr (zero_lt_one.trans_le hΓP))).trans_le hρP
  let T := c/2*L
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) hL⟩
  let b := ENNReal.ofReal (A*|g|)
  let price := ENNReal.ofReal ((A+E)*|g|)
  have hPrice : price < ⊤ := ENNReal.ofReal_lt_top
  have hPriceSum : b+ENNReal.ofReal (E*|g|) = price := by
    dsimp only [b,price]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  have hNum : |g| * (2*(1+H)) ≤ 1 :=
    (lt_div_iff₀ (by positivity : 0 < 2*(1+H))).mp hg' |>.le
  have hHd : H*|g| ≤ 1/2 := by nlinarith only [hNum,hg]
  have hHalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1/2) := by
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),one_div]
  have hSmallP : θ*(6*price) ≤ (2 : ℝ≥0∞)⁻¹ := by
    dsimp only [price]
    rw [← ENNReal.ofReal_toReal hθ.ne,← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6),← ENNReal.ofReal_mul ENNReal.toReal_nonneg,hHalf]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (6*θ.toReal)*(A+E)*|g| := by ring
      _ ≤ H*|g| := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity : 0 ≤ A+E)) hg.le
      _ ≤ _ := hHd
  have hSmallV : ENNReal.ofReal θV*price ≤ (2 : ℝ≥0∞)⁻¹ := by
    dsimp only [price]
    rw [← ENNReal.ofReal_mul hθV.le,hHalf]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = θV*(A+E)*|g| := by ring
      _ ≤ H*|g| := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity : 0 ≤ A+E)) hg.le
      _ ≤ _ := hHd
  let Y (j : ℕ) := gmt20NativeShellInput Q c L (zAt w g j) (ordinary w g j L)
  let read (j : ℕ) (k : Finset (Fin (4*irDim c L))) (p : SelectedScalarInputWord) :=
    (basis _).coord k (finiteWindowTransferWord w (Prod.fst ∘ p.2)
      (selectedPlaneDirections ∘ p.2) Fin.elim0 (u j ⟨p.1.val,p.2,Fin.elim0⟩))
  let Good (j : ℕ) :=
    (∀ p : SelectedScalarInputWord, IsFiniteMeasure (u j ⟨p.1.val,p.2,Fin.elim0⟩).variation) ∧
    (∀ k, HasSum (read j k) ((basis _).coord k (Y j))) ∧ scalarPart (ordinary w g j L) = 0
  have hFirst : Good 0 := ⟨hFinSeed,hSeed,finiteWindowOrdinary_zero_scalarPart w g L⟩
  obtain ⟨hPlaneMass,q,pure,_,_,_,_,hPrefix,_,_⟩ := hPlane
  have hSucc (j : ℕ) (hj : j+1 < jointStop w) (hIn : Good j) : Good (j+1) := by
    let R := stagedScale j
    have hR := stagedScale_pos j
    letI : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
    let defect := stagedOrdinaryInputDefect w κ ρ u v j
    have hj₀ := (Nat.lt_succ_self j).trans hj
    have hDef := (Finset.single_le_sum (f := stagedOrdinaryInputDefect w κ ρ u v) (fun _ _ => bot_le)
      (Finset.mem_range.mpr hj₀)).trans hDefect
    have he : b+defect ≤ price := (add_le_add le_rfl hDef).trans_eq hPriceSum
    have hb : 0 < b := ENNReal.ofReal_pos.mpr (mul_pos hA hg)
    have hSmall := (mul_le_mul' le_rfl (mul_le_mul' le_rfl he)).trans hSmallP
    obtain ⟨hZero,hMass⟩ := hPlaneMass j hj₀
    let mass := nativeJetFamilyMass (m := 0) (fun q : SectorWord 0 => q.1) T κ ρ R R
      (fun q => selectedPlaneDirections ∘ q.2.1)
    have hMassTor : mass (u j) ≤ price := by
      have hTriangle : mass (u j) ≤ defect+mass (v j) := by
        simpa only [mass,defect,stagedOrdinaryInputDefect,nativeJetFamilyMass,
          Pi.sub_apply,Pi.zero_apply,sub_zero] using
          nativeJetFamilyMass_sub_le (m := 0) (fun q : SectorWord 0 => q.1) T κ ρ R R
            (fun q => selectedPlaneDirections ∘ q.2.1) (u j) (v j) 0
      exact hTriangle.trans ((add_le_add le_rfl
        ((ordinaryPlaneTorusMass_le T κ (κ+η) ρ j hκ.le (by linarith) (v j) hZero).trans hMass)).trans
        ((add_comm defect b).trans_le he))
    have hz := (hPrefix j hj₀).2.1
    have hz' := (hPrefix (j+1) hj).2.1
    have hDiv := norm_le_of_norm_sub_one_le_smallDisc (norm_inv_one_add_sub_one_le_of_small hz')
    have hζ : 1+zAt w g (j+1) ≠ 0 := by
      intro hh
      have h := eq_neg_of_add_eq_zero_right (by simpa only [add_comm] using hh)
      rw [h,norm_neg,norm_one] at hz'
      norm_num at hz'
    have hWidth : c/2 ≤ 1 :=
      (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2.2.trans (by norm_num)
    have hSide : 1 ≤ ((2 : ℝ)^j)⁻¹*L := by
      refine (by norm_num : (1 : ℝ) ≤ 16).trans ((finiteWindow_preStop_scaledSide_ge w hj₀).trans ?_)
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hL.le hWidth) hR.le
    have hReadMask (k) : HasSum (fun p : SelectedScalarInputWord => (basis _).coord k
        (nativeReceivingLowModeProjection c L j (finiteWindowTransferWord w
          (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2) Fin.elim0 (u j ⟨p.1.val,p.2,Fin.elim0⟩))))
        ((basis _).coord k (nativeReceivingLowModeProjection c L j (Y j))) := by
      obtain ⟨μ,_,hMask⟩ := coord_receivingProjection c L j k
      change ∀ V, (basis _).coord k (nativeReceivingLowModeProjection c L j V) =
        μ * (basis _).coord k V at hMask
      simp only [hMask]
      exact (hIn.2.1 k).mul_left μ
    have hFullMass : nativeJetFamilyMassAt (fun q : SectorWord 0 => q.1) T κ ρ R R
        (fun q => selectedPlaneDirections ∘ q.2.1) (u j) ≤ price+0 := by
      have hRT : 0 < R*T := Fact.out
      rw [nativeJetFamilyMassAt,dite_eq_left hRT,add_zero]
      exact hMassTor
    have hVac := (HV i g κ ρ L L hL hL N j price 0 (u j) hκ.le hρV hSide
      (hz.trans (by norm_num)) (by simpa only [add_zero] using hPrice)
      (by simpa only [add_zero] using hSmallV) hFullMass hReadMask hIn.2.2).1
    obtain ⟨hPretrim,hPlanePretrim⟩ := HP i g κ ρ L hL N j u v b hκ.le hκcap hρP hj₀
      (hz.trans_lt (by norm_num)) hζ hDiv (hb.trans_le le_self_add).ne' (he.trans_lt hPrice) hSmall hZero hMass
    let a := ρ*Real.sqrt (‖(1+zAt w g (j+1))⁻¹‖/2)
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
    let f (p : I) := (K p).degree
    let dirs (p : I) := (K p).directions (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
    let tor (p : I) := finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio w.D (zAt w g j) j L)
      (finiteWindowOrdinaryAsPlaneWords (u j)) p.2
    let plane (p : I) := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio w.D j (zAt w g j))
      (finiteWindowOrdinaryAsPlaneWords (v j)) p.2
    let raw := nativeJetFamilyMass (m := 0) f T κ a R R dirs
    let rawPlane := nativeJetPlaneFamilyMass (m := 0) f (κ+η) a R R dirs
    have hComparison : raw plane ≤ rawPlane plane := by
      unfold raw rawPlane nativeJetFamilyMass nativeJetPlaneFamilyMass
      refine ENNReal.tsum_le_tsum fun p => ?_
      let : Nonempty (Slots (f p) 0) := ⟨.inl ⟨0,(K p).degree_pos⟩⟩
      exact mul_le_mul' le_rfl (lintegral_mono fun x =>
        (referencePlanar_torusSteinerWeight_le_planar (R*T) κ hκ.le (R • x)).trans
          (referencePlanar_steinerWeight_mono_parameter (κ+η) κ (by linarith) (R • x)))
    have hTriangle : raw tor ≤ raw (tor-plane)+raw plane := by
      simpa only [raw,nativeJetFamilyMass,Pi.sub_apply,Pi.zero_apply,sub_zero] using
        nativeJetFamilyMass_sub_le (m := 0) f T κ a R R dirs tor plane 0
    have hDefFin : defect < ⊤ := (le_add_self.trans he).trans_lt hPrice
    have hbFin : b < ⊤ := ENNReal.ofReal_lt_top
    have hPretrimFin : raw (tor-plane) < ⊤ := hPretrim.trans_lt (by finiteness)
    have hPlaneFin : rawPlane plane < ⊤ := hPlanePretrim.trans_lt (by finiteness)
    have hRaw := hTriangle.trans_lt (ENNReal.add_lt_top.mpr ⟨hPretrimFin,hComparison.trans_lt hPlaneFin⟩)
    exact (stagedOrdinaryAuxiliaryStep_and_fullRead_of_weightedPretrim w g L hL j κ ρ hκ hρPos
      (u j) hζ hRaw).2.2 rfl hLarge hIn.1 hIn.2.1 hIn.2.2 hVac (u (j+1)) (hFibres j hj)
  intro j hj
  have hAll : Good j := by
    induction j with
    | zero => exact hFirst
    | succ j ih => exact hSucc j hj (ih ((Nat.lt_succ_self j).trans hj))
  exact ⟨hAll.1,hAll.2.1⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
